import Becoming.Kernel.FiniteCounting
import WenExport.FiniteCountingExport

set_option autoImplicit false

namespace WenEquivalence.FiniteCounting

universe u v

/-! ## Pure `Init` bridges between `DaoliKernelExport` and `Becoming.Kernel.FiniteCounting` -/

def dnOfNat : Nat → DaoliKernelExport.DNat
  | 0 => DaoliKernelExport.DNat.zero
  | n + 1 => DaoliKernelExport.DNat.succ (dnOfNat n)

def natOfDn : DaoliKernelExport.DNat → Nat
  | DaoliKernelExport.DNat.zero => 0
  | DaoliKernelExport.DNat.succ n => natOfDn n + 1

theorem natOfDn_dnOfNat : ∀ n : Nat, natOfDn (dnOfNat n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (natOfDn_dnOfNat n)

theorem dnOfNat_natOfDn : ∀ n : DaoliKernelExport.DNat, dnOfNat (natOfDn n) = n
  | DaoliKernelExport.DNat.zero => rfl
  | DaoliKernelExport.DNat.succ n => congrArg DaoliKernelExport.DNat.succ (dnOfNat_natOfDn n)

theorem natOfDn_inj : ∀ {x y : DaoliKernelExport.DNat}, natOfDn x = natOfDn y → x = y
  | DaoliKernelExport.DNat.zero, DaoliKernelExport.DNat.zero, _ => rfl
  | DaoliKernelExport.DNat.zero, DaoliKernelExport.DNat.succ _, h => nomatch h
  | DaoliKernelExport.DNat.succ _, DaoliKernelExport.DNat.zero, h => nomatch h
  | DaoliKernelExport.DNat.succ _, DaoliKernelExport.DNat.succ _, h =>
    congrArg DaoliKernelExport.DNat.succ (natOfDn_inj (Nat.succ.inj h))

theorem natOfDn_dadd : ∀ (a b : DaoliKernelExport.DNat),
    natOfDn (DaoliKernelExport.dadd a b) = natOfDn a + natOfDn b
  | DaoliKernelExport.DNat.zero, b => (Nat.zero_add (natOfDn b)).symm
  | DaoliKernelExport.DNat.succ a, b =>
    (congrArg (· + 1) (natOfDn_dadd a b)).trans (Nat.succ_add (natOfDn a) (natOfDn b)).symm

theorem dnOfNat_add (a b : Nat) :
    dnOfNat (a + b) = DaoliKernelExport.dadd (dnOfNat a) (dnOfNat b) :=
  natOfDn_inj ((natOfDn_dnOfNat (a + b)).trans
    ((congrArg (· + b) (natOfDn_dnOfNat a).symm).trans
      ((congrArg (natOfDn (dnOfNat a) + ·) (natOfDn_dnOfNat b).symm).trans
        (natOfDn_dadd (dnOfNat a) (dnOfNat b)).symm)))

theorem natOfDn_pred : ∀ a : DaoliKernelExport.DNat,
    natOfDn (DaoliKernelExport.pred a) = Nat.pred (natOfDn a)
  | DaoliKernelExport.DNat.zero => rfl
  | DaoliKernelExport.DNat.succ _ => rfl

theorem natOfDn_sub (a : DaoliKernelExport.DNat) : ∀ b : DaoliKernelExport.DNat,
    natOfDn (DaoliKernelExport.sub a b) = natOfDn a - natOfDn b
  | DaoliKernelExport.DNat.zero => rfl
  | DaoliKernelExport.DNat.succ b =>
    (natOfDn_pred (DaoliKernelExport.sub a b)).trans (congrArg Nat.pred (natOfDn_sub a b))

theorem dnOfNat_sub (a b : Nat) :
    dnOfNat (a - b) = DaoliKernelExport.sub (dnOfNat a) (dnOfNat b) :=
  natOfDn_inj ((natOfDn_dnOfNat (a - b)).trans
    ((congrArg (· - b) (natOfDn_dnOfNat a).symm).trans
      ((congrArg (natOfDn (dnOfNat a) - ·) (natOfDn_dnOfNat b).symm).trans
        (natOfDn_sub (dnOfNat a) (dnOfNat b)).symm)))

theorem deq_iff_eq {A : Type u} (a b : A) : DaoliKernelExport.DEq.{u + 1} A a b ↔ a = b :=
  ⟨fun h => @DaoliKernelExport.DEq.rec.{0, u + 1} A a (fun c _ => a = c) rfl b h,
   fun h => by subst h; exact DaoliKernelExport.DEq.refl⟩

theorem dand_iff_and (A B : Prop) : DaoliKernelExport.DAnd A B ↔ A ∧ B :=
  ⟨fun h => ⟨DaoliKernelExport.fstP A B h, DaoliKernelExport.sndP A B h⟩,
   fun ⟨a, b⟩ => DaoliKernelExport.DAnd.conj a b⟩

theorem dor_iff_or (A B : Prop) : DaoliKernelExport.DOr A B ↔ A ∨ B :=
  ⟨fun h => @DaoliKernelExport.DOr.rec A B (fun _ => A ∨ B) Or.inl Or.inr h,
   fun h => match h with
     | Or.inl a => DaoliKernelExport.DOr.inl a
     | Or.inr b => DaoliKernelExport.DOr.inr b⟩

theorem dnot_iff_not (A : Prop) : (A → DaoliKernelExport.DFalse) ↔ ¬ A :=
  ⟨fun h a => DaoliKernelExport.DFalse.rec (fun _ => False) (h a),
   fun h a => False.elim (h a)⟩

theorem dexists_iff_exists {α : Type u} (P : α → Prop) :
    DaoliKernelExport.Exists.{u + 1} α P ↔ ∃ x : α, P x :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{u + 1} α P (fun _ => ∃ x : α, P x)
      (fun w hw => ⟨w, hw⟩) h,
   fun ⟨w, hw⟩ => DaoliKernelExport.Exists.mk w hw⟩

theorem natLe_of_le {a b : DaoliKernelExport.DNat}
    (h : DaoliKernelExport.Le a b) : natOfDn a ≤ natOfDn b :=
  match h with
  | DaoliKernelExport.Le.refl => Nat.le_refl _
  | DaoliKernelExport.Le.step _ h' => Nat.le_succ_of_le (natLe_of_le h')

theorem le_of_natLe_nat {a b : Nat} (h : a ≤ b) :
    DaoliKernelExport.Le (dnOfNat a) (dnOfNat b) := by
  induction h with
  | refl => exact DaoliKernelExport.Le.refl
  | step _ ih => exact DaoliKernelExport.Le.step _ ih

theorem le_iff_natLe (a b : DaoliKernelExport.DNat) :
    DaoliKernelExport.Le a b ↔ natOfDn a ≤ natOfDn b :=
  ⟨natLe_of_le, fun h =>
    Eq.subst (motive := fun x => DaoliKernelExport.Le x b) (dnOfNat_natOfDn a)
      (Eq.subst (motive := fun y => DaoliKernelExport.Le (dnOfNat (natOfDn a)) y) (dnOfNat_natOfDn b)
        (le_of_natLe_nat h))⟩

theorem le_dnOfNat_iff (a b : Nat) :
    DaoliKernelExport.Le (dnOfNat a) (dnOfNat b) ↔ a ≤ b :=
  ⟨fun h =>
    Eq.subst (motive := fun x => x ≤ b) (natOfDn_dnOfNat a)
      (Eq.subst (motive := fun y => natOfDn (dnOfNat a) ≤ y) (natOfDn_dnOfNat b) (natLe_of_le h)),
   le_of_natLe_nat⟩

theorem lt_iff_natLt (a b : DaoliKernelExport.DNat) :
    DaoliKernelExport.Lt a b ↔ natOfDn a < natOfDn b :=
  le_iff_natLe (DaoliKernelExport.DNat.succ a) b

theorem lt_dnOfNat_iff (a b : Nat) :
    DaoliKernelExport.Lt (dnOfNat a) (dnOfNat b) ↔ a < b :=
  le_dnOfNat_iff (a + 1) b

def dlistOfList {α : Type u} : List α → DaoliKernelExport.List.{u} α
  | [] => DaoliKernelExport.List.nil
  | a :: as => DaoliKernelExport.List.cons a (dlistOfList as)

def listOfDlist {α : Type u} : DaoliKernelExport.List.{u} α → List α
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons a as => a :: listOfDlist as

theorem listOfDlist_dlistOfList {α : Type u} :
    ∀ xs : List α, listOfDlist (dlistOfList xs) = xs
  | [] => rfl
  | a :: as => congrArg (a :: ·) (listOfDlist_dlistOfList as)

theorem dlistOfList_listOfDlist {α : Type u} :
    ∀ xs : DaoliKernelExport.List.{u} α, dlistOfList (listOfDlist xs) = xs
  | DaoliKernelExport.List.nil => rfl
  | DaoliKernelExport.List.cons a as =>
    congrArg (DaoliKernelExport.List.cons a) (dlistOfList_listOfDlist as)

theorem dlistOfList_eq_nil_iff {α : Type u} (xs : List α) :
    dlistOfList xs = DaoliKernelExport.List.nil.{u} ↔ xs = [] :=
  match xs with
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ :: _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

theorem listOfDlist_eq_nil_iff {α : Type u} (xs : DaoliKernelExport.List.{u} α) :
    listOfDlist xs = [] ↔ xs = DaoliKernelExport.List.nil.{u} :=
  match xs with
  | DaoliKernelExport.List.nil => ⟨fun _ => rfl, fun _ => rfl⟩
  | DaoliKernelExport.List.cons _ _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

theorem mem_listOfDlist {α : Type u} {x : α} :
    ∀ {xs : DaoliKernelExport.List.{u} α}, DaoliKernelExport.Mem.{u} α x xs → x ∈ listOfDlist xs
  | DaoliKernelExport.List.cons _ _, DaoliKernelExport.Mem.head _ => List.Mem.head _
  | DaoliKernelExport.List.cons b _, DaoliKernelExport.Mem.tail _ _ h' =>
    List.Mem.tail b (mem_listOfDlist h')

theorem dmem_dlistOfList {α : Type u} {x : α} :
    ∀ {xs : List α}, x ∈ xs → DaoliKernelExport.Mem.{u} α x (dlistOfList xs)
  | _ :: _, List.Mem.head _ => DaoliKernelExport.Mem.head _
  | b :: _, List.Mem.tail _ h' => DaoliKernelExport.Mem.tail b _ (dmem_dlistOfList h')

theorem mem_dlistOfList_iff {α : Type u} (x : α) (xs : List α) :
    DaoliKernelExport.Mem.{u} α x (dlistOfList xs) ↔ x ∈ xs :=
  ⟨fun h => listOfDlist_dlistOfList xs ▸ mem_listOfDlist h, dmem_dlistOfList⟩

theorem mem_listOfDlist_iff {α : Type u} (x : α) (xs : DaoliKernelExport.List.{u} α) :
    DaoliKernelExport.Mem.{u} α x xs ↔ x ∈ listOfDlist xs :=
  ⟨mem_listOfDlist, fun h => dlistOfList_listOfDlist xs ▸ dmem_dlistOfList h⟩

theorem length_dlistOfList {α : Type u} :
    ∀ xs : List α, natOfDn (DaoliKernelExport.length.{u} α (dlistOfList xs)) = xs.length
  | [] => rfl
  | _ :: xs => congrArg (· + 1) (length_dlistOfList xs)

theorem length_listOfDlist {α : Type u} :
    ∀ xs : DaoliKernelExport.List.{u} α,
      (listOfDlist xs).length = natOfDn (DaoliKernelExport.length.{u} α xs)
  | DaoliKernelExport.List.nil => rfl
  | DaoliKernelExport.List.cons _ xs => congrArg (· + 1) (length_listOfDlist xs)

theorem distinct_dlistOfList_iff {α : Type u} :
    ∀ xs : List α, DaoliKernelExport.Distinct.{u} α (dlistOfList xs) ↔ Becoming.Distinct xs
  | [] => ⟨fun _ => trivial, fun _ => DaoliKernelExport.DTrue.intro⟩
  | a :: xs =>
    ⟨fun h =>
       ⟨fun hMem => (dnot_iff_not _).mp (DaoliKernelExport.fstP _ _ h)
          ((mem_dlistOfList_iff a xs).mpr hMem),
        (distinct_dlistOfList_iff xs).mp (DaoliKernelExport.sndP _ _ h)⟩,
     fun ⟨hNo, hRest⟩ =>
       DaoliKernelExport.DAnd.conj
         ((dnot_iff_not _).mpr fun hMem => hNo ((mem_dlistOfList_iff a xs).mp hMem))
         ((distinct_dlistOfList_iff xs).mpr hRest)⟩

theorem distinct_listOfDlist_iff {α : Type u} :
    ∀ xs : DaoliKernelExport.List.{u} α,
      DaoliKernelExport.Distinct.{u} α xs ↔ Becoming.Distinct (listOfDlist xs)
  | DaoliKernelExport.List.nil => ⟨fun _ => trivial, fun _ => DaoliKernelExport.DTrue.intro⟩
  | DaoliKernelExport.List.cons a xs =>
    ⟨fun h =>
       ⟨fun hMem => (dnot_iff_not _).mp (DaoliKernelExport.fstP _ _ h)
          ((mem_listOfDlist_iff a xs).mpr hMem),
        (distinct_listOfDlist_iff xs).mp (DaoliKernelExport.sndP _ _ h)⟩,
     fun ⟨hNo, hRest⟩ =>
       DaoliKernelExport.DAnd.conj
         ((dnot_iff_not _).mpr fun hMem => hNo ((mem_listOfDlist_iff a xs).mp hMem))
         ((distinct_listOfDlist_iff xs).mpr hRest)⟩

theorem distinctUnder_dlistOfList_iff {α : Type u} (R : α → α → Prop) :
    ∀ xs : List α,
      DaoliKernelExport.DistinctUnder.{u} α R (dlistOfList xs) ↔ Becoming.DistinctUnder R xs
  | [] => ⟨fun _ => trivial, fun _ => DaoliKernelExport.DTrue.intro⟩
  | _ :: xs =>
    ⟨fun h =>
       ⟨fun y hy hR => (dnot_iff_not _).mp
          (DaoliKernelExport.fstP _ _ h y ((mem_dlistOfList_iff y xs).mpr hy)) hR,
        (distinctUnder_dlistOfList_iff R xs).mp (DaoliKernelExport.sndP _ _ h)⟩,
     fun ⟨hApart, hRest⟩ =>
       DaoliKernelExport.DAnd.conj
         (fun y hy hR => False.elim (hApart y ((mem_dlistOfList_iff y xs).mp hy) hR))
         ((distinctUnder_dlistOfList_iff R xs).mpr hRest)⟩

theorem distinctUnder_listOfDlist_iff {α : Type u} (R : α → α → Prop) :
    ∀ xs : DaoliKernelExport.List.{u} α,
      DaoliKernelExport.DistinctUnder.{u} α R xs ↔ Becoming.DistinctUnder R (listOfDlist xs)
  | DaoliKernelExport.List.nil => ⟨fun _ => trivial, fun _ => DaoliKernelExport.DTrue.intro⟩
  | DaoliKernelExport.List.cons _ xs =>
    ⟨fun h =>
       ⟨fun y hy hR => (dnot_iff_not _).mp
          (DaoliKernelExport.fstP _ _ h y ((mem_listOfDlist_iff y xs).mpr hy)) hR,
        (distinctUnder_listOfDlist_iff R xs).mp (DaoliKernelExport.sndP _ _ h)⟩,
     fun ⟨hApart, hRest⟩ =>
       DaoliKernelExport.DAnd.conj
         (fun y hy hR => False.elim (hApart y ((mem_listOfDlist_iff y xs).mp hy) hR))
         ((distinctUnder_listOfDlist_iff R xs).mpr hRest)⟩

theorem length_upto_bridge : ∀ M : DaoliKernelExport.DNat,
    natOfDn (DaoliKernelExport.length.{0} DaoliKernelExport.DNat (DaoliKernelExport.upto M)) =
      (Becoming.Undecided.upto (natOfDn M)).length
  | DaoliKernelExport.DNat.zero => rfl
  | DaoliKernelExport.DNat.succ M => congrArg (· + 1) (length_upto_bridge M)

theorem antitoneNat_dn_iff (Rec : DaoliKernelExport.DNat → Prop) :
    DaoliKernelExport.AntitoneNat Rec ↔
      Becoming.Kernel.FiniteCounting.AntitoneNat (fun n => Rec (dnOfNat n)) :=
  ⟨fun h m n hLe hn => h (dnOfNat m) (dnOfNat n) ((le_dnOfNat_iff m n).mpr hLe) hn,
   fun h m n hLe hn =>
     Eq.subst (motive := Rec) (dnOfNat_natOfDn m)
       (h ((le_iff_natLe m n).mp hLe)
         (Eq.subst (motive := Rec) (dnOfNat_natOfDn n).symm hn))⟩

theorem antitoneNat_nat_iff (Rec : Nat → Prop) :
    Becoming.Kernel.FiniteCounting.AntitoneNat Rec ↔
      DaoliKernelExport.AntitoneNat (fun n => Rec (natOfDn n)) :=
  ⟨fun h m n hLe hn => h ((le_iff_natLe m n).mp hLe) hn,
   fun h m n hLe hn =>
     Eq.subst (motive := Rec) (natOfDn_dnOfNat m)
       (h (dnOfNat m) (dnOfNat n) ((le_dnOfNat_iff m n).mpr hLe)
         (Eq.subst (motive := Rec) (natOfDn_dnOfNat n).symm hn))⟩

theorem monotoneNat_dn_iff (f : DaoliKernelExport.DNat → DaoliKernelExport.DNat) :
    DaoliKernelExport.MonotoneNat f ↔
      Becoming.Kernel.FiniteCounting.MonotoneNat (fun n => natOfDn (f (dnOfNat n))) :=
  ⟨fun h m n hLe => natLe_of_le (h (dnOfNat m) (dnOfNat n) ((le_dnOfNat_iff m n).mpr hLe)),
   fun h m n hLe =>
     Eq.subst (motive := fun x => DaoliKernelExport.Le x (f n)) (dnOfNat_natOfDn (f m))
       (Eq.subst (motive := fun y => DaoliKernelExport.Le (dnOfNat (natOfDn (f m))) y)
          (dnOfNat_natOfDn (f n))
          (Eq.subst (motive := fun a => DaoliKernelExport.Le (dnOfNat (natOfDn (f a))) (dnOfNat (natOfDn (f n))))
             (dnOfNat_natOfDn m)
             (Eq.subst (motive := fun b => DaoliKernelExport.Le (dnOfNat (natOfDn (f (dnOfNat (natOfDn m))))) (dnOfNat (natOfDn (f b))))
                (dnOfNat_natOfDn n)
                (le_of_natLe_nat (h ((le_iff_natLe m n).mp hLe))))))⟩

theorem monotoneNat_nat_iff (f : Nat → Nat) :
    Becoming.Kernel.FiniteCounting.MonotoneNat f ↔
      DaoliKernelExport.MonotoneNat (fun n => dnOfNat (f (natOfDn n))) :=
  ⟨fun h m n hLe => le_of_natLe_nat (h ((le_iff_natLe m n).mp hLe)),
   fun h m n hLe =>
     Eq.subst (motive := fun x => x ≤ f n) (natOfDn_dnOfNat (f m))
       (Eq.subst (motive := fun y => natOfDn (dnOfNat (f m)) ≤ y) (natOfDn_dnOfNat (f n))
         (Eq.subst (motive := fun a => natOfDn (dnOfNat (f a)) ≤ natOfDn (dnOfNat (f n)))
            (natOfDn_dnOfNat m)
            (Eq.subst (motive := fun b => natOfDn (dnOfNat (f (natOfDn (dnOfNat m)))) ≤ natOfDn (dnOfNat (f b)))
               (natOfDn_dnOfNat n)
               (natLe_of_le (h (dnOfNat m) (dnOfNat n) ((le_dnOfNat_iff m n).mpr hLe))))))⟩

theorem cutAt_dn_iff (Rec : DaoliKernelExport.DNat → Prop) (N : DaoliKernelExport.DNat) :
    DaoliKernelExport.CutAt Rec N ↔
      Becoming.Kernel.FiniteCounting.CutAt (fun n => Rec (dnOfNat n)) (natOfDn N) :=
  ⟨fun h =>
     ⟨fun hN => (dnot_iff_not _).mp (DaoliKernelExport.fstP _ _ h)
        (Eq.subst (motive := Rec) (dnOfNat_natOfDn N) hN),
      fun n hLt => DaoliKernelExport.sndP _ _ h (dnOfNat n)
        ((lt_iff_natLt (dnOfNat n) N).mpr (Eq.subst (motive := (· < natOfDn N)) (natOfDn_dnOfNat n).symm hLt))⟩,
   fun ⟨hNot, hBefore⟩ =>
     DaoliKernelExport.DAnd.conj
       ((dnot_iff_not _).mpr fun hN =>
         hNot (Eq.subst (motive := Rec) (dnOfNat_natOfDn N).symm hN))
       fun n hLt =>
         Eq.subst (motive := Rec) (dnOfNat_natOfDn n)
           (hBefore (natOfDn n) ((lt_iff_natLt n N).mp hLt))⟩

theorem cutAt_nat_iff (Rec : Nat → Prop) (N : Nat) :
    Becoming.Kernel.FiniteCounting.CutAt Rec N ↔
      DaoliKernelExport.CutAt (fun n => Rec (natOfDn n)) (dnOfNat N) :=
  ⟨fun ⟨hNot, hBefore⟩ =>
     DaoliKernelExport.DAnd.conj
       ((dnot_iff_not _).mpr fun hN =>
         hNot (Eq.subst (motive := Rec) (natOfDn_dnOfNat N) hN))
       fun n hLt =>
         hBefore (natOfDn n)
           (Eq.subst (motive := (natOfDn n < ·)) (natOfDn_dnOfNat N)
             ((lt_iff_natLt n (dnOfNat N)).mp hLt)),
   fun h =>
     ⟨fun hN => (dnot_iff_not _).mp (DaoliKernelExport.fstP _ _ h)
        (Eq.subst (motive := Rec) (natOfDn_dnOfNat N).symm hN),
      fun n hLt =>
        Eq.subst (motive := Rec) (natOfDn_dnOfNat n)
          (DaoliKernelExport.sndP _ _ h (dnOfNat n) ((lt_dnOfNat_iff n N).mpr hLt))⟩⟩

def lNat {C : Type u} (l : DaoliKernelExport.DNat → C → DaoliKernelExport.DNat) :
    Nat → C → Nat :=
  fun s c => natOfDn (l (dnOfNat s) c)

def lDn {C : Type u} (l : Nat → C → Nat) :
    DaoliKernelExport.DNat → C → DaoliKernelExport.DNat :=
  fun s c => dnOfNat (l (natOfDn s) c)

theorem lNat_lDn_pt {C : Type u} (l : Nat → C → Nat) (s : Nat) (c : C) :
    lNat (lDn l) s c = l s c :=
  (congrArg (fun k => natOfDn (dnOfNat (l k c))) (natOfDn_dnOfNat s)).trans
    (natOfDn_dnOfNat (l s c))

theorem lDn_lNat_pt {C : Type u}
    (l : DaoliKernelExport.DNat → C → DaoliKernelExport.DNat)
    (s : DaoliKernelExport.DNat) (c : C) :
    lDn (lNat l) s c = l s c :=
  (dnOfNat_natOfDn (l (dnOfNat (natOfDn s)) c)).trans
    (congrArg (fun k => l k c) (dnOfNat_natOfDn s))

theorem agreeUpTo_lDn_iff {C : Type u} (l' l : Nat → C → Nat) (t : Nat) :
    DaoliKernelExport.AgreeUpTo.{u} C (lDn l') (lDn l) (dnOfNat t) ↔
      Becoming.Kernel.FiniteCounting.AgreeUpTo l' l t :=
  ⟨fun h s hLe c =>
     have hEq := (deq_iff_eq _ _).mp (h (dnOfNat s) ((le_dnOfNat_iff s t).mpr hLe) c)
     (lNat_lDn_pt l' s c).symm.trans ((congrArg natOfDn hEq).trans (lNat_lDn_pt l s c)),
   fun h s hLe c =>
     (deq_iff_eq _ _).mpr (congrArg dnOfNat (h (natOfDn s)
       (Eq.subst (motive := (natOfDn s ≤ ·)) (natOfDn_dnOfNat t)
         ((le_iff_natLe s (dnOfNat t)).mp hLe)) c))⟩

theorem agreeUpTo_lNat_iff {C : Type u}
    (l' l : DaoliKernelExport.DNat → C → DaoliKernelExport.DNat)
    (t : DaoliKernelExport.DNat) :
    Becoming.Kernel.FiniteCounting.AgreeUpTo (lNat l') (lNat l) (natOfDn t) ↔
      DaoliKernelExport.AgreeUpTo.{u} C l' l t :=
  ⟨fun h s hLe c =>
     (deq_iff_eq _ _).mpr
       ((lDn_lNat_pt l' s c).symm.trans
         ((congrArg dnOfNat (h (natOfDn s) ((le_iff_natLe s t).mp hLe) c)).trans
           (lDn_lNat_pt l s c))),
   fun h s hLe c =>
     have hEq := (deq_iff_eq _ _).mp (h (dnOfNat s)
       ((le_iff_natLe (dnOfNat s) t).mpr
         (Eq.subst (motive := (· ≤ natOfDn t)) (natOfDn_dnOfNat s).symm hLe)) c)
     congrArg natOfDn hEq⟩

def feasibleOfNat {C : Type u} (feasible keeps : (Nat → C → Nat) → Prop)
    (m : DaoliKernelExport.DNat → C → DaoliKernelExport.DNat) : Prop :=
  ∃ m0 : Nat → C → Nat,
    feasible m0 ∧ keeps m0 ∧ ∀ s c, m (dnOfNat s) c = dnOfNat (m0 s c)

def feasibleOfDn {C : Type u}
    (feasible keeps : (DaoliKernelExport.DNat → C → DaoliKernelExport.DNat) → Prop)
    (m : Nat → C → Nat) : Prop :=
  ∃ md : DaoliKernelExport.DNat → C → DaoliKernelExport.DNat,
    feasible md ∧ keeps md ∧ ∀ s c, md s c = dnOfNat (m (natOfDn s) c)

theorem recoverable_nat_iff {C : Type u}
    (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (t : Nat) :
    Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l t ↔
      DaoliKernelExport.Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => True)
        (lDn l) (dnOfNat t) := by
  constructor
  · intro ⟨l', hFe, hAg, hKp⟩
    refine DaoliKernelExport.Exists.mk (lDn l') ?_
    refine DaoliKernelExport.DAnd.conj
      ⟨l', hFe, hKp, fun s c => congrArg dnOfNat (congrArg (fun k => l' k c) (natOfDn_dnOfNat s))⟩ ?_
    exact DaoliKernelExport.DAnd.conj ((agreeUpTo_lDn_iff l' l t).mpr hAg) trivial
  · intro h
    have ⟨m, hRest⟩ := (dexists_iff_exists _).mp h
    have ⟨⟨m0, hFe, hKp, hEq⟩, hRest2⟩ := (dand_iff_and _ _).mp hRest
    have ⟨hAg, _⟩ := (dand_iff_and _ _).mp hRest2
    refine ⟨m0, hFe, ?_, hKp⟩
    intro s hLe c
    have hEq1 := (deq_iff_eq _ _).mp (hAg (dnOfNat s) ((le_dnOfNat_iff s t).mpr hLe) c)
    have hEq2 := (hEq s c).symm.trans hEq1
    exact (natOfDn_dnOfNat (m0 s c)).symm.trans ((congrArg natOfDn hEq2).trans (lNat_lDn_pt l s c))

theorem recoverable_dn_iff {C : Type u}
    (feasible keeps : (DaoliKernelExport.DNat → C → DaoliKernelExport.DNat) → Prop)
    (l : DaoliKernelExport.DNat → C → DaoliKernelExport.DNat) (t : DaoliKernelExport.DNat) :
    DaoliKernelExport.Recoverable.{u} C feasible keeps l t ↔
      Becoming.Kernel.FiniteCounting.Recoverable (feasibleOfDn feasible keeps) (fun _ => True)
        (lNat l) (natOfDn t) := by
  constructor
  · intro h
    have ⟨md, hRest⟩ := (dexists_iff_exists _).mp h
    have ⟨hFe, hRest2⟩ := (dand_iff_and _ _).mp hRest
    have ⟨hAg, hKp⟩ := (dand_iff_and _ _).mp hRest2
    refine ⟨lNat md, ⟨md, hFe, hKp, fun s c => (lDn_lNat_pt md s c).symm⟩, ?_, trivial⟩
    exact (agreeUpTo_lNat_iff md l t).mpr hAg
  · intro ⟨mn, ⟨md, hFe, hKp, hEq⟩, hAg, _⟩
    refine DaoliKernelExport.Exists.mk md ?_
    refine DaoliKernelExport.DAnd.conj hFe (DaoliKernelExport.DAnd.conj ?_ hKp)
    intro s hLe c
    have hEq1 := hAg (natOfDn s) ((le_iff_natLe s t).mp hLe) c
    have hEq2 := (hEq s c).trans (congrArg dnOfNat hEq1)
    exact (deq_iff_eq _ _).mpr (hEq2.trans (lDn_lNat_pt l s c))

theorem noReturnAt_nat_iff {C : Type u}
    (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (N : Nat) :
    Becoming.Kernel.FiniteCounting.NoReturnAt feasible keeps l N ↔
      DaoliKernelExport.NoReturnAt.{u} C (feasibleOfNat feasible keeps) (fun _ => True)
        (lDn l) (dnOfNat N) :=
  ⟨fun ⟨hNot, hBefore⟩ =>
     DaoliKernelExport.DAnd.conj
       ((dnot_iff_not _).mpr fun h => hNot ((recoverable_nat_iff feasible keeps l N).mpr h))
       fun n hLt =>
         Eq.subst (motive := DaoliKernelExport.Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => True) (lDn l))
           (dnOfNat_natOfDn n)
           ((recoverable_nat_iff feasible keeps l (natOfDn n)).mp
             (hBefore (natOfDn n)
               (Eq.subst (motive := (natOfDn n < ·)) (natOfDn_dnOfNat N)
                 ((lt_iff_natLt n (dnOfNat N)).mp hLt)))),
   fun h =>
     ⟨fun hRec => (dnot_iff_not _).mp (DaoliKernelExport.fstP _ _ h)
        ((recoverable_nat_iff feasible keeps l N).mp hRec),
      fun n hLt => (recoverable_nat_iff feasible keeps l n).mpr
        (DaoliKernelExport.sndP _ _ h (dnOfNat n) ((lt_dnOfNat_iff n N).mpr hLt))⟩⟩

theorem noReturnAt_dn_iff {C : Type u}
    (feasible keeps : (DaoliKernelExport.DNat → C → DaoliKernelExport.DNat) → Prop)
    (l : DaoliKernelExport.DNat → C → DaoliKernelExport.DNat) (N : DaoliKernelExport.DNat) :
    DaoliKernelExport.NoReturnAt.{u} C feasible keeps l N ↔
      Becoming.Kernel.FiniteCounting.NoReturnAt (feasibleOfDn feasible keeps) (fun _ => True)
        (lNat l) (natOfDn N) :=
  ⟨fun h =>
     ⟨fun hRec => (dnot_iff_not _).mp (DaoliKernelExport.fstP _ _ h)
        ((recoverable_dn_iff feasible keeps l N).mpr hRec),
      fun n hLt =>
        Eq.subst (motive := Becoming.Kernel.FiniteCounting.Recoverable (feasibleOfDn feasible keeps) (fun _ => True) (lNat l))
          (natOfDn_dnOfNat n)
          ((recoverable_dn_iff feasible keeps l (dnOfNat n)).mp
            (DaoliKernelExport.sndP _ _ h (dnOfNat n)
              ((lt_iff_natLt (dnOfNat n) N).mpr
                (Eq.subst (motive := (· < natOfDn N)) (natOfDn_dnOfNat n).symm hLt))))⟩,
   fun ⟨hNot, hBefore⟩ =>
     DaoliKernelExport.DAnd.conj
       ((dnot_iff_not _).mpr fun hRec => hNot ((recoverable_dn_iff feasible keeps l N).mp hRec))
       fun n hLt =>
         (recoverable_dn_iff feasible keeps l n).mpr
           (hBefore (natOfDn n) ((lt_iff_natLt n N).mp hLt))⟩

theorem reach_iff {α : Type u} (R : α → α → Prop) (a b : α) :
    DaoliKernelExport.Reach.{u} α R a b ↔ Becoming.Kernel.FiniteCounting.Reach R a b := by
  constructor
  · intro h
    induction h with
    | one _ _ r => exact Becoming.Kernel.FiniteCounting.Reach.one r
    | more _ _ _ r _ ih => exact Becoming.Kernel.FiniteCounting.Reach.more r ih
  · intro h
    induction h with
    | one r => exact DaoliKernelExport.Reach.one _ _ r
    | more r _ ih => exact DaoliKernelExport.Reach.more _ _ _ r ih

theorem dreach_mono {α : Type u} {R1 R2 : α → α → Prop}
    (hImp : ∀ x y, R1 x y → R2 x y) {a b : α}
    (h : DaoliKernelExport.Reach.{u} α R1 a b) : DaoliKernelExport.Reach.{u} α R2 a b := by
  induction h with
  | one x y r => exact DaoliKernelExport.Reach.one x y (hImp x y r)
  | more x y z r _ ih => exact DaoliKernelExport.Reach.more x y z (hImp x y r) ih

theorem reach_mono {α : Type u} {R1 R2 : α → α → Prop}
    (hImp : ∀ x y, R1 x y → R2 x y) {a b : α}
    (h : Becoming.Kernel.FiniteCounting.Reach R1 a b) : Becoming.Kernel.FiniteCounting.Reach R2 a b := by
  induction h with
  | one r => exact Becoming.Kernel.FiniteCounting.Reach.one (hImp _ _ r)
  | more r _ ih => exact Becoming.Kernel.FiniteCounting.Reach.more (hImp _ _ r) ih

theorem stepIn_dlistOfList_iff {α : Type u} (xs : List α) (R : α → α → Prop) (a b : α) :
    DaoliKernelExport.StepIn.{u} α (dlistOfList xs) R a b ↔
      Becoming.Kernel.FiniteCounting.StepIn xs R a b :=
  ⟨fun h =>
     ⟨(mem_dlistOfList_iff a xs).mp (DaoliKernelExport.fstP _ _ h),
      (mem_dlistOfList_iff b xs).mp (DaoliKernelExport.fstP _ _ (DaoliKernelExport.sndP _ _ h)),
      DaoliKernelExport.sndP _ _ (DaoliKernelExport.sndP _ _ h)⟩,
   fun ⟨ha, hb, hR⟩ =>
     DaoliKernelExport.DAnd.conj ((mem_dlistOfList_iff a xs).mpr ha)
       (DaoliKernelExport.DAnd.conj ((mem_dlistOfList_iff b xs).mpr hb) hR)⟩

theorem stepIn_listOfDlist_iff {α : Type u}
    (xs : DaoliKernelExport.List.{u} α) (R : α → α → Prop) (a b : α) :
    DaoliKernelExport.StepIn.{u} α xs R a b ↔
      Becoming.Kernel.FiniteCounting.StepIn (listOfDlist xs) R a b :=
  ⟨fun h =>
     ⟨(mem_listOfDlist_iff a xs).mp (DaoliKernelExport.fstP _ _ h),
      (mem_listOfDlist_iff b xs).mp (DaoliKernelExport.fstP _ _ (DaoliKernelExport.sndP _ _ h)),
      DaoliKernelExport.sndP _ _ (DaoliKernelExport.sndP _ _ h)⟩,
   fun ⟨ha, hb, hR⟩ =>
     DaoliKernelExport.DAnd.conj ((mem_listOfDlist_iff a xs).mpr ha)
       (DaoliKernelExport.DAnd.conj ((mem_listOfDlist_iff b xs).mpr hb) hR)⟩

theorem pathIn_dlistOfList_iff {α : Type u} (xs : List α) (R : α → α → Prop) (a b : α) :
    DaoliKernelExport.PathIn.{u} α (dlistOfList xs) R a b ↔
      Becoming.Kernel.FiniteCounting.PathIn xs R a b :=
  ⟨fun h => reach_mono (fun x y hxy => (stepIn_dlistOfList_iff xs R x y).mp hxy) ((reach_iff _ a b).mp h),
   fun h => dreach_mono (fun x y hxy => (stepIn_dlistOfList_iff xs R x y).mpr hxy) ((reach_iff _ a b).mpr h)⟩

theorem pathIn_listOfDlist_iff {α : Type u}
    (xs : DaoliKernelExport.List.{u} α) (R : α → α → Prop) (a b : α) :
    DaoliKernelExport.PathIn.{u} α xs R a b ↔
      Becoming.Kernel.FiniteCounting.PathIn (listOfDlist xs) R a b :=
  ⟨fun h => reach_mono (fun x y hxy => (stepIn_listOfDlist_iff xs R x y).mp hxy) ((reach_iff _ a b).mp h),
   fun h => dreach_mono (fun x y hxy => (stepIn_listOfDlist_iff xs R x y).mpr hxy) ((reach_iff _ a b).mpr h)⟩

theorem hasPredecessors_dlistOfList_iff {α : Type u} (xs : List α) (R : α → α → Prop) :
    DaoliKernelExport.HasPredecessors.{u} α (dlistOfList xs) R ↔
      Becoming.Kernel.FiniteCounting.HasPredecessors xs R :=
  ⟨fun h x hx =>
     have ⟨y, hyR⟩ := (dexists_iff_exists _).mp (h x ((mem_dlistOfList_iff x xs).mpr hx))
     ⟨y, (mem_dlistOfList_iff y xs).mp (DaoliKernelExport.fstP _ _ hyR), DaoliKernelExport.sndP _ _ hyR⟩,
   fun h x hx =>
     have ⟨y, hy, hR⟩ := h x ((mem_dlistOfList_iff x xs).mp hx)
     DaoliKernelExport.Exists.mk y (DaoliKernelExport.DAnd.conj ((mem_dlistOfList_iff y xs).mpr hy) hR)⟩

theorem hasPredecessors_listOfDlist_iff {α : Type u}
    (xs : DaoliKernelExport.List.{u} α) (R : α → α → Prop) :
    DaoliKernelExport.HasPredecessors.{u} α xs R ↔
      Becoming.Kernel.FiniteCounting.HasPredecessors (listOfDlist xs) R :=
  ⟨fun h x hx =>
     have ⟨y, hyR⟩ := (dexists_iff_exists _).mp (h x ((mem_listOfDlist_iff x xs).mpr hx))
     ⟨y, (mem_listOfDlist_iff y xs).mp (DaoliKernelExport.fstP _ _ hyR), DaoliKernelExport.sndP _ _ hyR⟩,
   fun h x hx =>
     have ⟨y, hy, hR⟩ := h x ((mem_listOfDlist_iff x xs).mp hx)
     DaoliKernelExport.Exists.mk y (DaoliKernelExport.DAnd.conj ((mem_listOfDlist_iff y xs).mpr hy) hR)⟩

/-! ## Section 1: Finite Counting & Pigeonhole (9 theorems) -/

-- 1. two_ne_odd

def two_ne_odd_wen_stmt : Prop :=
  ∀ a b : DaoliKernelExport.DNat,
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.dadd a a) (DaoliKernelExport.DNat.succ (DaoliKernelExport.dadd b b)) →
    DaoliKernelExport.DFalse

def two_ne_odd_becoming_stmt : Prop :=
  ∀ a b : Nat, a + a ≠ b + b + 1

theorem two_ne_odd_wen_witness : two_ne_odd_wen_stmt :=
  DaoliKernelExport.two_ne_odd

theorem two_ne_odd_becoming_witness : two_ne_odd_becoming_stmt :=
  Becoming.Kernel.FiniteCounting.two_ne_odd

theorem two_ne_odd_equiv : two_ne_odd_wen_stmt ↔ two_ne_odd_becoming_stmt := by
  constructor
  · intro h a b hEq
    have hD := (deq_iff_eq _ _).mpr
      ((dnOfNat_add a a).symm.trans ((congrArg dnOfNat hEq).trans (congrArg DaoliKernelExport.DNat.succ (dnOfNat_add b b))))
    exact (dnot_iff_not _).mp (h (dnOfNat a) (dnOfNat b)) hD
  · intro h a b hEq
    have hN := (congrArg natOfDn ((deq_iff_eq _ _).mp hEq))
    exact (dnot_iff_not _).mpr (h (natOfDn a) (natOfDn b))
      ((natOfDn_dadd a a).symm.trans (hN.trans (congrArg (· + 1) (natOfDn_dadd b b))))


-- 2. stock_unheld

def stock_unheld_wen_stmt : Prop :=
  ∀ (B : Type u) (same : B → B → Prop),
    (∀ b b', same b b' → same b' b) →
    (∀ b b' b'', same b b' → same b' b'' → same b b'') →
    ∀ (stock : DaoliKernelExport.List.{u} B) (d : DaoliKernelExport.DNat → B),
      (∀ m n, DaoliKernelExport.Lt m n → (same (d m) (d n) → DaoliKernelExport.DFalse)) →
      (∀ n, DaoliKernelExport.Exists.{u + 1} B
        (fun b => DaoliKernelExport.DAnd (DaoliKernelExport.Mem.{u} B b stock) (same b (d n)))) →
      DaoliKernelExport.DFalse

def stock_unheld_becoming_stmt : Prop :=
  ∀ (B : Type u) (same : B → B → Prop),
    (∀ b b', same b b' → same b' b) →
    (∀ b b' b'', same b b' → same b' b'' → same b b'') →
    ∀ (stock : List B) (d : Nat → B),
      (∀ m n, m < n → ¬ same (d m) (d n)) →
      ¬ ∀ n, ∃ b, b ∈ stock ∧ same b (d n)

theorem stock_unheld_wen_witness : stock_unheld_wen_stmt.{u} :=
  @DaoliKernelExport.stock_unheld.{u}

theorem stock_unheld_becoming_witness : stock_unheld_becoming_stmt.{u} :=
  fun _ _ hSymm hTrans => Becoming.Kernel.FiniteCounting.stock_unheld hSymm hTrans

theorem stock_unheld_equiv : stock_unheld_wen_stmt.{u} ↔ stock_unheld_becoming_stmt.{u} := by
  constructor
  · intro h B same hSymm hTrans stock d hDiff hCov
    have hDiff' : ∀ m n, DaoliKernelExport.Lt m n →
        (same (d (natOfDn m)) (d (natOfDn n)) → DaoliKernelExport.DFalse) :=
      fun m n hLt hSame => (dnot_iff_not _).mpr (hDiff (natOfDn m) (natOfDn n) ((lt_iff_natLt m n).mp hLt)) hSame
    have hCov' : ∀ n, DaoliKernelExport.Exists.{u + 1} B
        (fun b => DaoliKernelExport.DAnd (DaoliKernelExport.Mem.{u} B b (dlistOfList stock)) (same b (d (natOfDn n)))) := by
      intro n
      have ⟨b, hb, hSame⟩ := hCov (natOfDn n)
      exact DaoliKernelExport.Exists.mk b (DaoliKernelExport.DAnd.conj ((mem_dlistOfList_iff b stock).mpr hb) hSame)
    exact (dnot_iff_not _).mp (fun x => x) (h B same hSymm hTrans (dlistOfList stock) (fun n => d (natOfDn n)) hDiff' hCov')
  · intro h B same hSymm hTrans stock d hDiff hCov
    have hDiff' : ∀ m n, m < n → ¬ same (d (dnOfNat m)) (d (dnOfNat n)) :=
      fun m n hLt => (dnot_iff_not _).mp (hDiff (dnOfNat m) (dnOfNat n) ((lt_dnOfNat_iff m n).mpr hLt))
    have hCov' : ∀ n, ∃ b, b ∈ listOfDlist stock ∧ same b (d (dnOfNat n)) := by
      intro n
      have ⟨b, hAnd⟩ := (dexists_iff_exists _).mp (hCov (dnOfNat n))
      have ⟨hb, hSame⟩ := (dand_iff_and _ _).mp hAnd
      exact ⟨b, (mem_listOfDlist_iff b stock).mp hb, hSame⟩
    exact (dnot_iff_not _).mpr (h B same hSymm hTrans (listOfDlist stock) (fun n => d (dnOfNat n)) hDiff') hCov'


-- 3. indexed_stock_unheld

def indexed_stock_unheld_wen_stmt : Prop :=
  ∀ (A : Type u) (B : Type v) (same : B → B → Prop),
    (∀ b b', same b b' → same b' b) →
    (∀ b b' b'', same b b' → same b' b'' → same b b'') →
    ∀ (L : DaoliKernelExport.DNat) (r d : DaoliKernelExport.DNat → A → B),
      (∀ m n, DaoliKernelExport.Lt m n → ((∀ x, same (d m x) (d n x)) → DaoliKernelExport.DFalse)) →
      (∀ n, DaoliKernelExport.Exists.{1} DaoliKernelExport.DNat
        (fun i => DaoliKernelExport.DAnd (DaoliKernelExport.Lt i L) (∀ x, same (r i x) (d n x)))) →
      DaoliKernelExport.DFalse

def indexed_stock_unheld_becoming_stmt : Prop :=
  ∀ (A : Type u) (B : Type v) (same : B → B → Prop),
    (∀ b b', same b b' → same b' b) →
    (∀ b b' b'', same b b' → same b' b'' → same b b'') →
    ∀ (L : Nat) (r d : Nat → A → B),
      (∀ m n, m < n → ¬ ∀ x, same (d m x) (d n x)) →
      ¬ ∀ n, ∃ i, i < L ∧ ∀ x, same (r i x) (d n x)

theorem indexed_stock_unheld_wen_witness : indexed_stock_unheld_wen_stmt.{u, v} :=
  @DaoliKernelExport.indexed_stock_unheld.{u, v}

theorem indexed_stock_unheld_becoming_witness : indexed_stock_unheld_becoming_stmt.{u, v} :=
  fun _ _ _ hSymm hTrans L r d hDiff =>
    Becoming.Kernel.FiniteCounting.indexed_stock_unheld hSymm hTrans L r d hDiff

theorem indexed_stock_unheld_equiv :
    indexed_stock_unheld_wen_stmt.{u, v} ↔ indexed_stock_unheld_becoming_stmt.{u, v} := by
  constructor
  · intro h A B same hSymm hTrans L r d hDiff hCov
    have hDiff' : ∀ m n, DaoliKernelExport.Lt m n →
        ((∀ x, same (d (natOfDn m) x) (d (natOfDn n) x)) → DaoliKernelExport.DFalse) :=
      fun m n hLt hSame => (dnot_iff_not _).mpr (hDiff (natOfDn m) (natOfDn n) ((lt_iff_natLt m n).mp hLt)) hSame
    have hCov' : ∀ n, DaoliKernelExport.Exists.{1} DaoliKernelExport.DNat
        (fun i => DaoliKernelExport.DAnd (DaoliKernelExport.Lt i (dnOfNat L))
          (∀ x, same (r (natOfDn i) x) (d (natOfDn n) x))) := by
      intro n
      have ⟨i, hi, hSame⟩ := hCov (natOfDn n)
      refine DaoliKernelExport.Exists.mk (dnOfNat i) (DaoliKernelExport.DAnd.conj ((lt_dnOfNat_iff i L).mpr hi) ?_)
      intro x
      exact Eq.subst (motive := fun k => same (r k x) (d (natOfDn n) x)) (natOfDn_dnOfNat i).symm (hSame x)
    exact (dnot_iff_not _).mp (fun x => x)
      (h A B same hSymm hTrans (dnOfNat L) (fun i => r (natOfDn i)) (fun n => d (natOfDn n)) hDiff' hCov')
  · intro h A B same hSymm hTrans L r d hDiff hCov
    have hDiff' : ∀ m n, m < n → ¬ ∀ x, same (d (dnOfNat m) x) (d (dnOfNat n) x) :=
      fun m n hLt => (dnot_iff_not _).mp (hDiff (dnOfNat m) (dnOfNat n) ((lt_dnOfNat_iff m n).mpr hLt))
    have hCov' : ∀ n, ∃ i, i < natOfDn L ∧ ∀ x, same (r (dnOfNat i) x) (d (dnOfNat n) x) := by
      intro n
      have ⟨i, hAnd⟩ := (dexists_iff_exists _).mp (hCov (dnOfNat n))
      have ⟨hi, hSame⟩ := (dand_iff_and _ _).mp hAnd
      refine ⟨natOfDn i, (lt_iff_natLt i L).mp hi, ?_⟩
      intro x
      exact Eq.subst (motive := fun k => same (r k x) (d (dnOfNat n) x)) (dnOfNat_natOfDn i).symm (hSame x)
    exact (dnot_iff_not _).mpr
      (h A B same hSymm hTrans (natOfDn L) (fun i => r (dnOfNat i)) (fun n => d (dnOfNat n)) hDiff') hCov'


-- 4. no_injective_into_shorter_list

def no_injective_into_shorter_list_wen_stmt : Prop :=
  ∀ (α : Type u) (β : Type v) (xs : DaoliKernelExport.List.{u} α) (ys : DaoliKernelExport.List.{v} β),
    DaoliKernelExport.Distinct.{u} α xs →
    ∀ f : α → β,
      (∀ x, DaoliKernelExport.Mem.{u} α x xs → DaoliKernelExport.Mem.{v} β (f x) ys) →
      (∀ x y, DaoliKernelExport.Mem.{u} α x xs → DaoliKernelExport.Mem.{u} α y xs →
        DaoliKernelExport.DEq.{v + 1} β (f x) (f y) → DaoliKernelExport.DEq.{u + 1} α x y) →
      DaoliKernelExport.Lt (DaoliKernelExport.length.{v} β ys) (DaoliKernelExport.length.{u} α xs) →
      DaoliKernelExport.DFalse

def no_injective_into_shorter_list_becoming_stmt : Prop :=
  ∀ (α : Type u) (β : Type v) (xs : List α) (ys : List β),
    Becoming.Distinct xs →
    ∀ f : α → β,
      (∀ x, x ∈ xs → f x ∈ ys) →
      (∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y) →
      ys.length < xs.length → False

theorem no_injective_into_shorter_list_wen_witness :
    no_injective_into_shorter_list_wen_stmt.{u, v} :=
  @DaoliKernelExport.no_injective_into_shorter_list.{u, v}

theorem no_injective_into_shorter_list_becoming_witness :
    no_injective_into_shorter_list_becoming_stmt.{u, v} :=
  fun _ _ _ _ hDist f hCover hInj hShort =>
    Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list hDist f hCover hInj hShort

theorem no_injective_into_shorter_list_equiv :
    no_injective_into_shorter_list_wen_stmt.{u, v} ↔
      no_injective_into_shorter_list_becoming_stmt.{u, v} := by
  constructor
  · intro h α β xs ys hDist f hCover hInj hShort
    have hShort' : DaoliKernelExport.Lt
        (DaoliKernelExport.length.{v} β (dlistOfList ys))
        (DaoliKernelExport.length.{u} α (dlistOfList xs)) :=
      (lt_iff_natLt _ _).mpr
        (Eq.subst (motive := (· < natOfDn (DaoliKernelExport.length.{u} α (dlistOfList xs))))
          (length_dlistOfList ys).symm
          (Eq.subst (motive := (ys.length < ·)) (length_dlistOfList xs).symm hShort))
    exact (dnot_iff_not _).mp (fun x => x)
      (h α β (dlistOfList xs) (dlistOfList ys) ((distinct_dlistOfList_iff xs).mpr hDist) f
        (fun x hx => (mem_dlistOfList_iff (f x) ys).mpr (hCover x ((mem_dlistOfList_iff x xs).mp hx)))
        (fun x y hx hy hEq => (deq_iff_eq x y).mpr
          (hInj x y ((mem_dlistOfList_iff x xs).mp hx) ((mem_dlistOfList_iff y xs).mp hy) ((deq_iff_eq _ _).mp hEq)))
        hShort')
  · intro h α β xs ys hDist f hCover hInj hShort
    have hShort' : (listOfDlist ys).length < (listOfDlist xs).length :=
      Eq.subst (motive := (· < (listOfDlist xs).length)) (length_listOfDlist ys).symm
        (Eq.subst (motive := (natOfDn (DaoliKernelExport.length.{v} β ys) < ·))
          (length_listOfDlist xs).symm ((lt_iff_natLt _ _).mp hShort))
    exact (dnot_iff_not _).mpr
      (h α β (listOfDlist xs) (listOfDlist ys) ((distinct_listOfDlist_iff xs).mp hDist) f
        (fun x hx => (mem_listOfDlist_iff (f x) ys).mp (hCover x ((mem_listOfDlist_iff x xs).mpr hx)))
        (fun x y hx hy hEq => (deq_iff_eq _ _).mp
          (hInj x y ((mem_listOfDlist_iff x xs).mpr hx) ((mem_listOfDlist_iff y xs).mpr hy) ((deq_iff_eq _ _).mpr hEq))))
      hShort'


-- 5. distinct_of_distinctUnder

def distinct_of_distinctUnder_wen_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop),
    (∀ x, R x x) →
    ∀ xs : DaoliKernelExport.List.{u} α,
      DaoliKernelExport.DistinctUnder.{u} α R xs → DaoliKernelExport.Distinct.{u} α xs

def distinct_of_distinctUnder_becoming_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop),
    (∀ x, R x x) →
    ∀ xs : List α, Becoming.DistinctUnder R xs → Becoming.Distinct xs

theorem distinct_of_distinctUnder_wen_witness : distinct_of_distinctUnder_wen_stmt.{u} :=
  @DaoliKernelExport.distinct_of_distinctUnder.{u}

theorem distinct_of_distinctUnder_becoming_witness :
    distinct_of_distinctUnder_becoming_stmt.{u} :=
  fun _ _ hRefl _ hDist => Becoming.Kernel.FiniteCounting.distinct_of_distinctUnder hRefl hDist

theorem distinct_of_distinctUnder_equiv :
    distinct_of_distinctUnder_wen_stmt.{u} ↔ distinct_of_distinctUnder_becoming_stmt.{u} := by
  constructor
  · intro h α R hRefl xs hSep
    exact (distinct_dlistOfList_iff xs).mp (h α R hRefl (dlistOfList xs) ((distinctUnder_dlistOfList_iff R xs).mpr hSep))
  · intro h α R hRefl xs hSep
    exact (distinct_listOfDlist_iff xs).mpr (h α R hRefl (listOfDlist xs) ((distinctUnder_listOfDlist_iff R xs).mp hSep))


-- 6. eq_of_rel_of_distinctUnder

def eq_of_rel_of_distinctUnder_wen_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop),
    (∀ x y, R x y → R y x) →
    ∀ xs : DaoliKernelExport.List.{u} α,
      DaoliKernelExport.DistinctUnder.{u} α R xs →
      ∀ a b, DaoliKernelExport.Mem.{u} α a xs → DaoliKernelExport.Mem.{u} α b xs →
        R a b → DaoliKernelExport.DEq.{u + 1} α a b

def eq_of_rel_of_distinctUnder_becoming_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop),
    (∀ x y, R x y → R y x) →
    ∀ xs : List α, Becoming.DistinctUnder R xs → ∀ a b, a ∈ xs → b ∈ xs → R a b → a = b

theorem eq_of_rel_of_distinctUnder_wen_witness : eq_of_rel_of_distinctUnder_wen_stmt.{u} :=
  @DaoliKernelExport.eq_of_rel_of_distinctUnder.{u}

theorem eq_of_rel_of_distinctUnder_becoming_witness :
    eq_of_rel_of_distinctUnder_becoming_stmt.{u} :=
  fun _ _ hSymm _ hSep a b ha hb hRel =>
    Becoming.Kernel.FiniteCounting.eq_of_rel_of_distinctUnder (fun h => hSymm _ _ h) hSep a b ha hb hRel

theorem eq_of_rel_of_distinctUnder_equiv :
    eq_of_rel_of_distinctUnder_wen_stmt.{u} ↔ eq_of_rel_of_distinctUnder_becoming_stmt.{u} := by
  constructor
  · intro h α R hSymm xs hSep a b ha hb hRel
    exact (deq_iff_eq a b).mp
      (h α R hSymm (dlistOfList xs) ((distinctUnder_dlistOfList_iff R xs).mpr hSep) a b
        ((mem_dlistOfList_iff a xs).mpr ha) ((mem_dlistOfList_iff b xs).mpr hb) hRel)
  · intro h α R hSymm xs hSep a b ha hb hRel
    exact (deq_iff_eq a b).mpr
      (h α R hSymm (listOfDlist xs) ((distinctUnder_listOfDlist_iff R xs).mp hSep) a b
        ((mem_listOfDlist_iff a xs).mp ha) ((mem_listOfDlist_iff b xs).mp hb) hRel)


-- 7. card_lower_bound_of_pairwise_sep

def card_lower_bound_of_pairwise_sep_wen_stmt : Prop :=
  ∀ (α : Type u) (β : Type v) (R : α → α → Prop),
    (∀ x, R x x) →
    (∀ x y, R x y → R y x) →
    ∀ (xs : DaoliKernelExport.List.{u} α) (ys : DaoliKernelExport.List.{v} β),
      DaoliKernelExport.DistinctUnder.{u} α R xs →
      ∀ q : α → β,
        (∀ x, DaoliKernelExport.Mem.{u} α x xs → DaoliKernelExport.Mem.{v} β (q x) ys) →
        (∀ x y, DaoliKernelExport.Mem.{u} α x xs → DaoliKernelExport.Mem.{u} α y xs →
          DaoliKernelExport.DEq.{v + 1} β (q x) (q y) → R x y) →
        DaoliKernelExport.Le (DaoliKernelExport.length.{u} α xs) (DaoliKernelExport.length.{v} β ys)

def card_lower_bound_of_pairwise_sep_becoming_stmt : Prop :=
  ∀ (α : Type u) (β : Type v) (R : α → α → Prop),
    (∀ x, R x x) →
    (∀ x y, R x y → R y x) →
    ∀ (xs : List α) (ys : List β),
      Becoming.DistinctUnder R xs →
      ∀ q : α → β,
        (∀ x, x ∈ xs → q x ∈ ys) →
        (∀ x y, x ∈ xs → y ∈ xs → q x = q y → R x y) →
        xs.length ≤ ys.length

theorem card_lower_bound_of_pairwise_sep_wen_witness :
    card_lower_bound_of_pairwise_sep_wen_stmt.{u, v} :=
  @DaoliKernelExport.card_lower_bound_of_pairwise_sep.{u, v}

theorem card_lower_bound_of_pairwise_sep_becoming_witness :
    card_lower_bound_of_pairwise_sep_becoming_stmt.{u, v} :=
  fun _ _ _ hRefl hSymm _ _ hSep q hCover hSound =>
    Becoming.Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep
      hRefl (fun h => hSymm _ _ h) hSep q hCover hSound

theorem card_lower_bound_of_pairwise_sep_equiv :
    card_lower_bound_of_pairwise_sep_wen_stmt.{u, v} ↔
      card_lower_bound_of_pairwise_sep_becoming_stmt.{u, v} := by
  constructor
  · intro h α β R hRefl hSymm xs ys hSep q hCover hSound
    have hLe := (le_iff_natLe _ _).mp
      (h α β R hRefl hSymm (dlistOfList xs) (dlistOfList ys)
        ((distinctUnder_dlistOfList_iff R xs).mpr hSep) q
        (fun x hx => (mem_dlistOfList_iff (q x) ys).mpr (hCover x ((mem_dlistOfList_iff x xs).mp hx)))
        (fun x y hx hy hEq => hSound x y ((mem_dlistOfList_iff x xs).mp hx)
          ((mem_dlistOfList_iff y xs).mp hy) ((deq_iff_eq _ _).mp hEq)))
    exact Eq.subst (motive := (· ≤ ys.length)) (length_dlistOfList xs)
      (Eq.subst (motive := (natOfDn (DaoliKernelExport.length.{u} α (dlistOfList xs)) ≤ ·))
        (length_dlistOfList ys) hLe)
  · intro h α β R hRefl hSymm xs ys hSep q hCover hSound
    have hLe := h α β R hRefl hSymm (listOfDlist xs) (listOfDlist ys)
      ((distinctUnder_listOfDlist_iff R xs).mp hSep) q
      (fun x hx => (mem_listOfDlist_iff (q x) ys).mp (hCover x ((mem_listOfDlist_iff x xs).mpr hx)))
      (fun x y hx hy hEq => hSound x y ((mem_listOfDlist_iff x xs).mpr hx)
        ((mem_listOfDlist_iff y xs).mpr hy) ((deq_iff_eq _ _).mpr hEq))
    exact (le_iff_natLe _ _).mpr
      (Eq.subst (motive := (· ≤ natOfDn (DaoliKernelExport.length.{v} β ys))) (length_listOfDlist xs)
        (Eq.subst (motive := ((listOfDlist xs).length ≤ ·)) (length_listOfDlist ys) hLe))


-- 8. upto_length

def upto_length_wen_stmt : Prop :=
  ∀ M : DaoliKernelExport.DNat,
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.length.{0} DaoliKernelExport.DNat (DaoliKernelExport.upto M)) M

def upto_length_becoming_stmt : Prop :=
  ∀ M : Nat, (Becoming.Undecided.upto M).length = M

theorem upto_length_wen_witness : upto_length_wen_stmt :=
  DaoliKernelExport.upto_length

theorem upto_length_becoming_witness : upto_length_becoming_stmt :=
  Becoming.Kernel.FiniteCounting.upto_length

theorem upto_length_equiv : upto_length_wen_stmt ↔ upto_length_becoming_stmt := by
  constructor
  · intro h M
    have hEq := congrArg natOfDn ((deq_iff_eq _ _).mp (h (dnOfNat M)))
    exact Eq.subst (motive := fun k => (Becoming.Undecided.upto k).length = M)
      (natOfDn_dnOfNat M) (((length_upto_bridge (dnOfNat M)).symm.trans hEq).trans (natOfDn_dnOfNat M))
  · intro h M
    have hEq := (length_upto_bridge M).trans (h (natOfDn M))
    exact (deq_iff_eq _ _).mpr (natOfDn_inj hEq)


-- 9. nat_pigeonhole_bounded

def nat_pigeonhole_bounded_wen_stmt : Prop :=
  ∀ (M : DaoliKernelExport.DNat) (J : DaoliKernelExport.DNat → DaoliKernelExport.DNat),
    (∀ i, DaoliKernelExport.Le i M → DaoliKernelExport.Lt (J i) M) →
    DaoliKernelExport.Exists.{1} DaoliKernelExport.DNat fun i =>
      DaoliKernelExport.Exists.{1} DaoliKernelExport.DNat fun j =>
        DaoliKernelExport.DAnd (DaoliKernelExport.Lt i j)
          (DaoliKernelExport.DAnd (DaoliKernelExport.Le j M)
            (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat (J i) (J j)))

def nat_pigeonhole_bounded_becoming_stmt : Prop :=
  ∀ (M : Nat) (J : Nat → Nat),
    (∀ i, i ≤ M → J i < M) → ∃ i j, i < j ∧ j ≤ M ∧ J i = J j

theorem nat_pigeonhole_bounded_wen_witness : nat_pigeonhole_bounded_wen_stmt :=
  DaoliKernelExport.nat_pigeonhole_bounded

theorem nat_pigeonhole_bounded_becoming_witness : nat_pigeonhole_bounded_becoming_stmt :=
  Becoming.Kernel.FiniteCounting.nat_pigeonhole_bounded

theorem nat_pigeonhole_bounded_equiv :
    nat_pigeonhole_bounded_wen_stmt ↔ nat_pigeonhole_bounded_becoming_stmt := by
  constructor
  · intro h M J hBound
    have hB' : ∀ i, DaoliKernelExport.Le i (dnOfNat M) →
        DaoliKernelExport.Lt (dnOfNat (J (natOfDn i))) (dnOfNat M) :=
      fun i hLe => (lt_dnOfNat_iff _ _).mpr
        (hBound (natOfDn i) (Eq.subst (motive := (natOfDn i ≤ ·)) (natOfDn_dnOfNat M)
          ((le_iff_natLe i (dnOfNat M)).mp hLe)))
    have ⟨i, hRest⟩ := (dexists_iff_exists _).mp (h (dnOfNat M) (fun i => dnOfNat (J (natOfDn i))) hB')
    have ⟨j, hAnd⟩ := (dexists_iff_exists _).mp hRest
    have ⟨hLt, hRest2⟩ := (dand_iff_and _ _).mp hAnd
    have ⟨hLe, hEq⟩ := (dand_iff_and _ _).mp hRest2
    refine ⟨natOfDn i, natOfDn j, (lt_iff_natLt i j).mp hLt,
      Eq.subst (motive := (natOfDn j ≤ ·)) (natOfDn_dnOfNat M) ((le_iff_natLe j (dnOfNat M)).mp hLe), ?_⟩
    have hEqN := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
    exact (natOfDn_dnOfNat _).symm.trans (hEqN.trans (natOfDn_dnOfNat _))
  · intro h M J hBound
    have hB' : ∀ i, i ≤ natOfDn M → natOfDn (J (dnOfNat i)) < natOfDn M :=
      fun i hLe => (lt_iff_natLt _ _).mp (hBound (dnOfNat i)
        ((le_iff_natLe (dnOfNat i) M).mpr (Eq.subst (motive := (· ≤ natOfDn M)) (natOfDn_dnOfNat i).symm hLe)))
    have ⟨i, j, hLt, hLe, hEq⟩ := h (natOfDn M) (fun i => natOfDn (J (dnOfNat i))) hB'
    refine DaoliKernelExport.Exists.mk (dnOfNat i) (DaoliKernelExport.Exists.mk (dnOfNat j) ?_)
    refine DaoliKernelExport.DAnd.conj ((lt_dnOfNat_iff i j).mpr hLt) (DaoliKernelExport.DAnd.conj ?_ ?_)
    · exact (le_iff_natLe (dnOfNat j) M).mpr (Eq.subst (motive := (· ≤ natOfDn M)) (natOfDn_dnOfNat j).symm hLe)
    · exact (deq_iff_eq _ _).mpr (natOfDn_inj hEq)


/-! ## Section 2: Horizon Cut, Reserve Margin & Point of No Return (15 theorems) -/

-- 10. first_of_decided

def first_of_decided_wen_stmt : Prop :=
  ∀ (P Q : DaoliKernelExport.DNat → Prop),
    (∀ t, DaoliKernelExport.DOr (P t) (Q t)) →
    ∀ n, DaoliKernelExport.DOr
      (∀ t, DaoliKernelExport.Le t n → P t)
      (DaoliKernelExport.Exists.{1} DaoliKernelExport.DNat fun m =>
        DaoliKernelExport.DAnd (DaoliKernelExport.Le m n)
          (DaoliKernelExport.DAnd (Q m) (∀ t, DaoliKernelExport.Lt t m → P t)))

def first_of_decided_becoming_stmt : Prop :=
  ∀ (P Q : Nat → Prop),
    (∀ t, P t ∨ Q t) →
    ∀ n, (∀ t, t ≤ n → P t) ∨ ∃ m, m ≤ n ∧ Q m ∧ ∀ t, t < m → P t

theorem first_of_decided_wen_witness : first_of_decided_wen_stmt :=
  DaoliKernelExport.first_of_decided

theorem first_of_decided_becoming_witness : first_of_decided_becoming_stmt :=
  fun _ _ hDec n => Becoming.Kernel.FiniteCounting.first_of_decided hDec n

theorem first_of_decided_equiv : first_of_decided_wen_stmt ↔ first_of_decided_becoming_stmt := by
  constructor
  · intro h P Q hDec n
    have hDec' : ∀ t, DaoliKernelExport.DOr (P (natOfDn t)) (Q (natOfDn t)) :=
      fun t => (dor_iff_or _ _).mpr (hDec (natOfDn t))
    match (dor_iff_or _ _).mp (h (fun t => P (natOfDn t)) (fun t => Q (natOfDn t)) hDec' (dnOfNat n)) with
    | Or.inl hAll =>
      exact Or.inl fun t hLe =>
        Eq.subst (motive := P) (natOfDn_dnOfNat t) (hAll (dnOfNat t) ((le_dnOfNat_iff t n).mpr hLe))
    | Or.inr hEx =>
      have ⟨m, hAnd⟩ := (dexists_iff_exists _).mp hEx
      have ⟨hLe, hRest⟩ := (dand_iff_and _ _).mp hAnd
      have ⟨hQ, hBef⟩ := (dand_iff_and _ _).mp hRest
      refine Or.inr ⟨natOfDn m,
        Eq.subst (motive := (natOfDn m ≤ ·)) (natOfDn_dnOfNat n) ((le_iff_natLe m (dnOfNat n)).mp hLe),
        hQ, fun t hLt => ?_⟩
      exact Eq.subst (motive := P) (natOfDn_dnOfNat t)
        (hBef (dnOfNat t) ((lt_iff_natLt (dnOfNat t) m).mpr
          (Eq.subst (motive := (· < natOfDn m)) (natOfDn_dnOfNat t).symm hLt)))
  · intro h P Q hDec n
    have hDec' : ∀ t, P (dnOfNat t) ∨ Q (dnOfNat t) :=
      fun t => (dor_iff_or _ _).mp (hDec (dnOfNat t))
    match h (fun t => P (dnOfNat t)) (fun t => Q (dnOfNat t)) hDec' (natOfDn n) with
    | Or.inl hAll =>
      refine DaoliKernelExport.DOr.inl fun t hLe => ?_
      exact Eq.subst (motive := P) (dnOfNat_natOfDn t) (hAll (natOfDn t) ((le_iff_natLe t n).mp hLe))
    | Or.inr ⟨m, hLe, hQ, hBef⟩ =>
      refine DaoliKernelExport.DOr.inr (DaoliKernelExport.Exists.mk (dnOfNat m) ?_)
      refine DaoliKernelExport.DAnd.conj
        ((le_iff_natLe (dnOfNat m) n).mpr
          (Eq.subst (motive := (· ≤ natOfDn n)) (natOfDn_dnOfNat m).symm hLe))
        (DaoliKernelExport.DAnd.conj hQ fun t hLt => ?_)
      exact Eq.subst (motive := P) (dnOfNat_natOfDn t)
        (hBef (natOfDn t) (Eq.subst (motive := (natOfDn t < ·)) (natOfDn_dnOfNat m)
          ((lt_iff_natLt t (dnOfNat m)).mp hLt)))


-- 11. CutAt_iff_lt

def CutAt_iff_lt_wen_stmt : Prop :=
  ∀ (Rec : DaoliKernelExport.DNat → Prop),
    DaoliKernelExport.AntitoneNat Rec →
    ∀ (N : DaoliKernelExport.DNat),
      DaoliKernelExport.CutAt Rec N →
      ∀ (n : DaoliKernelExport.DNat),
        DaoliKernelExport.DAnd (Rec n → DaoliKernelExport.Lt n N) (DaoliKernelExport.Lt n N → Rec n)

def CutAt_iff_lt_becoming_stmt : Prop :=
  ∀ (Rec : Nat → Prop),
    Becoming.Kernel.FiniteCounting.AntitoneNat Rec →
    ∀ (N : Nat),
      Becoming.Kernel.FiniteCounting.CutAt Rec N →
      ∀ (n : Nat), Rec n ↔ n < N

theorem CutAt_iff_lt_wen_witness : CutAt_iff_lt_wen_stmt :=
  DaoliKernelExport.CutAt.iff_lt

theorem CutAt_iff_lt_becoming_witness : CutAt_iff_lt_becoming_stmt :=
  fun _ hAnti _ cut n => Becoming.Kernel.FiniteCounting.CutAt.iff_lt hAnti cut (n := n)

theorem CutAt_iff_lt_equiv : CutAt_iff_lt_wen_stmt ↔ CutAt_iff_lt_becoming_stmt := by
  constructor
  · intro h Rec hAnti N cut n
    have raw := h (fun t => Rec (natOfDn t)) ((antitoneNat_nat_iff Rec).mp hAnti)
      (dnOfNat N) ((cutAt_nat_iff Rec N).mp cut) (dnOfNat n)
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp raw
    exact ⟨fun hRec => (lt_dnOfNat_iff n N).mp (h1 (Eq.subst (motive := Rec) (natOfDn_dnOfNat n).symm hRec)),
           fun hLt => Eq.subst (motive := Rec) (natOfDn_dnOfNat n) (h2 ((lt_dnOfNat_iff n N).mpr hLt))⟩
  · intro h Rec hAnti N cut n
    have raw := h (fun t => Rec (dnOfNat t)) ((antitoneNat_dn_iff Rec).mp hAnti)
      (natOfDn N) ((cutAt_dn_iff Rec N).mp cut) (natOfDn n)
    refine (dand_iff_and _ _).mpr ⟨fun hRec => ?_, fun hLt => ?_⟩
    · exact (lt_iff_natLt n N).mpr (raw.mp (Eq.subst (motive := Rec) (dnOfNat_natOfDn n).symm hRec))
    · exact Eq.subst (motive := Rec) (dnOfNat_natOfDn n) (raw.mpr ((lt_iff_natLt n N).mp hLt))


-- 12. CutAt_unique

def CutAt_unique_wen_stmt : Prop :=
  ∀ (Rec : DaoliKernelExport.DNat → Prop) (N N' : DaoliKernelExport.DNat),
    DaoliKernelExport.CutAt Rec N → DaoliKernelExport.CutAt Rec N' →
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat N N'

def CutAt_unique_becoming_stmt : Prop :=
  ∀ (Rec : Nat → Prop) (N N' : Nat),
    Becoming.Kernel.FiniteCounting.CutAt Rec N →
    Becoming.Kernel.FiniteCounting.CutAt Rec N' →
    N = N'

theorem CutAt_unique_wen_witness : CutAt_unique_wen_stmt :=
  DaoliKernelExport.CutAt.unique

theorem CutAt_unique_becoming_witness : CutAt_unique_becoming_stmt :=
  fun _ _ _ cut cut' => Becoming.Kernel.FiniteCounting.CutAt.unique cut cut'

theorem CutAt_unique_equiv : CutAt_unique_wen_stmt ↔ CutAt_unique_becoming_stmt := by
  constructor
  · intro h Rec N N' cut cut'
    have hEq := (deq_iff_eq _ _).mp
      (h (fun t => Rec (natOfDn t)) (dnOfNat N) (dnOfNat N')
        ((cutAt_nat_iff Rec N).mp cut) ((cutAt_nat_iff Rec N').mp cut'))
    exact (natOfDn_dnOfNat N).symm.trans ((congrArg natOfDn hEq).trans (natOfDn_dnOfNat N'))
  · intro h Rec N N' cut cut'
    exact (deq_iff_eq _ _).mpr
      (natOfDn_inj (h (fun t => Rec (dnOfNat t)) (natOfDn N) (natOfDn N')
        ((cutAt_dn_iff Rec N).mp cut) ((cutAt_dn_iff Rec N').mp cut')))


-- 13. cutAt_of_past

def cutAt_of_past_wen_stmt : Prop :=
  ∀ (Rec : DaoliKernelExport.DNat → Prop),
    (∀ n, DaoliKernelExport.DOr (Rec n) (Rec n → DaoliKernelExport.DFalse)) →
    ∀ n, (Rec n → DaoliKernelExport.DFalse) →
      DaoliKernelExport.Exists.{1} DaoliKernelExport.DNat fun N =>
        DaoliKernelExport.DAnd (DaoliKernelExport.Le N n) (DaoliKernelExport.CutAt Rec N)

def cutAt_of_past_becoming_stmt : Prop :=
  ∀ (Rec : Nat → Prop),
    (∀ n, Rec n ∨ ¬ Rec n) →
    ∀ n, ¬ Rec n → ∃ N, N ≤ n ∧ Becoming.Kernel.FiniteCounting.CutAt Rec N

theorem cutAt_of_past_wen_witness : cutAt_of_past_wen_stmt :=
  DaoliKernelExport.cutAt_of_past

theorem cutAt_of_past_becoming_witness : cutAt_of_past_becoming_stmt :=
  fun _ decided _ past => Becoming.Kernel.FiniteCounting.cutAt_of_past decided past

theorem cutAt_of_past_equiv : cutAt_of_past_wen_stmt ↔ cutAt_of_past_becoming_stmt := by
  constructor
  · intro h Rec decided n past
    have decided' : ∀ t, DaoliKernelExport.DOr (Rec (natOfDn t)) (Rec (natOfDn t) → DaoliKernelExport.DFalse) :=
      fun t => match decided (natOfDn t) with
        | Or.inl hR => DaoliKernelExport.DOr.inl hR
        | Or.inr hN => DaoliKernelExport.DOr.inr ((dnot_iff_not _).mpr hN)
    have past' : Rec (natOfDn (dnOfNat n)) → DaoliKernelExport.DFalse :=
      (dnot_iff_not _).mpr fun hR => past (Eq.subst (motive := Rec) (natOfDn_dnOfNat n) hR)
    have ⟨N, hAnd⟩ := (dexists_iff_exists _).mp (h (fun t => Rec (natOfDn t)) decided' (dnOfNat n) past')
    have ⟨hLe, hCut⟩ := (dand_iff_and _ _).mp hAnd
    refine ⟨natOfDn N,
      Eq.subst (motive := (natOfDn N ≤ ·)) (natOfDn_dnOfNat n) ((le_iff_natLe N (dnOfNat n)).mp hLe), ?_⟩
    exact (cutAt_nat_iff Rec (natOfDn N)).mpr
      (Eq.subst (motive := DaoliKernelExport.CutAt (fun t => Rec (natOfDn t))) (dnOfNat_natOfDn N).symm hCut)
  · intro h Rec decided n past
    have decided' : ∀ t, Rec (dnOfNat t) ∨ ¬ Rec (dnOfNat t) :=
      fun t => match (dor_iff_or _ _).mp (decided (dnOfNat t)) with
        | Or.inl hR => Or.inl hR
        | Or.inr hN => Or.inr ((dnot_iff_not _).mp hN)
    have past' : ¬ Rec (dnOfNat (natOfDn n)) :=
      fun hR => (dnot_iff_not _).mp past (Eq.subst (motive := Rec) (dnOfNat_natOfDn n) hR)
    have ⟨N, hLe, hCut⟩ := h (fun t => Rec (dnOfNat t)) decided' (natOfDn n) past'
    refine DaoliKernelExport.Exists.mk (dnOfNat N) (DaoliKernelExport.DAnd.conj ?_ ?_)
    · exact (le_iff_natLe (dnOfNat N) n).mpr
        (Eq.subst (motive := (· ≤ natOfDn n)) (natOfDn_dnOfNat N).symm hLe)
    · exact (cutAt_dn_iff Rec (dnOfNat N)).mpr
        (Eq.subst (motive := Becoming.Kernel.FiniteCounting.CutAt (fun t => Rec (dnOfNat t)))
          (natOfDn_dnOfNat N).symm hCut)


-- 14. CutAt_turn_in_time_iff

def CutAt_turn_in_time_iff_wen_stmt : Prop :=
  ∀ (Rec : DaoliKernelExport.DNat → Prop),
    DaoliKernelExport.AntitoneNat Rec →
    ∀ (N : DaoliKernelExport.DNat),
      DaoliKernelExport.CutAt Rec N →
      ∀ (t δ : DaoliKernelExport.DNat),
        DaoliKernelExport.DAnd
          (Rec (DaoliKernelExport.dadd t δ) → DaoliKernelExport.Lt (DaoliKernelExport.dadd t δ) N)
          (DaoliKernelExport.Lt (DaoliKernelExport.dadd t δ) N → Rec (DaoliKernelExport.dadd t δ))

def CutAt_turn_in_time_iff_becoming_stmt : Prop :=
  ∀ (Rec : Nat → Prop),
    Becoming.Kernel.FiniteCounting.AntitoneNat Rec →
    ∀ (N : Nat),
      Becoming.Kernel.FiniteCounting.CutAt Rec N →
      ∀ (t δ : Nat), Rec (t + δ) ↔ t + δ < N

theorem CutAt_turn_in_time_iff_wen_witness : CutAt_turn_in_time_iff_wen_stmt :=
  DaoliKernelExport.CutAt.turn_in_time_iff

theorem CutAt_turn_in_time_iff_becoming_witness : CutAt_turn_in_time_iff_becoming_stmt :=
  fun _ hAnti _ cut t δ => Becoming.Kernel.FiniteCounting.CutAt.turn_in_time_iff hAnti cut t δ

theorem CutAt_turn_in_time_iff_equiv :
    CutAt_turn_in_time_iff_wen_stmt ↔ CutAt_turn_in_time_iff_becoming_stmt := by
  constructor
  · intro h Rec hAnti N cut t δ
    have raw := h (fun k => Rec (natOfDn k)) ((antitoneNat_nat_iff Rec).mp hAnti)
      (dnOfNat N) ((cutAt_nat_iff Rec N).mp cut) (dnOfNat t) (dnOfNat δ)
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp raw
    have hAddEq : natOfDn (DaoliKernelExport.dadd (dnOfNat t) (dnOfNat δ)) = t + δ :=
      (congrArg natOfDn (dnOfNat_add t δ).symm).trans (natOfDn_dnOfNat (t + δ))
    constructor
    · intro hRec
      have hLt := (lt_iff_natLt _ _).mp (h1 (Eq.subst (motive := Rec) hAddEq.symm hRec))
      exact Eq.subst (motive := (· < N)) hAddEq
        (Eq.subst (motive := (natOfDn (DaoliKernelExport.dadd (dnOfNat t) (dnOfNat δ)) < ·))
          (natOfDn_dnOfNat N) hLt)
    · intro hLt
      have hLt' : DaoliKernelExport.Lt (DaoliKernelExport.dadd (dnOfNat t) (dnOfNat δ)) (dnOfNat N) :=
        (lt_iff_natLt _ _).mpr
          (Eq.subst (motive := (· < natOfDn (dnOfNat N))) hAddEq.symm
            (Eq.subst (motive := (t + δ < ·)) (natOfDn_dnOfNat N).symm hLt))
      exact Eq.subst (motive := Rec) hAddEq (h2 hLt')
  · intro h Rec hAnti N cut t δ
    have raw := h (fun k => Rec (dnOfNat k)) ((antitoneNat_dn_iff Rec).mp hAnti)
      (natOfDn N) ((cutAt_dn_iff Rec N).mp cut) (natOfDn t) (natOfDn δ)
    have hAddEq : dnOfNat (natOfDn t + natOfDn δ) = DaoliKernelExport.dadd t δ :=
      (dnOfNat_add (natOfDn t) (natOfDn δ)).trans
        ((congrArg (fun a => DaoliKernelExport.dadd a (dnOfNat (natOfDn δ))) (dnOfNat_natOfDn t)).trans
          (congrArg (DaoliKernelExport.dadd t) (dnOfNat_natOfDn δ)))
    refine (dand_iff_and _ _).mpr ⟨fun hRec => ?_, fun hLt => ?_⟩
    · exact (lt_iff_natLt _ _).mpr
        (Eq.subst (motive := (· < natOfDn N)) (natOfDn_dadd t δ).symm
          (raw.mp (Eq.subst (motive := Rec) hAddEq.symm hRec)))
    · exact Eq.subst (motive := Rec) hAddEq
        (raw.mpr (Eq.subst (motive := (· < natOfDn N)) (natOfDn_dadd t δ) ((lt_iff_natLt _ _).mp hLt)))


-- 15. CutAt_late_turn_fails

def CutAt_late_turn_fails_wen_stmt : Prop :=
  ∀ (Rec : DaoliKernelExport.DNat → Prop),
    DaoliKernelExport.AntitoneNat Rec →
    ∀ (N : DaoliKernelExport.DNat),
      DaoliKernelExport.CutAt Rec N →
      ∀ (t δ : DaoliKernelExport.DNat),
        DaoliKernelExport.Le N (DaoliKernelExport.dadd t δ) →
        Rec (DaoliKernelExport.dadd t δ) → DaoliKernelExport.DFalse

def CutAt_late_turn_fails_becoming_stmt : Prop :=
  ∀ (Rec : Nat → Prop),
    Becoming.Kernel.FiniteCounting.AntitoneNat Rec →
    ∀ (N : Nat),
      Becoming.Kernel.FiniteCounting.CutAt Rec N →
      ∀ (t δ : Nat), N ≤ t + δ → ¬ Rec (t + δ)

theorem CutAt_late_turn_fails_wen_witness : CutAt_late_turn_fails_wen_stmt :=
  DaoliKernelExport.CutAt.late_turn_fails

theorem CutAt_late_turn_fails_becoming_witness : CutAt_late_turn_fails_becoming_stmt :=
  fun _ hAnti _ cut _ _ hLate => Becoming.Kernel.FiniteCounting.CutAt.late_turn_fails hAnti cut hLate

theorem CutAt_late_turn_fails_equiv :
    CutAt_late_turn_fails_wen_stmt ↔ CutAt_late_turn_fails_becoming_stmt := by
  constructor
  · intro h Rec hAnti N cut t δ hLate hRec
    have hAddEq : natOfDn (DaoliKernelExport.dadd (dnOfNat t) (dnOfNat δ)) = t + δ :=
      (congrArg natOfDn (dnOfNat_add t δ).symm).trans (natOfDn_dnOfNat (t + δ))
    have hLe : DaoliKernelExport.Le (dnOfNat N) (DaoliKernelExport.dadd (dnOfNat t) (dnOfNat δ)) :=
      (le_iff_natLe _ _).mpr
        (Eq.subst (motive := (natOfDn (dnOfNat N) ≤ ·)) hAddEq.symm
          (Eq.subst (motive := (· ≤ t + δ)) (natOfDn_dnOfNat N).symm hLate))
    exact (dnot_iff_not _).mp
      (h (fun k => Rec (natOfDn k)) ((antitoneNat_nat_iff Rec).mp hAnti)
        (dnOfNat N) ((cutAt_nat_iff Rec N).mp cut) (dnOfNat t) (dnOfNat δ) hLe)
      (Eq.subst (motive := Rec) hAddEq.symm hRec)
  · intro h Rec hAnti N cut t δ hLate hRec
    have hAddEq : dnOfNat (natOfDn t + natOfDn δ) = DaoliKernelExport.dadd t δ :=
      (dnOfNat_add (natOfDn t) (natOfDn δ)).trans
        ((congrArg (fun a => DaoliKernelExport.dadd a (dnOfNat (natOfDn δ))) (dnOfNat_natOfDn t)).trans
          (congrArg (DaoliKernelExport.dadd t) (dnOfNat_natOfDn δ)))
    have hLe : natOfDn N ≤ natOfDn t + natOfDn δ :=
      Eq.subst (motive := (natOfDn N ≤ ·)) (natOfDn_dadd t δ) ((le_iff_natLe _ _).mp hLate)
    exact (dnot_iff_not _).mpr
      (h (fun k => Rec (dnOfNat k)) ((antitoneNat_dn_iff Rec).mp hAnti)
        (natOfDn N) ((cutAt_dn_iff Rec N).mp cut) (natOfDn t) (natOfDn δ) hLe)
      (Eq.subst (motive := Rec) hAddEq.symm hRec)


-- 16. reserve_margin_viable_iff

def reserve_margin_viable_iff_wen_stmt : Prop :=
  ∀ (floor reserve d : DaoliKernelExport.DNat),
    DaoliKernelExport.Lt DaoliKernelExport.DNat.zero floor →
    DaoliKernelExport.Le floor reserve →
    DaoliKernelExport.DAnd
      (DaoliKernelExport.Le floor (DaoliKernelExport.sub reserve d) →
        DaoliKernelExport.Le d (DaoliKernelExport.sub reserve floor))
      (DaoliKernelExport.Le d (DaoliKernelExport.sub reserve floor) →
        DaoliKernelExport.Le floor (DaoliKernelExport.sub reserve d))

def reserve_margin_viable_iff_becoming_stmt : Prop :=
  ∀ (floor reserve d : Nat),
    0 < floor → floor ≤ reserve → (floor ≤ reserve - d ↔ d ≤ reserve - floor)

theorem reserve_margin_viable_iff_wen_witness : reserve_margin_viable_iff_wen_stmt :=
  DaoliKernelExport.reserve_margin_viable_iff

theorem reserve_margin_viable_iff_becoming_witness : reserve_margin_viable_iff_becoming_stmt :=
  fun _ _ d hPos hInit => Becoming.Kernel.FiniteCounting.reserve_margin_viable_iff (d := d) hPos hInit

theorem reserve_margin_viable_iff_equiv :
    reserve_margin_viable_iff_wen_stmt ↔ reserve_margin_viable_iff_becoming_stmt := by
  constructor
  · intro h floor reserve d hPos hInit
    have raw := h (dnOfNat floor) (dnOfNat reserve) (dnOfNat d)
      ((lt_dnOfNat_iff 0 floor).mpr hPos) ((le_dnOfNat_iff floor reserve).mpr hInit)
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp raw
    have hRD : DaoliKernelExport.sub (dnOfNat reserve) (dnOfNat d) = dnOfNat (reserve - d) :=
      (dnOfNat_sub reserve d).symm
    have hRF : DaoliKernelExport.sub (dnOfNat reserve) (dnOfNat floor) = dnOfNat (reserve - floor) :=
      (dnOfNat_sub reserve floor).symm
    constructor
    · intro hL
      have hL' : DaoliKernelExport.Le (dnOfNat floor) (DaoliKernelExport.sub (dnOfNat reserve) (dnOfNat d)) :=
        Eq.subst (motive := DaoliKernelExport.Le (dnOfNat floor)) hRD.symm ((le_dnOfNat_iff _ _).mpr hL)
      exact (le_dnOfNat_iff _ _).mp (Eq.subst (motive := DaoliKernelExport.Le (dnOfNat d)) hRF (h1 hL'))
    · intro hR
      have hR' : DaoliKernelExport.Le (dnOfNat d) (DaoliKernelExport.sub (dnOfNat reserve) (dnOfNat floor)) :=
        Eq.subst (motive := DaoliKernelExport.Le (dnOfNat d)) hRF.symm ((le_dnOfNat_iff _ _).mpr hR)
      exact (le_dnOfNat_iff _ _).mp (Eq.subst (motive := DaoliKernelExport.Le (dnOfNat floor)) hRD (h2 hR'))
  · intro h floor reserve d hPos hInit
    have raw := h (natOfDn floor) (natOfDn reserve) (natOfDn d)
      ((lt_iff_natLt DaoliKernelExport.DNat.zero floor).mp hPos) ((le_iff_natLe floor reserve).mp hInit)
    refine (dand_iff_and _ _).mpr ⟨fun hL => ?_, fun hR => ?_⟩
    · have hL' : natOfDn floor ≤ natOfDn reserve - natOfDn d :=
        Eq.subst (motive := (natOfDn floor ≤ ·)) (natOfDn_sub reserve d) ((le_iff_natLe _ _).mp hL)
      exact (le_iff_natLe _ _).mpr
        (Eq.subst (motive := (natOfDn d ≤ ·)) (natOfDn_sub reserve floor).symm (raw.mp hL'))
    · have hR' : natOfDn d ≤ natOfDn reserve - natOfDn floor :=
        Eq.subst (motive := (natOfDn d ≤ ·)) (natOfDn_sub reserve floor) ((le_iff_natLe _ _).mp hR)
      exact (le_iff_natLe _ _).mpr
        (Eq.subst (motive := (natOfDn floor ≤ ·)) (natOfDn_sub reserve d).symm (raw.mpr hR'))


-- 17. late_margin_breach

def late_margin_breach_wen_stmt : Prop :=
  ∀ (floor reserve d : DaoliKernelExport.DNat),
    DaoliKernelExport.Lt DaoliKernelExport.DNat.zero floor →
    DaoliKernelExport.Le floor reserve →
    DaoliKernelExport.Lt (DaoliKernelExport.sub reserve floor) d →
    DaoliKernelExport.Lt (DaoliKernelExport.sub reserve d) floor

def late_margin_breach_becoming_stmt : Prop :=
  ∀ (floor reserve d : Nat),
    0 < floor → floor ≤ reserve → reserve - floor < d → reserve - d < floor

theorem late_margin_breach_wen_witness : late_margin_breach_wen_stmt :=
  DaoliKernelExport.late_margin_breach

theorem late_margin_breach_becoming_witness : late_margin_breach_becoming_stmt :=
  fun _ _ _ hPos hInit hTooLate =>
    Becoming.Kernel.FiniteCounting.late_margin_breach hPos hInit hTooLate

theorem late_margin_breach_equiv : late_margin_breach_wen_stmt ↔ late_margin_breach_becoming_stmt := by
  constructor
  · intro h floor reserve d hPos hInit hTooLate
    have hTooLate' : DaoliKernelExport.Lt (DaoliKernelExport.sub (dnOfNat reserve) (dnOfNat floor)) (dnOfNat d) :=
      Eq.subst (motive := fun k => DaoliKernelExport.Lt k (dnOfNat d)) (dnOfNat_sub reserve floor)
        ((lt_dnOfNat_iff _ _).mpr hTooLate)
    have hRes := h (dnOfNat floor) (dnOfNat reserve) (dnOfNat d)
      ((lt_dnOfNat_iff 0 floor).mpr hPos) ((le_dnOfNat_iff floor reserve).mpr hInit) hTooLate'
    exact (lt_dnOfNat_iff _ _).mp
      (Eq.subst (motive := fun k => DaoliKernelExport.Lt k (dnOfNat floor)) (dnOfNat_sub reserve d).symm hRes)
  · intro h floor reserve d hPos hInit hTooLate
    have hTooLate' : natOfDn reserve - natOfDn floor < natOfDn d :=
      Eq.subst (motive := (· < natOfDn d)) (natOfDn_sub reserve floor) ((lt_iff_natLt _ _).mp hTooLate)
    have hRes := h (natOfDn floor) (natOfDn reserve) (natOfDn d)
      ((lt_iff_natLt DaoliKernelExport.DNat.zero floor).mp hPos) ((le_iff_natLe floor reserve).mp hInit) hTooLate'
    exact (lt_iff_natLt _ _).mpr
      (Eq.subst (motive := (· < natOfDn floor)) (natOfDn_sub reserve d).symm hRes)


-- 18. monotone_drain_antitone

def monotone_drain_antitone_wen_stmt : Prop :=
  ∀ (drain : DaoliKernelExport.DNat → DaoliKernelExport.DNat),
    DaoliKernelExport.MonotoneNat drain →
    ∀ (headroom : DaoliKernelExport.DNat),
      DaoliKernelExport.AntitoneNat (fun t => DaoliKernelExport.Le (drain t) headroom)

def monotone_drain_antitone_becoming_stmt : Prop :=
  ∀ (drain : Nat → Nat),
    Becoming.Kernel.FiniteCounting.MonotoneNat drain →
    ∀ (headroom : Nat),
      Becoming.Kernel.FiniteCounting.AntitoneNat (fun t => drain t ≤ headroom)

theorem monotone_drain_antitone_wen_witness : monotone_drain_antitone_wen_stmt :=
  DaoliKernelExport.monotone_drain_antitone

theorem monotone_drain_antitone_becoming_witness : monotone_drain_antitone_becoming_stmt :=
  fun _ hMono headroom => Becoming.Kernel.FiniteCounting.monotone_drain_antitone hMono headroom

theorem monotone_drain_antitone_equiv :
    monotone_drain_antitone_wen_stmt ↔ monotone_drain_antitone_becoming_stmt := by
  constructor
  · intro h drain hMono headroom m n hLe hHold
    have hAnti := h (fun t => dnOfNat (drain (natOfDn t))) ((monotoneNat_nat_iff drain).mp hMono) (dnOfNat headroom)
    have hHold' : DaoliKernelExport.Le (dnOfNat (drain (natOfDn (dnOfNat n)))) (dnOfNat headroom) :=
      (le_dnOfNat_iff _ _).mpr (Eq.subst (motive := fun k => drain k ≤ headroom) (natOfDn_dnOfNat n).symm hHold)
    have hRes := (le_dnOfNat_iff _ _).mp (hAnti (dnOfNat m) (dnOfNat n) ((le_dnOfNat_iff m n).mpr hLe) hHold')
    exact Eq.subst (motive := fun k => drain k ≤ headroom) (natOfDn_dnOfNat m) hRes
  · intro h drain hMono headroom m n hLe hHold
    have hAnti := h (fun t => natOfDn (drain (dnOfNat t))) ((monotoneNat_dn_iff drain).mp hMono) (natOfDn headroom)
    have hHold' : natOfDn (drain (dnOfNat (natOfDn n))) ≤ natOfDn headroom :=
      natLe_of_le (Eq.subst (motive := fun k => DaoliKernelExport.Le (drain k) headroom) (dnOfNat_natOfDn n).symm hHold)
    have hRes := (le_iff_natLe _ _).mpr (@hAnti (natOfDn m) (natOfDn n) ((le_iff_natLe m n).mp hLe) hHold')
    exact Eq.subst (motive := fun k => DaoliKernelExport.Le (drain k) headroom) (dnOfNat_natOfDn m) hRes


-- 19. monotone_reserve_antitone

def monotone_reserve_antitone_wen_stmt : Prop :=
  ∀ (floor reserve : DaoliKernelExport.DNat) (drain : DaoliKernelExport.DNat → DaoliKernelExport.DNat),
    DaoliKernelExport.Lt DaoliKernelExport.DNat.zero floor →
    DaoliKernelExport.Le floor reserve →
    DaoliKernelExport.MonotoneNat drain →
    DaoliKernelExport.AntitoneNat
      (fun t => DaoliKernelExport.Le floor (DaoliKernelExport.sub reserve (drain t)))

def monotone_reserve_antitone_becoming_stmt : Prop :=
  ∀ (floor reserve : Nat) (drain : Nat → Nat),
    0 < floor → floor ≤ reserve →
    Becoming.Kernel.FiniteCounting.MonotoneNat drain →
    Becoming.Kernel.FiniteCounting.AntitoneNat (fun t => floor ≤ reserve - drain t)

theorem monotone_reserve_antitone_wen_witness : monotone_reserve_antitone_wen_stmt :=
  DaoliKernelExport.monotone_reserve_antitone

theorem monotone_reserve_antitone_becoming_witness : monotone_reserve_antitone_becoming_stmt :=
  fun _ _ _ hPos hInit hMono => Becoming.Kernel.FiniteCounting.monotone_reserve_antitone hPos hInit hMono

theorem monotone_reserve_antitone_equiv :
    monotone_reserve_antitone_wen_stmt ↔ monotone_reserve_antitone_becoming_stmt := by
  constructor
  · intro h floor reserve drain hPos hInit hMono m n hLe hHold
    have hAnti := h (dnOfNat floor) (dnOfNat reserve) (fun t => dnOfNat (drain (natOfDn t)))
      ((lt_dnOfNat_iff 0 floor).mpr hPos) ((le_dnOfNat_iff floor reserve).mpr hInit)
      ((monotoneNat_nat_iff drain).mp hMono)
    have hHold' : DaoliKernelExport.Le (dnOfNat floor)
        (DaoliKernelExport.sub (dnOfNat reserve) (dnOfNat (drain (natOfDn (dnOfNat n))))) :=
      Eq.subst (motive := fun k => DaoliKernelExport.Le (dnOfNat floor) (DaoliKernelExport.sub (dnOfNat reserve) (dnOfNat (drain k))))
        (natOfDn_dnOfNat n).symm
        (Eq.subst (motive := DaoliKernelExport.Le (dnOfNat floor)) (dnOfNat_sub reserve (drain n))
          ((le_dnOfNat_iff _ _).mpr hHold))
    have hRes := (le_iff_natLe _ _).mp (hAnti (dnOfNat m) (dnOfNat n) ((le_dnOfNat_iff m n).mpr hLe) hHold')
    have hRes' := Eq.subst (motive := (natOfDn (dnOfNat floor) ≤ ·))
      (natOfDn_sub (dnOfNat reserve) (dnOfNat (drain (natOfDn (dnOfNat m))))) hRes
    exact Eq.subst (motive := (· ≤ reserve - drain m)) (natOfDn_dnOfNat floor)
      (Eq.subst (motive := fun k => natOfDn (dnOfNat floor) ≤ k - drain m) (natOfDn_dnOfNat reserve)
        (Eq.subst (motive := fun k => natOfDn (dnOfNat floor) ≤ natOfDn (dnOfNat reserve) - drain k) (natOfDn_dnOfNat m)
          (Eq.subst (motive := fun k => natOfDn (dnOfNat floor) ≤ natOfDn (dnOfNat reserve) - k)
            (natOfDn_dnOfNat (drain (natOfDn (dnOfNat m)))) hRes')))
  · intro h floor reserve drain hPos hInit hMono m n hLe hHold
    have hAnti := h (natOfDn floor) (natOfDn reserve) (fun t => natOfDn (drain (dnOfNat t)))
      ((lt_iff_natLt DaoliKernelExport.DNat.zero floor).mp hPos) ((le_iff_natLe floor reserve).mp hInit)
      ((monotoneNat_dn_iff drain).mp hMono)
    have hHold' : natOfDn floor ≤ natOfDn reserve - natOfDn (drain (dnOfNat (natOfDn n))) :=
      Eq.subst (motive := fun k => natOfDn floor ≤ natOfDn reserve - natOfDn (drain k)) (dnOfNat_natOfDn n).symm
        (Eq.subst (motive := (natOfDn floor ≤ ·)) (natOfDn_sub reserve (drain n))
          (natLe_of_le hHold))
    have hRes := le_of_natLe_nat (@hAnti (natOfDn m) (natOfDn n) ((le_iff_natLe m n).mp hLe) hHold')
    have hRes' := Eq.subst (motive := DaoliKernelExport.Le (dnOfNat (natOfDn floor)))
      (dnOfNat_sub (natOfDn reserve) (natOfDn (drain (dnOfNat (natOfDn m))))) hRes
    exact Eq.subst (motive := fun k => DaoliKernelExport.Le k (DaoliKernelExport.sub reserve (drain m)))
      (dnOfNat_natOfDn floor)
      (Eq.subst (motive := fun k => DaoliKernelExport.Le (dnOfNat (natOfDn floor)) (DaoliKernelExport.sub k (drain m)))
        (dnOfNat_natOfDn reserve)
        (Eq.subst (motive := fun k => DaoliKernelExport.Le (dnOfNat (natOfDn floor)) (DaoliKernelExport.sub (dnOfNat (natOfDn reserve)) (drain k)))
          (dnOfNat_natOfDn m)
          (Eq.subst (motive := fun k => DaoliKernelExport.Le (dnOfNat (natOfDn floor)) (DaoliKernelExport.sub (dnOfNat (natOfDn reserve)) k))
            (dnOfNat_natOfDn (drain (dnOfNat (natOfDn m)))) hRes')))



-- 20. Recoverable_earlier

def Recoverable_earlier_wen_stmt : Prop :=
  ∀ (C : Type u)
    (feasible keeps : (DaoliKernelExport.DNat → C → DaoliKernelExport.DNat) → Prop)
    (l : DaoliKernelExport.DNat → C → DaoliKernelExport.DNat)
    (N : DaoliKernelExport.DNat),
    DaoliKernelExport.Recoverable.{u} C feasible keeps l N →
    ∀ n : DaoliKernelExport.DNat,
      DaoliKernelExport.Le n N →
      DaoliKernelExport.Recoverable.{u} C feasible keeps l n

def Recoverable_earlier_becoming_stmt : Prop :=
  ∀ (C : Type u)
    (feasible keeps : (Nat → C → Nat) → Prop)
    (l : Nat → C → Nat)
    (N : Nat),
    Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l N →
    ∀ n : Nat, n ≤ N →
      Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l n

theorem Recoverable_earlier_wen_witness : Recoverable_earlier_wen_stmt.{u} :=
  @DaoliKernelExport.Recoverable.earlier.{u}

theorem Recoverable_earlier_becoming_witness : Recoverable_earlier_becoming_stmt.{u} :=
  fun _ _ _ _ _ rec _ hLe => Becoming.Kernel.FiniteCounting.Recoverable.earlier rec hLe

theorem Recoverable_earlier_equiv :
    Recoverable_earlier_wen_stmt.{u} ↔ Recoverable_earlier_becoming_stmt.{u} := by
  constructor
  · intro h C feasible keeps l N rec n hLe
    have hD := h C (feasibleOfNat feasible keeps) (fun _ => True) (lDn l) (dnOfNat N)
      ((recoverable_nat_iff feasible keeps l N).mp rec) (dnOfNat n) ((le_dnOfNat_iff n N).mpr hLe)
    exact (recoverable_nat_iff feasible keeps l n).mpr hD
  · intro h C feasible keeps l N rec n hLe
    have hN := h C (feasibleOfDn feasible keeps) (fun _ => True) (lNat l) (natOfDn N)
      ((recoverable_dn_iff feasible keeps l N).mp rec) (natOfDn n) ((le_iff_natLe n N).mp hLe)
    exact (recoverable_dn_iff feasible keeps l n).mpr hN


-- 21. NoReturnAt_recoverable_iff

def NoReturnAt_recoverable_iff_wen_stmt : Prop :=
  ∀ (C : Type u)
    (feasible keeps : (DaoliKernelExport.DNat → C → DaoliKernelExport.DNat) → Prop)
    (l : DaoliKernelExport.DNat → C → DaoliKernelExport.DNat)
    (N : DaoliKernelExport.DNat),
    DaoliKernelExport.NoReturnAt.{u} C feasible keeps l N →
    ∀ n : DaoliKernelExport.DNat,
      DaoliKernelExport.DAnd
        (DaoliKernelExport.Recoverable.{u} C feasible keeps l n → DaoliKernelExport.Lt n N)
        (DaoliKernelExport.Lt n N → DaoliKernelExport.Recoverable.{u} C feasible keeps l n)

def NoReturnAt_recoverable_iff_becoming_stmt : Prop :=
  ∀ (C : Type u)
    (feasible keeps : (Nat → C → Nat) → Prop)
    (l : Nat → C → Nat)
    (N : Nat),
    Becoming.Kernel.FiniteCounting.NoReturnAt feasible keeps l N →
    ∀ n : Nat, Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l n ↔ n < N

theorem NoReturnAt_recoverable_iff_wen_witness : NoReturnAt_recoverable_iff_wen_stmt.{u} :=
  @DaoliKernelExport.NoReturnAt.recoverable_iff.{u}

theorem NoReturnAt_recoverable_iff_becoming_witness : NoReturnAt_recoverable_iff_becoming_stmt.{u} :=
  fun _ _ _ _ _ point n =>
    Becoming.Kernel.FiniteCounting.NoReturnAt.recoverable_iff point (n := n)

theorem NoReturnAt_recoverable_iff_equiv :
    NoReturnAt_recoverable_iff_wen_stmt.{u} ↔ NoReturnAt_recoverable_iff_becoming_stmt.{u} := by
  constructor
  · intro h C feasible keeps l N point n
    have raw := h C (feasibleOfNat feasible keeps) (fun _ => True) (lDn l) (dnOfNat N)
      ((noReturnAt_nat_iff feasible keeps l N).mp point) (dnOfNat n)
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp raw
    exact ⟨fun hRec => (lt_dnOfNat_iff n N).mp (h1 ((recoverable_nat_iff feasible keeps l n).mp hRec)),
           fun hLt => (recoverable_nat_iff feasible keeps l n).mpr (h2 ((lt_dnOfNat_iff n N).mpr hLt))⟩
  · intro h C feasible keeps l N point n
    have raw := h C (feasibleOfDn feasible keeps) (fun _ => True) (lNat l) (natOfDn N)
      ((noReturnAt_dn_iff feasible keeps l N).mp point) (natOfDn n)
    exact (dand_iff_and _ _).mpr
      ⟨fun hRec => (lt_iff_natLt n N).mpr (raw.mp ((recoverable_dn_iff feasible keeps l n).mp hRec)),
       fun hLt => (recoverable_dn_iff feasible keeps l n).mpr (raw.mpr ((lt_iff_natLt n N).mp hLt))⟩


-- 22. NoReturnAt_unique

def NoReturnAt_unique_wen_stmt : Prop :=
  ∀ (C : Type u)
    (feasible keeps : (DaoliKernelExport.DNat → C → DaoliKernelExport.DNat) → Prop)
    (l : DaoliKernelExport.DNat → C → DaoliKernelExport.DNat)
    (N N' : DaoliKernelExport.DNat),
    DaoliKernelExport.NoReturnAt.{u} C feasible keeps l N →
    DaoliKernelExport.NoReturnAt.{u} C feasible keeps l N' →
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat N N'

def NoReturnAt_unique_becoming_stmt : Prop :=
  ∀ (C : Type u)
    (feasible keeps : (Nat → C → Nat) → Prop)
    (l : Nat → C → Nat)
    (N N' : Nat),
    Becoming.Kernel.FiniteCounting.NoReturnAt feasible keeps l N →
    Becoming.Kernel.FiniteCounting.NoReturnAt feasible keeps l N' →
    N = N'

theorem NoReturnAt_unique_wen_witness : NoReturnAt_unique_wen_stmt.{u} :=
  @DaoliKernelExport.NoReturnAt.unique.{u}

theorem NoReturnAt_unique_becoming_witness : NoReturnAt_unique_becoming_stmt.{u} :=
  fun _ _ _ _ _ _ point point' => Becoming.Kernel.FiniteCounting.NoReturnAt.unique point point'

theorem NoReturnAt_unique_equiv :
    NoReturnAt_unique_wen_stmt.{u} ↔ NoReturnAt_unique_becoming_stmt.{u} := by
  constructor
  · intro h C feasible keeps l N N' point point'
    have hEq := (deq_iff_eq _ _).mp
      (h C (feasibleOfNat feasible keeps) (fun _ => True) (lDn l) (dnOfNat N) (dnOfNat N')
        ((noReturnAt_nat_iff feasible keeps l N).mp point)
        ((noReturnAt_nat_iff feasible keeps l N').mp point'))
    exact (natOfDn_dnOfNat N).symm.trans ((congrArg natOfDn hEq).trans (natOfDn_dnOfNat N'))
  · intro h C feasible keeps l N N' point point'
    exact (deq_iff_eq _ _).mpr
      (natOfDn_inj (h C (feasibleOfDn feasible keeps) (fun _ => True) (lNat l) (natOfDn N) (natOfDn N')
        ((noReturnAt_dn_iff feasible keeps l N).mp point)
        ((noReturnAt_dn_iff feasible keeps l N').mp point')))


-- 23. NoReturnAt_parts

def NoReturnAt_parts_wen_stmt : Prop :=
  ∀ (C : Type u)
    (feasible keeps : (DaoliKernelExport.DNat → C → DaoliKernelExport.DNat) → Prop)
    (l : DaoliKernelExport.DNat → C → DaoliKernelExport.DNat)
    (N : DaoliKernelExport.DNat),
    DaoliKernelExport.NoReturnAt.{u} C feasible keeps l (DaoliKernelExport.DNat.succ N) →
    DaoliKernelExport.DAnd
      (DaoliKernelExport.Exists.{u + 1} (DaoliKernelExport.DNat → C → DaoliKernelExport.DNat)
        fun l' => DaoliKernelExport.DAnd (feasible l')
          (DaoliKernelExport.DAnd (DaoliKernelExport.AgreeUpTo.{u} C l' l N) (keeps l')))
      (∀ l', feasible l' →
        DaoliKernelExport.AgreeUpTo.{u} C l' l (DaoliKernelExport.DNat.succ N) →
        keeps l' → DaoliKernelExport.DFalse)

def NoReturnAt_parts_becoming_stmt : Prop :=
  ∀ (C : Type u)
    (feasible keeps : (Nat → C → Nat) → Prop)
    (l : Nat → C → Nat)
    (N : Nat),
    Becoming.Kernel.FiniteCounting.NoReturnAt feasible keeps l (N + 1) →
    (∃ l', feasible l' ∧ Becoming.Kernel.FiniteCounting.AgreeUpTo l' l N ∧ keeps l') ∧
      ∀ l', feasible l' → Becoming.Kernel.FiniteCounting.AgreeUpTo l' l (N + 1) → ¬ keeps l'

theorem NoReturnAt_parts_wen_witness : NoReturnAt_parts_wen_stmt.{u} :=
  @DaoliKernelExport.NoReturnAt.parts.{u}

theorem NoReturnAt_parts_becoming_witness : NoReturnAt_parts_becoming_stmt.{u} :=
  fun _ _ _ _ _ point => Becoming.Kernel.FiniteCounting.NoReturnAt.parts point

theorem NoReturnAt_parts_equiv :
    NoReturnAt_parts_wen_stmt.{u} ↔ NoReturnAt_parts_becoming_stmt.{u} := by
  constructor
  · intro h C feasible keeps l N point
    have raw := h C (feasibleOfNat feasible keeps) (fun _ => True) (lDn l) (dnOfNat N)
      ((noReturnAt_nat_iff feasible keeps l (N + 1)).mp point)
    have ⟨hRec, hAfter⟩ := (dand_iff_and _ _).mp raw
    constructor
    · exact (recoverable_nat_iff feasible keeps l N).mpr hRec
    · intro l' hFe hAg hKp
      have hFe' : feasibleOfNat feasible keeps (lDn l') :=
        ⟨l', hFe, hKp, fun s c => congrArg dnOfNat (congrArg (fun k => l' k c) (natOfDn_dnOfNat s))⟩
      exact (dnot_iff_not _).mp
        (hAfter (lDn l') hFe' ((agreeUpTo_lDn_iff l' l (N + 1)).mpr hAg)) trivial
  · intro h C feasible keeps l N point
    have ⟨hRec, hAfter⟩ := h C (feasibleOfDn feasible keeps) (fun _ => True) (lNat l) (natOfDn N)
      ((noReturnAt_dn_iff feasible keeps l (DaoliKernelExport.DNat.succ N)).mp point)
    refine (dand_iff_and _ _).mpr ⟨(recoverable_dn_iff feasible keeps l N).mpr hRec, ?_⟩
    intro l' hFe hAg hKp
    have hFe' : feasibleOfDn feasible keeps (lNat l') :=
      ⟨l', hFe, hKp, fun s c => (lDn_lNat_pt l' s c).symm⟩
    exact (dnot_iff_not _).mpr (hAfter (lNat l') hFe' ((agreeUpTo_lNat_iff l' l (DaoliKernelExport.DNat.succ N)).mpr hAg)) trivial


-- 24. noReturnAt_of_past

def noReturnAt_of_past_wen_stmt : Prop :=
  ∀ (C : Type u)
    (feasible keeps : (DaoliKernelExport.DNat → C → DaoliKernelExport.DNat) → Prop)
    (l : DaoliKernelExport.DNat → C → DaoliKernelExport.DNat),
    (∀ n, DaoliKernelExport.DOr
      (DaoliKernelExport.Recoverable.{u} C feasible keeps l n)
      (DaoliKernelExport.Recoverable.{u} C feasible keeps l n → DaoliKernelExport.DFalse)) →
    ∀ n, (DaoliKernelExport.Recoverable.{u} C feasible keeps l n → DaoliKernelExport.DFalse) →
      DaoliKernelExport.Exists.{1} DaoliKernelExport.DNat fun N =>
        DaoliKernelExport.DAnd (DaoliKernelExport.Le N n)
          (DaoliKernelExport.NoReturnAt.{u} C feasible keeps l N)

def noReturnAt_of_past_becoming_stmt : Prop :=
  ∀ (C : Type u)
    (feasible keeps : (Nat → C → Nat) → Prop)
    (l : Nat → C → Nat),
    (∀ n, Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l n ∨
      ¬ Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l n) →
    ∀ n, ¬ Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l n →
      ∃ N, N ≤ n ∧ Becoming.Kernel.FiniteCounting.NoReturnAt feasible keeps l N

theorem noReturnAt_of_past_wen_witness : noReturnAt_of_past_wen_stmt.{u} :=
  @DaoliKernelExport.noReturnAt_of_past.{u}

theorem noReturnAt_of_past_becoming_witness : noReturnAt_of_past_becoming_stmt.{u} :=
  fun _ _ _ _ decided _ past => Becoming.Kernel.FiniteCounting.noReturnAt_of_past decided past

theorem noReturnAt_of_past_equiv :
    noReturnAt_of_past_wen_stmt.{u} ↔ noReturnAt_of_past_becoming_stmt.{u} := by
  constructor
  · intro h C feasible keeps l decided n past
    have decided' : ∀ t, DaoliKernelExport.DOr
        (DaoliKernelExport.Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => True) (lDn l) t)
        (DaoliKernelExport.Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => True) (lDn l) t →
          DaoliKernelExport.DFalse) := by
      intro t
      match decided (natOfDn t) with
      | Or.inl hR =>
        exact DaoliKernelExport.DOr.inl
          (Eq.subst (motive := DaoliKernelExport.Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => True) (lDn l))
            (dnOfNat_natOfDn t) ((recoverable_nat_iff feasible keeps l (natOfDn t)).mp hR))
      | Or.inr hNot =>
        refine DaoliKernelExport.DOr.inr ((dnot_iff_not _).mpr fun hR => hNot ?_)
        exact (recoverable_nat_iff feasible keeps l (natOfDn t)).mpr
          (Eq.subst (motive := DaoliKernelExport.Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => True) (lDn l))
            (dnOfNat_natOfDn t).symm hR)
    have past' : DaoliKernelExport.Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => True)
        (lDn l) (dnOfNat n) → DaoliKernelExport.DFalse :=
      (dnot_iff_not _).mpr fun hR => past ((recoverable_nat_iff feasible keeps l n).mpr hR)
    have ⟨N, hAnd⟩ := (dexists_iff_exists _).mp
      (h C (feasibleOfNat feasible keeps) (fun _ => True) (lDn l) decided' (dnOfNat n) past')
    have ⟨hLe, hNR⟩ := (dand_iff_and _ _).mp hAnd
    refine ⟨natOfDn N,
      Eq.subst (motive := (natOfDn N ≤ ·)) (natOfDn_dnOfNat n) ((le_iff_natLe N (dnOfNat n)).mp hLe), ?_⟩
    exact (noReturnAt_nat_iff feasible keeps l (natOfDn N)).mpr
      (Eq.subst (motive := DaoliKernelExport.NoReturnAt.{u} C (feasibleOfNat feasible keeps) (fun _ => True) (lDn l))
        (dnOfNat_natOfDn N).symm hNR)
  · intro h C feasible keeps l decided n past
    have decided' : ∀ t,
        Becoming.Kernel.FiniteCounting.Recoverable (feasibleOfDn feasible keeps) (fun _ => True) (lNat l) t ∨
        ¬ Becoming.Kernel.FiniteCounting.Recoverable (feasibleOfDn feasible keeps) (fun _ => True) (lNat l) t := by
      intro t
      match (dor_iff_or _ _).mp (decided (dnOfNat t)) with
      | Or.inl hR =>
        exact Or.inl
          (Eq.subst (motive := Becoming.Kernel.FiniteCounting.Recoverable (feasibleOfDn feasible keeps) (fun _ => True) (lNat l))
            (natOfDn_dnOfNat t) ((recoverable_dn_iff feasible keeps l (dnOfNat t)).mp hR))
      | Or.inr hNot =>
        refine Or.inr fun hR => (dnot_iff_not _).mp hNot ?_
        exact (recoverable_dn_iff feasible keeps l (dnOfNat t)).mpr
          (Eq.subst (motive := Becoming.Kernel.FiniteCounting.Recoverable (feasibleOfDn feasible keeps) (fun _ => True) (lNat l))
            (natOfDn_dnOfNat t).symm hR)
    have past' : ¬ Becoming.Kernel.FiniteCounting.Recoverable (feasibleOfDn feasible keeps) (fun _ => True)
        (lNat l) (natOfDn n) :=
      fun hR => (dnot_iff_not _).mp past ((recoverable_dn_iff feasible keeps l n).mpr hR)
    have ⟨N, hLe, hNR⟩ := h C (feasibleOfDn feasible keeps) (fun _ => True) (lNat l) decided' (natOfDn n) past'
    refine DaoliKernelExport.Exists.mk (dnOfNat N) (DaoliKernelExport.DAnd.conj ?_ ?_)
    · exact (le_iff_natLe (dnOfNat N) n).mpr
        (Eq.subst (motive := (· ≤ natOfDn n)) (natOfDn_dnOfNat N).symm hLe)
    · exact (noReturnAt_dn_iff feasible keeps l (dnOfNat N)).mpr
        (Eq.subst (motive := Becoming.Kernel.FiniteCounting.NoReturnAt (feasibleOfDn feasible keeps) (fun _ => True) (lNat l))
          (natOfDn_dnOfNat N).symm hNR)


/-! ## Section 3: Finite Cycles & Graph Reachability (9 theorems) -/

-- 25. Reach_trans

def Reach_trans_wen_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop) (a b c : α),
    DaoliKernelExport.Reach.{u} α R a b →
    DaoliKernelExport.Reach.{u} α R b c →
    DaoliKernelExport.Reach.{u} α R a c

def Reach_trans_becoming_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop) (a b c : α),
    Becoming.Kernel.FiniteCounting.Reach R a b →
    Becoming.Kernel.FiniteCounting.Reach R b c →
    Becoming.Kernel.FiniteCounting.Reach R a c

theorem Reach_trans_wen_witness : Reach_trans_wen_stmt.{u} :=
  @DaoliKernelExport.Reach.trans.{u}

theorem Reach_trans_becoming_witness : Reach_trans_becoming_stmt.{u} :=
  fun _ _ _ _ _ p q => Becoming.Kernel.FiniteCounting.Reach.trans p q

theorem Reach_trans_equiv : Reach_trans_wen_stmt.{u} ↔ Reach_trans_becoming_stmt.{u} := by
  constructor
  · intro h α R a b c p q
    exact (reach_iff R a c).mp (h α R a b c ((reach_iff R a b).mpr p) ((reach_iff R b c).mpr q))
  · intro h α R a b c p q
    exact (reach_iff R a c).mpr (h α R a b c ((reach_iff R a b).mp p) ((reach_iff R b c).mp q))


-- 26. Reach_head_step

def Reach_head_step_wen_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop) (a b : α),
    DaoliKernelExport.Reach.{u} α R a b →
    DaoliKernelExport.Exists.{u + 1} α fun y => R a y

def Reach_head_step_becoming_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop) (a b : α),
    Becoming.Kernel.FiniteCounting.Reach R a b → ∃ y, R a y

theorem Reach_head_step_wen_witness : Reach_head_step_wen_stmt.{u} :=
  @DaoliKernelExport.Reach.head_step.{u}

theorem Reach_head_step_becoming_witness : Reach_head_step_becoming_stmt.{u} :=
  fun _ _ _ _ r => Becoming.Kernel.FiniteCounting.Reach.head_step r

theorem Reach_head_step_equiv :
    Reach_head_step_wen_stmt.{u} ↔ Reach_head_step_becoming_stmt.{u} := by
  constructor
  · intro h α R a b r
    exact (dexists_iff_exists _).mp (h α R a b ((reach_iff R a b).mpr r))
  · intro h α R a b r
    exact (dexists_iff_exists _).mpr (h α R a b ((reach_iff R a b).mp r))


-- 27. Reach_last_step

def Reach_last_step_wen_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop) (a b : α),
    DaoliKernelExport.Reach.{u} α R a b →
    DaoliKernelExport.DOr (R a b)
      (DaoliKernelExport.Exists.{u + 1} α fun y =>
        DaoliKernelExport.DAnd (DaoliKernelExport.Reach.{u} α R a y) (R y b))

def Reach_last_step_becoming_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop) (a b : α),
    Becoming.Kernel.FiniteCounting.Reach R a b →
    R a b ∨ ∃ y, Becoming.Kernel.FiniteCounting.Reach R a y ∧ R y b

theorem Reach_last_step_wen_witness : Reach_last_step_wen_stmt.{u} :=
  @DaoliKernelExport.Reach.last_step.{u}

theorem Reach_last_step_becoming_witness : Reach_last_step_becoming_stmt.{u} :=
  fun _ _ _ _ r => Becoming.Kernel.FiniteCounting.Reach.last_step r

theorem Reach_last_step_equiv :
    Reach_last_step_wen_stmt.{u} ↔ Reach_last_step_becoming_stmt.{u} := by
  constructor
  · intro h α R a b r
    match (dor_iff_or _ _).mp (h α R a b ((reach_iff R a b).mpr r)) with
    | Or.inl h1 => exact Or.inl h1
    | Or.inr hEx =>
      have ⟨y, hAnd⟩ := (dexists_iff_exists _).mp hEx
      have ⟨hAy, hYb⟩ := (dand_iff_and _ _).mp hAnd
      exact Or.inr ⟨y, (reach_iff R a y).mp hAy, hYb⟩
  · intro h α R a b r
    match h α R a b ((reach_iff R a b).mp r) with
    | Or.inl h1 => exact DaoliKernelExport.DOr.inl h1
    | Or.inr ⟨y, hAy, hYb⟩ =>
      exact DaoliKernelExport.DOr.inr
        (DaoliKernelExport.Exists.mk y (DaoliKernelExport.DAnd.conj ((reach_iff R a y).mpr hAy) hYb))


-- 28. exists_pred_chain

def exists_pred_chain_wen_stmt : Prop :=
  ∀ (α : Type u) (xs : DaoliKernelExport.List.{u} α) (R : α → α → Prop),
    DaoliKernelExport.HasPredecessors.{u} α xs R →
    ∀ x, DaoliKernelExport.Mem.{u} α x xs →
    ∀ N : DaoliKernelExport.DNat,
      DaoliKernelExport.Exists.{u + 1} (DaoliKernelExport.DNat → α) fun g =>
        DaoliKernelExport.DAnd
          (DaoliKernelExport.DEq.{u + 1} α (g DaoliKernelExport.DNat.zero) x)
          (DaoliKernelExport.DAnd
            (∀ n, DaoliKernelExport.Le n N → DaoliKernelExport.Mem.{u} α (g n) xs)
            (∀ n, DaoliKernelExport.Lt n N →
              DaoliKernelExport.StepIn.{u} α xs R (g (DaoliKernelExport.DNat.succ n)) (g n)))

def exists_pred_chain_becoming_stmt : Prop :=
  ∀ (α : Type u) (xs : List α) (R : α → α → Prop),
    Becoming.Kernel.FiniteCounting.HasPredecessors xs R →
    ∀ x, x ∈ xs →
    ∀ N : Nat,
      ∃ g : Nat → α,
        g 0 = x ∧ (∀ n, n ≤ N → g n ∈ xs) ∧
        (∀ n, n < N → Becoming.Kernel.FiniteCounting.StepIn xs R (g (n + 1)) (g n))

theorem exists_pred_chain_wen_witness : exists_pred_chain_wen_stmt.{u} :=
  @DaoliKernelExport.exists_pred_chain.{u}

theorem exists_pred_chain_becoming_witness : exists_pred_chain_becoming_stmt.{u} :=
  fun _ _ _ hPred x hx N => Becoming.Kernel.FiniteCounting.exists_pred_chain hPred x hx N

theorem exists_pred_chain_equiv :
    exists_pred_chain_wen_stmt.{u} ↔ exists_pred_chain_becoming_stmt.{u} := by
  constructor
  · intro h α xs R hPred x hx N
    have ⟨g, hAnd⟩ := (dexists_iff_exists _).mp
      (h α (dlistOfList xs) R ((hasPredecessors_dlistOfList_iff xs R).mpr hPred)
        x ((mem_dlistOfList_iff x xs).mpr hx) (dnOfNat N))
    have ⟨hg0, hRest⟩ := (dand_iff_and _ _).mp hAnd
    have ⟨hgMem, hgStep⟩ := (dand_iff_and _ _).mp hRest
    refine ⟨fun n => g (dnOfNat n), (deq_iff_eq _ _).mp hg0, ?_, ?_⟩
    · intro n hLe
      exact (mem_dlistOfList_iff _ xs).mp (hgMem (dnOfNat n) ((le_dnOfNat_iff n N).mpr hLe))
    · intro n hLt
      exact (stepIn_dlistOfList_iff xs R _ _).mp (hgStep (dnOfNat n) ((lt_dnOfNat_iff n N).mpr hLt))
  · intro h α xs R hPred x hx N
    have ⟨g, hg0, hgMem, hgStep⟩ := h α (listOfDlist xs) R
      ((hasPredecessors_listOfDlist_iff xs R).mp hPred) x ((mem_listOfDlist_iff x xs).mp hx) (natOfDn N)
    refine DaoliKernelExport.Exists.mk (fun n => g (natOfDn n)) ?_
    refine DaoliKernelExport.DAnd.conj ((deq_iff_eq _ _).mpr hg0) (DaoliKernelExport.DAnd.conj ?_ ?_)
    · intro n hLe
      exact (mem_listOfDlist_iff _ xs).mpr (hgMem (natOfDn n) ((le_iff_natLe n N).mp hLe))
    · intro n hLt
      exact (stepIn_listOfDlist_iff xs R _ _).mpr (hgStep (natOfDn n) ((lt_iff_natLt n N).mp hLt))


-- 29. reach_of_back_chain

def reach_of_back_chain_wen_stmt : Prop :=
  ∀ (α : Type u) (xs : DaoliKernelExport.List.{u} α) (R : α → α → Prop)
    (g : DaoliKernelExport.DNat → α) (N : DaoliKernelExport.DNat),
    (∀ n, DaoliKernelExport.Lt n N →
      DaoliKernelExport.StepIn.{u} α xs R (g (DaoliKernelExport.DNat.succ n)) (g n)) →
    ∀ d k : DaoliKernelExport.DNat,
      DaoliKernelExport.Le (DaoliKernelExport.dadd k (DaoliKernelExport.DNat.succ d)) N →
      DaoliKernelExport.PathIn.{u} α xs R
        (g (DaoliKernelExport.dadd k (DaoliKernelExport.DNat.succ d))) (g k)

def reach_of_back_chain_becoming_stmt : Prop :=
  ∀ (α : Type u) (xs : List α) (R : α → α → Prop)
    (g : Nat → α) (N : Nat),
    (∀ n, n < N → Becoming.Kernel.FiniteCounting.StepIn xs R (g (n + 1)) (g n)) →
    ∀ d k : Nat,
      k + (d + 1) ≤ N →
      Becoming.Kernel.FiniteCounting.PathIn xs R (g (k + (d + 1))) (g k)

theorem reach_of_back_chain_wen_witness : reach_of_back_chain_wen_stmt.{u} :=
  @DaoliKernelExport.reach_of_back_chain.{u}

theorem reach_of_back_chain_becoming_witness : reach_of_back_chain_becoming_stmt.{u} :=
  fun _ _ _ _ _ hgStep d k hLe => Becoming.Kernel.FiniteCounting.reach_of_back_chain hgStep d k hLe

theorem reach_of_back_chain_equiv :
    reach_of_back_chain_wen_stmt.{u} ↔ reach_of_back_chain_becoming_stmt.{u} := by
  constructor
  · intro h α xs R g N hgStep d k hLe
    have hgStep' : ∀ n, DaoliKernelExport.Lt n (dnOfNat N) →
        DaoliKernelExport.StepIn.{u} α (dlistOfList xs) R
          (g (natOfDn (DaoliKernelExport.DNat.succ n))) (g (natOfDn n)) :=
      fun n hLt => (stepIn_dlistOfList_iff xs R _ _).mpr
        (hgStep (natOfDn n)
          (Eq.subst (motive := (natOfDn n < ·)) (natOfDn_dnOfNat N) ((lt_iff_natLt n (dnOfNat N)).mp hLt)))
    have hAddEq : natOfDn (DaoliKernelExport.dadd (dnOfNat k) (DaoliKernelExport.DNat.succ (dnOfNat d))) =
        k + (d + 1) :=
      (congrArg natOfDn (dnOfNat_add k (d + 1)).symm).trans (natOfDn_dnOfNat (k + (d + 1)))
    have hLe' : DaoliKernelExport.Le
        (DaoliKernelExport.dadd (dnOfNat k) (DaoliKernelExport.DNat.succ (dnOfNat d))) (dnOfNat N) :=
      (le_iff_natLe _ _).mpr
        (Eq.subst (motive := (natOfDn _ ≤ ·)) (natOfDn_dnOfNat N).symm
          (Eq.subst (motive := (· ≤ N)) hAddEq.symm hLe))
    have hPath := (pathIn_dlistOfList_iff xs R _ _).mp
      (h α (dlistOfList xs) R (fun n => g (natOfDn n)) (dnOfNat N) hgStep' (dnOfNat d) (dnOfNat k) hLe')
    exact Eq.subst (motive := fun k' => Becoming.Kernel.FiniteCounting.PathIn xs R (g (k + (d + 1))) (g k')) (natOfDn_dnOfNat k)
      (Eq.subst (motive := fun a => Becoming.Kernel.FiniteCounting.PathIn xs R (g a) (g (natOfDn (dnOfNat k))))
        hAddEq hPath)
  · intro h α xs R g N hgStep d k hLe
    have hgStep' : ∀ n, n < natOfDn N →
        Becoming.Kernel.FiniteCounting.StepIn (listOfDlist xs) R
          (g (dnOfNat (n + 1))) (g (dnOfNat n)) :=
      fun n hLt => (stepIn_listOfDlist_iff xs R _ _).mp
        (hgStep (dnOfNat n)
          ((lt_iff_natLt (dnOfNat n) N).mpr
            (Eq.subst (motive := (· < natOfDn N)) (natOfDn_dnOfNat n).symm hLt)))
    have hAddEq : dnOfNat (natOfDn k + (natOfDn d + 1)) =
        DaoliKernelExport.dadd k (DaoliKernelExport.DNat.succ d) :=
      (dnOfNat_add (natOfDn k) (natOfDn d + 1)).trans
        ((congrArg (fun a => DaoliKernelExport.dadd a (DaoliKernelExport.DNat.succ (dnOfNat (natOfDn d)))) (dnOfNat_natOfDn k)).trans
          (congrArg (fun b => DaoliKernelExport.dadd k (DaoliKernelExport.DNat.succ b)) (dnOfNat_natOfDn d)))
    have hLe' : natOfDn k + (natOfDn d + 1) ≤ natOfDn N :=
      Eq.subst (motive := (· ≤ natOfDn N)) (natOfDn_dadd k (DaoliKernelExport.DNat.succ d))
        ((le_iff_natLe _ _).mp hLe)
    have hPath := (pathIn_listOfDlist_iff xs R _ _).mpr
      (h α (listOfDlist xs) R (fun n => g (dnOfNat n)) (natOfDn N) hgStep' (natOfDn d) (natOfDn k) hLe')
    exact Eq.subst (motive := fun k' => DaoliKernelExport.PathIn.{u} α xs R (g (DaoliKernelExport.dadd k (DaoliKernelExport.DNat.succ d))) (g k'))
      (dnOfNat_natOfDn k)
      (Eq.subst (motive := fun a => DaoliKernelExport.PathIn.{u} α xs R (g a) (g (dnOfNat (natOfDn k))))
        hAddEq hPath)


-- 30. hasPredecessors_iff_reached_from_cycle

def hasPredecessors_iff_reached_from_cycle_wen_stmt : Prop :=
  ∀ (α : Type u) (xs : DaoliKernelExport.List.{u} α) (R : α → α → Prop),
    DaoliKernelExport.DAnd
      (DaoliKernelExport.HasPredecessors.{u} α xs R →
        ∀ x, DaoliKernelExport.Mem.{u} α x xs →
          DaoliKernelExport.Exists.{u + 1} α fun c =>
            DaoliKernelExport.DAnd
              (DaoliKernelExport.PathIn.{u} α xs R c c)
              (DaoliKernelExport.PathIn.{u} α xs R c x))
      ((∀ x, DaoliKernelExport.Mem.{u} α x xs →
          DaoliKernelExport.Exists.{u + 1} α fun c =>
            DaoliKernelExport.DAnd
              (DaoliKernelExport.PathIn.{u} α xs R c c)
              (DaoliKernelExport.PathIn.{u} α xs R c x)) →
        DaoliKernelExport.HasPredecessors.{u} α xs R)

def hasPredecessors_iff_reached_from_cycle_becoming_stmt : Prop :=
  ∀ (α : Type u) (xs : List α) (R : α → α → Prop),
    Becoming.Kernel.FiniteCounting.HasPredecessors xs R ↔
      ∀ x, x ∈ xs → ∃ c,
        Becoming.Kernel.FiniteCounting.PathIn xs R c c ∧
        Becoming.Kernel.FiniteCounting.PathIn xs R c x

theorem hasPredecessors_iff_reached_from_cycle_wen_witness :
    hasPredecessors_iff_reached_from_cycle_wen_stmt.{u} :=
  @DaoliKernelExport.hasPredecessors_iff_reached_from_cycle.{u}

theorem hasPredecessors_iff_reached_from_cycle_becoming_witness :
    hasPredecessors_iff_reached_from_cycle_becoming_stmt.{u} :=
  fun α xs R =>
    Becoming.Kernel.FiniteCounting.hasPredecessors_iff_reached_from_cycle (α := α) (xs := xs) (R := R)

theorem hasPredecessors_iff_reached_from_cycle_equiv :
    hasPredecessors_iff_reached_from_cycle_wen_stmt.{u} ↔
      hasPredecessors_iff_reached_from_cycle_becoming_stmt.{u} := by
  constructor
  · intro h α xs R
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h α (dlistOfList xs) R)
    constructor
    · intro hPred x hx
      have ⟨c, hAnd⟩ := (dexists_iff_exists _).mp
        (h1 ((hasPredecessors_dlistOfList_iff xs R).mpr hPred) x ((mem_dlistOfList_iff x xs).mpr hx))
      have ⟨hCC, hCX⟩ := (dand_iff_and _ _).mp hAnd
      exact ⟨c, (pathIn_dlistOfList_iff xs R c c).mp hCC, (pathIn_dlistOfList_iff xs R c x).mp hCX⟩
    · intro hReach
      refine (hasPredecessors_dlistOfList_iff xs R).mp (h2 fun x hx => ?_)
      have ⟨c, hCC, hCX⟩ := hReach x ((mem_dlistOfList_iff x xs).mp hx)
      exact DaoliKernelExport.Exists.mk c
        (DaoliKernelExport.DAnd.conj ((pathIn_dlistOfList_iff xs R c c).mpr hCC)
          ((pathIn_dlistOfList_iff xs R c x).mpr hCX))
  · intro h α xs R
    have hIff := h α (listOfDlist xs) R
    refine (dand_iff_and _ _).mpr ⟨fun hPred x hx => ?_, fun hReach => ?_⟩
    · have ⟨c, hCC, hCX⟩ := hIff.mp
        ((hasPredecessors_listOfDlist_iff xs R).mp hPred) x ((mem_listOfDlist_iff x xs).mp hx)
      exact DaoliKernelExport.Exists.mk c
        (DaoliKernelExport.DAnd.conj ((pathIn_listOfDlist_iff xs R c c).mpr hCC)
          ((pathIn_listOfDlist_iff xs R c x).mpr hCX))
    · refine (hasPredecessors_listOfDlist_iff xs R).mpr (hIff.mpr fun x hx => ?_)
      have ⟨c, hAnd⟩ := (dexists_iff_exists _).mp (hReach x ((mem_listOfDlist_iff x xs).mpr hx))
      have ⟨hCC, hCX⟩ := (dand_iff_and _ _).mp hAnd
      exact ⟨c, (pathIn_listOfDlist_iff xs R c c).mp hCC, (pathIn_listOfDlist_iff xs R c x).mp hCX⟩


-- 31. exists_cycle_iff_nonempty

def exists_cycle_iff_nonempty_wen_stmt : Prop :=
  ∀ (α : Type u) (xs : DaoliKernelExport.List.{u} α) (R : α → α → Prop),
    DaoliKernelExport.HasPredecessors.{u} α xs R →
    DaoliKernelExport.DAnd
      ((DaoliKernelExport.Exists.{u + 1} α fun c => DaoliKernelExport.PathIn.{u} α xs R c c) →
        DaoliKernelExport.DEq.{u + 1} (DaoliKernelExport.List.{u} α) xs DaoliKernelExport.List.nil.{u} →
        DaoliKernelExport.DFalse)
      ((DaoliKernelExport.DEq.{u + 1} (DaoliKernelExport.List.{u} α) xs DaoliKernelExport.List.nil.{u} →
        DaoliKernelExport.DFalse) →
       DaoliKernelExport.Exists.{u + 1} α fun c => DaoliKernelExport.PathIn.{u} α xs R c c)

def exists_cycle_iff_nonempty_becoming_stmt : Prop :=
  ∀ (α : Type u) (xs : List α) (R : α → α → Prop),
    Becoming.Kernel.FiniteCounting.HasPredecessors xs R →
    ((∃ c, Becoming.Kernel.FiniteCounting.PathIn xs R c c) ↔ xs ≠ [])

theorem exists_cycle_iff_nonempty_wen_witness : exists_cycle_iff_nonempty_wen_stmt.{u} :=
  @DaoliKernelExport.exists_cycle_iff_nonempty.{u}

theorem exists_cycle_iff_nonempty_becoming_witness : exists_cycle_iff_nonempty_becoming_stmt.{u} :=
  fun _ _ _ hPred => Becoming.Kernel.FiniteCounting.exists_cycle_iff_nonempty hPred

theorem exists_cycle_iff_nonempty_equiv :
    exists_cycle_iff_nonempty_wen_stmt.{u} ↔ exists_cycle_iff_nonempty_becoming_stmt.{u} := by
  constructor
  · intro h α xs R hPred
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp
      (h α (dlistOfList xs) R ((hasPredecessors_dlistOfList_iff xs R).mpr hPred))
    constructor
    · intro ⟨c, hCC⟩ hNil
      have hEx : DaoliKernelExport.Exists.{u + 1} α fun c =>
          DaoliKernelExport.PathIn.{u} α (dlistOfList xs) R c c :=
        DaoliKernelExport.Exists.mk c ((pathIn_dlistOfList_iff xs R c c).mpr hCC)
      exact (dnot_iff_not _).mp (h1 hEx) ((deq_iff_eq _ _).mpr ((dlistOfList_eq_nil_iff xs).mpr hNil))
    · intro hNe
      have hNe' : DaoliKernelExport.DEq.{u + 1} (DaoliKernelExport.List.{u} α)
          (dlistOfList xs) DaoliKernelExport.List.nil.{u} → DaoliKernelExport.DFalse :=
        (dnot_iff_not _).mpr fun hNil => hNe ((dlistOfList_eq_nil_iff xs).mp ((deq_iff_eq _ _).mp hNil))
      have ⟨c, hCC⟩ := (dexists_iff_exists _).mp (h2 hNe')
      exact ⟨c, (pathIn_dlistOfList_iff xs R c c).mp hCC⟩
  · intro h α xs R hPred
    have hIff := h α (listOfDlist xs) R ((hasPredecessors_listOfDlist_iff xs R).mp hPred)
    refine (dand_iff_and _ _).mpr ⟨fun hEx hNil => ?_, fun hNe => ?_⟩
    · have ⟨c, hCC⟩ := (dexists_iff_exists _).mp hEx
      exact (dnot_iff_not _).mpr (hIff.mp ⟨c, (pathIn_listOfDlist_iff xs R c c).mp hCC⟩)
        ((listOfDlist_eq_nil_iff xs).mpr ((deq_iff_eq _ _).mp hNil))
    · have ⟨c, hCC⟩ := hIff.mpr fun hNil => (dnot_iff_not _).mp hNe ((deq_iff_eq _ _).mpr ((listOfDlist_eq_nil_iff xs).mp hNil))
      exact DaoliKernelExport.Exists.mk c ((pathIn_listOfDlist_iff xs R c c).mpr hCC)


-- 32. cycle_has_distinct_predecessor

def cycle_has_distinct_predecessor_wen_stmt : Prop :=
  ∀ (α : Type u) (xs : DaoliKernelExport.List.{u} α) (R : α → α → Prop) (x : α),
    (R x x → DaoliKernelExport.DFalse) →
    DaoliKernelExport.PathIn.{u} α xs R x x →
    DaoliKernelExport.Exists.{u + 1} α fun y =>
      DaoliKernelExport.DAnd (DaoliKernelExport.Mem.{u} α y xs)
        (DaoliKernelExport.DAnd (DaoliKernelExport.DEq.{u + 1} α y x → DaoliKernelExport.DFalse)
          (DaoliKernelExport.DAnd (R y x) (DaoliKernelExport.PathIn.{u} α xs R x y)))

def cycle_has_distinct_predecessor_becoming_stmt : Prop :=
  ∀ (α : Type u) (xs : List α) (R : α → α → Prop) (x : α),
    ¬ R x x → Becoming.Kernel.FiniteCounting.PathIn xs R x x →
    ∃ y, y ∈ xs ∧ y ≠ x ∧ R y x ∧ Becoming.Kernel.FiniteCounting.PathIn xs R x y

theorem cycle_has_distinct_predecessor_wen_witness : cycle_has_distinct_predecessor_wen_stmt.{u} :=
  @DaoliKernelExport.cycle_has_distinct_predecessor.{u}

theorem cycle_has_distinct_predecessor_becoming_witness :
    cycle_has_distinct_predecessor_becoming_stmt.{u} :=
  fun _ _ _ _ noSelf loop =>
    Becoming.Kernel.FiniteCounting.cycle_has_distinct_predecessor noSelf loop

theorem cycle_has_distinct_predecessor_equiv :
    cycle_has_distinct_predecessor_wen_stmt.{u} ↔
      cycle_has_distinct_predecessor_becoming_stmt.{u} := by
  constructor
  · intro h α xs R x noSelf loop
    have ⟨y, hAnd⟩ := (dexists_iff_exists _).mp
      (h α (dlistOfList xs) R x ((dnot_iff_not _).mpr noSelf) ((pathIn_dlistOfList_iff xs R x x).mpr loop))
    have ⟨hy, hRest⟩ := (dand_iff_and _ _).mp hAnd
    have ⟨hne, hRest2⟩ := (dand_iff_and _ _).mp hRest
    have ⟨hR, hPath⟩ := (dand_iff_and _ _).mp hRest2
    exact ⟨y, (mem_dlistOfList_iff y xs).mp hy,
      fun hEq => (dnot_iff_not _).mp hne ((deq_iff_eq y x).mpr hEq),
      hR, (pathIn_dlistOfList_iff xs R x y).mp hPath⟩
  · intro h α xs R x noSelf loop
    have ⟨y, hy, hne, hR, hPath⟩ := h α (listOfDlist xs) R x
      ((dnot_iff_not _).mp noSelf) ((pathIn_listOfDlist_iff xs R x x).mp loop)
    refine DaoliKernelExport.Exists.mk y (DaoliKernelExport.DAnd.conj ((mem_listOfDlist_iff y xs).mpr hy) ?_)
    exact DaoliKernelExport.DAnd.conj
      ((dnot_iff_not _).mpr fun hEq => hne ((deq_iff_eq y x).mp hEq))
      (DaoliKernelExport.DAnd.conj hR ((pathIn_listOfDlist_iff xs R x y).mpr hPath))


-- 33. singleton_hasPredecessors_iff

def singleton_hasPredecessors_iff_wen_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop) (x : α),
    DaoliKernelExport.DAnd
      (DaoliKernelExport.HasPredecessors.{u} α
        (DaoliKernelExport.List.cons.{u} x DaoliKernelExport.List.nil.{u}) R → R x x)
      (R x x → DaoliKernelExport.HasPredecessors.{u} α
        (DaoliKernelExport.List.cons.{u} x DaoliKernelExport.List.nil.{u}) R)

def singleton_hasPredecessors_iff_becoming_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop) (x : α),
    Becoming.Kernel.FiniteCounting.HasPredecessors [x] R ↔ R x x

theorem singleton_hasPredecessors_iff_wen_witness : singleton_hasPredecessors_iff_wen_stmt.{u} :=
  @DaoliKernelExport.singleton_hasPredecessors_iff.{u}

theorem singleton_hasPredecessors_iff_becoming_witness :
    singleton_hasPredecessors_iff_becoming_stmt.{u} :=
  fun _ R x => Becoming.Kernel.FiniteCounting.singleton_hasPredecessors_iff (R := R) x

theorem singleton_hasPredecessors_iff_equiv :
    singleton_hasPredecessors_iff_wen_stmt.{u} ↔ singleton_hasPredecessors_iff_becoming_stmt.{u} := by
  constructor
  · intro h α R x
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h α R x)
    exact ⟨fun hP => h1 ((hasPredecessors_dlistOfList_iff [x] R).mpr hP),
           fun hR => (hasPredecessors_dlistOfList_iff [x] R).mp (h2 hR)⟩
  · intro h α R x
    have hIff := h α R x
    exact (dand_iff_and _ _).mpr
      ⟨fun hP => hIff.mp ((hasPredecessors_dlistOfList_iff [x] R).mp hP),
       fun hR => (hasPredecessors_dlistOfList_iff [x] R).mpr (hIff.mpr hR)⟩


#print axioms two_ne_odd_wen_witness
#print axioms two_ne_odd_becoming_witness
#print axioms two_ne_odd_equiv
#print axioms stock_unheld_wen_witness
#print axioms stock_unheld_becoming_witness
#print axioms stock_unheld_equiv
#print axioms indexed_stock_unheld_wen_witness
#print axioms indexed_stock_unheld_becoming_witness
#print axioms indexed_stock_unheld_equiv
#print axioms no_injective_into_shorter_list_wen_witness
#print axioms no_injective_into_shorter_list_becoming_witness
#print axioms no_injective_into_shorter_list_equiv
#print axioms distinct_of_distinctUnder_wen_witness
#print axioms distinct_of_distinctUnder_becoming_witness
#print axioms distinct_of_distinctUnder_equiv
#print axioms eq_of_rel_of_distinctUnder_wen_witness
#print axioms eq_of_rel_of_distinctUnder_becoming_witness
#print axioms eq_of_rel_of_distinctUnder_equiv
#print axioms card_lower_bound_of_pairwise_sep_wen_witness
#print axioms card_lower_bound_of_pairwise_sep_becoming_witness
#print axioms card_lower_bound_of_pairwise_sep_equiv
#print axioms upto_length_wen_witness
#print axioms upto_length_becoming_witness
#print axioms upto_length_equiv
#print axioms nat_pigeonhole_bounded_wen_witness
#print axioms nat_pigeonhole_bounded_becoming_witness
#print axioms nat_pigeonhole_bounded_equiv
#print axioms first_of_decided_wen_witness
#print axioms first_of_decided_becoming_witness
#print axioms first_of_decided_equiv
#print axioms CutAt_iff_lt_wen_witness
#print axioms CutAt_iff_lt_becoming_witness
#print axioms CutAt_iff_lt_equiv
#print axioms CutAt_unique_wen_witness
#print axioms CutAt_unique_becoming_witness
#print axioms CutAt_unique_equiv
#print axioms cutAt_of_past_wen_witness
#print axioms cutAt_of_past_becoming_witness
#print axioms cutAt_of_past_equiv
#print axioms CutAt_turn_in_time_iff_wen_witness
#print axioms CutAt_turn_in_time_iff_becoming_witness
#print axioms CutAt_turn_in_time_iff_equiv
#print axioms CutAt_late_turn_fails_wen_witness
#print axioms CutAt_late_turn_fails_becoming_witness
#print axioms CutAt_late_turn_fails_equiv
#print axioms reserve_margin_viable_iff_wen_witness
#print axioms reserve_margin_viable_iff_becoming_witness
#print axioms reserve_margin_viable_iff_equiv
#print axioms late_margin_breach_wen_witness
#print axioms late_margin_breach_becoming_witness
#print axioms late_margin_breach_equiv
#print axioms monotone_drain_antitone_wen_witness
#print axioms monotone_drain_antitone_becoming_witness
#print axioms monotone_drain_antitone_equiv
#print axioms monotone_reserve_antitone_wen_witness
#print axioms monotone_reserve_antitone_becoming_witness
#print axioms monotone_reserve_antitone_equiv
#print axioms Recoverable_earlier_wen_witness
#print axioms Recoverable_earlier_becoming_witness
#print axioms Recoverable_earlier_equiv
#print axioms NoReturnAt_recoverable_iff_wen_witness
#print axioms NoReturnAt_recoverable_iff_becoming_witness
#print axioms NoReturnAt_recoverable_iff_equiv
#print axioms NoReturnAt_unique_wen_witness
#print axioms NoReturnAt_unique_becoming_witness
#print axioms NoReturnAt_unique_equiv
#print axioms NoReturnAt_parts_wen_witness
#print axioms NoReturnAt_parts_becoming_witness
#print axioms NoReturnAt_parts_equiv
#print axioms noReturnAt_of_past_wen_witness
#print axioms noReturnAt_of_past_becoming_witness
#print axioms noReturnAt_of_past_equiv
#print axioms Reach_trans_wen_witness
#print axioms Reach_trans_becoming_witness
#print axioms Reach_trans_equiv
#print axioms Reach_head_step_wen_witness
#print axioms Reach_head_step_becoming_witness
#print axioms Reach_head_step_equiv
#print axioms Reach_last_step_wen_witness
#print axioms Reach_last_step_becoming_witness
#print axioms Reach_last_step_equiv
#print axioms exists_pred_chain_wen_witness
#print axioms exists_pred_chain_becoming_witness
#print axioms exists_pred_chain_equiv
#print axioms reach_of_back_chain_wen_witness
#print axioms reach_of_back_chain_becoming_witness
#print axioms reach_of_back_chain_equiv
#print axioms hasPredecessors_iff_reached_from_cycle_wen_witness
#print axioms hasPredecessors_iff_reached_from_cycle_becoming_witness
#print axioms hasPredecessors_iff_reached_from_cycle_equiv
#print axioms exists_cycle_iff_nonempty_wen_witness
#print axioms exists_cycle_iff_nonempty_becoming_witness
#print axioms exists_cycle_iff_nonempty_equiv
#print axioms cycle_has_distinct_predecessor_wen_witness
#print axioms cycle_has_distinct_predecessor_becoming_witness
#print axioms cycle_has_distinct_predecessor_equiv
#print axioms singleton_hasPredecessors_iff_wen_witness
#print axioms singleton_hasPredecessors_iff_becoming_witness
#print axioms singleton_hasPredecessors_iff_equiv

end WenEquivalence.FiniteCounting
