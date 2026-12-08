import Becoming.Kernel.FiniteCounting
import WenCoreExport.DeriveCountingExport

set_option autoImplicit false

namespace WenCoreEquiv.DeriveCounting

open DaoliKernelExport

universe u v

/-!
Pure `Init`-only (axiom-free, hole-free, zero `propext`/`funext`/`simp`) equivalence bridge
between `Becoming.Kernel.FiniteCounting` and `WenCoreExport/DeriveCountingExport.lean`
(`导/限计导.wen`, 26 `FiniteCounting` theorems).
-/

-- ============================================================================
-- 1. Core Bridges (`DNat ↔ Nat`, `DEq/DAnd/DOr/DFalse/Exists`, `List`, `Reach`, `Bézout`)
-- ============================================================================

def dnOfNat : Nat → DNat
  | 0 => DNat.zero
  | n + 1 => DNat.succ (dnOfNat n)

def natOfDn : DNat → Nat
  | DNat.zero => 0
  | DNat.succ n => natOfDn n + 1

theorem nat_roundtrip (n : Nat) : natOfDn (dnOfNat n) = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem dnat_roundtrip (n : DNat) : dnOfNat (natOfDn n) = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg DNat.succ ih

theorem natOfDn_inj {a b : DNat} (h : natOfDn a = natOfDn b) : a = b :=
  (dnat_roundtrip a).symm.trans ((congrArg dnOfNat h).trans (dnat_roundtrip b))

theorem dadd_eq_add (a b : DNat) : natOfDn (dadd a b) = natOfDn a + natOfDn b := by
  induction a with
  | zero => exact (Nat.zero_add (natOfDn b)).symm
  | succ a ih =>
    change natOfDn (dadd a b) + 1 = (natOfDn a + 1) + natOfDn b
    rw [ih, Nat.succ_add]

theorem dn_add_eq (a b : Nat) : dnOfNat (a + b) = dadd (dnOfNat a) (dnOfNat b) :=
  natOfDn_inj ((nat_roundtrip _).trans
    ((congr (congrArg (· + ·) (nat_roundtrip a).symm) (nat_roundtrip b).symm).trans (dadd_eq_add _ _).symm))

theorem pred_eq_pred (n : DNat) : natOfDn (p3_pred n) = Nat.pred (natOfDn n) := by
  cases n <;> rfl

theorem sub_eq_sub (a b : DNat) : natOfDn (p3_sub a b) = natOfDn a - natOfDn b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change natOfDn (p3_pred (p3_sub a b)) = natOfDn a - (natOfDn b + 1)
    rw [pred_eq_pred, ih]
    rfl

theorem dn_sub_eq (a b : Nat) : dnOfNat (a - b) = p3_sub (dnOfNat a) (dnOfNat b) :=
  natOfDn_inj ((nat_roundtrip _).trans
    ((congr (congrArg (· - ·) (nat_roundtrip a).symm) (nat_roundtrip b).symm).trans (sub_eq_sub _ _).symm))

theorem mul_eq_mul (a b : DNat) : natOfDn (p3_mul a b) = natOfDn a * natOfDn b := by
  induction a with
  | zero => exact (Nat.zero_mul (natOfDn b)).symm
  | succ a ih =>
    change natOfDn (dadd (p3_mul a b) b) = (natOfDn a + 1) * natOfDn b
    rw [dadd_eq_add, ih, Nat.succ_mul]

theorem natLe_of_dnatLe {a b : DNat} (h : Le a b) : natOfDn a ≤ natOfDn b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ ih => exact Nat.le_succ_of_le ih

theorem dnatLe_of_natLe {a b : Nat} (h : a ≤ b) : Le (dnOfNat a) (dnOfNat b) := by
  induction h with
  | refl => exact Le.refl
  | step _ ih => exact Le.step _ ih

theorem dle_iff_le_dn (a b : DNat) : Le a b ↔ natOfDn a ≤ natOfDn b :=
  ⟨natLe_of_dnatLe, fun h => by
    have h1 := dnatLe_of_natLe h
    rw [dnat_roundtrip, dnat_roundtrip] at h1
    exact h1⟩

theorem dle_iff_le (a b : Nat) : Le (dnOfNat a) (dnOfNat b) ↔ a ≤ b :=
  ⟨fun h => by
    have h1 := natLe_of_dnatLe h
    rw [nat_roundtrip, nat_roundtrip] at h1
    exact h1, dnatLe_of_natLe⟩

theorem dlt_iff_lt_dn (a b : DNat) : p3_Lt a b ↔ natOfDn a < natOfDn b :=
  dle_iff_le_dn (DNat.succ a) b

theorem dlt_iff_lt (a b : Nat) : p3_Lt (dnOfNat a) (dnOfNat b) ↔ a < b :=
  dle_iff_le (a + 1) b

theorem deq_iff_eq {α : Sort _} (a b : α) : DEq α a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by cases h; exact DEq.refl⟩

theorem dfalse_iff_false : DFalse ↔ False :=
  Iff.intro (fun h => DFalse.rec (fun _ => False) h) (fun h => False.elim h)

theorem dnot_iff_not (A : Prop) : (A → DFalse) ↔ ¬ A :=
  ⟨fun h a => DFalse.rec (fun _ => False) (h a), fun h a => False.elim (h a)⟩

theorem dand_iff_and (P Q : Prop) : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => by cases h with | conj hp hq => exact ⟨hp, hq⟩,
   fun ⟨hp, hq⟩ => DAnd.conj hp hq⟩

theorem dor_iff_or (P Q : Prop) : DOr P Q ↔ P ∨ Q :=
  ⟨fun h => by cases h with | inl hp => exact Or.inl hp | inr hq => exact Or.inr hq,
   fun h => by cases h with | inl hp => exact DOr.inl hp | inr hq => exact DOr.inr hq⟩

theorem dexists_iff_exists {α : Sort _} (P : α → Prop) :
    DaoliKernelExport.Exists α P ↔ _root_.Exists P :=
  ⟨fun h => by cases h with | mk x hx => exact ⟨x, hx⟩,
   fun ⟨x, hx⟩ => DaoliKernelExport.Exists.mk x hx⟩

noncomputable def listToLean {A : Type u} : DaoliKernelExport.List.{u} A → _root_.List A
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons hd tl => hd :: listToLean tl

noncomputable def leanToList {A : Type u} : _root_.List A → DaoliKernelExport.List.{u} A
  | [] => DaoliKernelExport.List.nil
  | hd :: tl => DaoliKernelExport.List.cons hd (leanToList tl)

theorem length_leanToList {A : Type u} :
    ∀ xs : _root_.List A, natOfDn (p3_length.{u} A (leanToList xs)) = xs.length
  | [] => rfl
  | _ :: tl => congrArg Nat.succ (length_leanToList tl)

theorem length_listToLean {A : Type u} :
    ∀ xs : DaoliKernelExport.List.{u} A, natOfDn (p3_length.{u} A xs) = (listToLean xs).length
  | DaoliKernelExport.List.nil => rfl
  | DaoliKernelExport.List.cons _ tl => congrArg Nat.succ (length_listToLean tl)

theorem mem_nil_absurd {A : Type u} (x : A) (h : Mem.{u} A x (DaoliKernelExport.List.nil.{u})) : DFalse :=
  by cases h

theorem mem_leanToList_iff {A : Type u} (x : A) :
    ∀ xs : _root_.List A, Mem.{u} A x (leanToList xs) ↔ x ∈ xs
  | [] => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | hd :: tl =>
    Iff.intro
      (fun h => match h with
        | @Mem.head _ _ _ => .head _
        | @Mem.tail _ _ _ _ h' => .tail _ ((mem_leanToList_iff x tl).mp h'))
      (fun h => match h with
        | .head _ => @Mem.head.{u} A x (leanToList tl)
        | .tail _ h' => @Mem.tail.{u} A x hd (leanToList tl) ((mem_leanToList_iff x tl).mpr h'))

theorem mem_listToLean_iff {A : Type u} (x : A) :
    ∀ xs : DaoliKernelExport.List.{u} A, Mem.{u} A x xs ↔ x ∈ listToLean xs
  | DaoliKernelExport.List.nil =>
    Iff.intro (fun h => by cases h) (fun h => by cases h)
  | DaoliKernelExport.List.cons hd tl =>
    Iff.intro
      (fun h => match h with
        | @Mem.head _ _ _ => .head _
        | @Mem.tail _ _ _ _ h' => .tail _ ((mem_listToLean_iff x tl).mp h'))
      (fun h => match h with
        | .head _ => @Mem.head.{u} A x tl
        | .tail _ h' => @Mem.tail.{u} A x hd tl ((mem_listToLean_iff x tl).mpr h'))

theorem distinct_leanToList_iff {A : Type u} :
    ∀ xs : _root_.List A, Distinct.{u} A (leanToList xs) ↔ Becoming.Distinct xs
  | [] => Iff.intro (fun _ => trivial) (fun _ => DTrue.intro)
  | hd :: tl =>
    Iff.intro
      (fun h =>
         let ⟨hNot, hRest⟩ := (dand_iff_and _ _).mp h
         ⟨fun hM => (dnot_iff_not _).mp hNot ((mem_leanToList_iff hd tl).mpr hM),
          (distinct_leanToList_iff tl).mp hRest⟩)
      (fun ⟨hNot, hRest⟩ =>
         (dand_iff_and _ _).mpr
           ⟨(dnot_iff_not _).mpr (fun hM => hNot ((mem_leanToList_iff hd tl).mp hM)),
            (distinct_leanToList_iff tl).mpr hRest⟩)

theorem distinct_listToLean_iff {A : Type u} :
    ∀ xs : DaoliKernelExport.List.{u} A, Distinct.{u} A xs ↔ Becoming.Distinct (listToLean xs)
  | DaoliKernelExport.List.nil => Iff.intro (fun _ => trivial) (fun _ => DTrue.intro)
  | DaoliKernelExport.List.cons hd tl =>
    Iff.intro
      (fun h =>
         let ⟨hNot, hRest⟩ := (dand_iff_and _ _).mp h
         ⟨fun hM => (dnot_iff_not _).mp hNot ((mem_listToLean_iff hd tl).mpr hM),
          (distinct_listToLean_iff tl).mp hRest⟩)
      (fun ⟨hNot, hRest⟩ =>
         (dand_iff_and _ _).mpr
           ⟨(dnot_iff_not _).mpr (fun hM => hNot ((mem_listToLean_iff hd tl).mp hM)),
            (distinct_listToLean_iff tl).mpr hRest⟩)

theorem distinctUnder_leanToList_iff {A : Type u} (R : A → A → Prop) :
    ∀ xs : _root_.List A, DistinctUnder.{u} A R (leanToList xs) ↔ Becoming.DistinctUnder R xs
  | [] => Iff.intro (fun _ => trivial) (fun _ => DTrue.intro)
  | _ :: tl =>
    Iff.intro
      (fun h =>
         let ⟨hApart, hRest⟩ := (dand_iff_and _ _).mp h
         ⟨fun y hy hR => (dnot_iff_not _).mp (hApart y ((mem_leanToList_iff y tl).mpr hy)) hR,
          (distinctUnder_leanToList_iff R tl).mp hRest⟩)
      (fun ⟨hApart, hRest⟩ =>
         (dand_iff_and _ _).mpr
           ⟨fun y hy hR => False.elim (hApart y ((mem_leanToList_iff y tl).mp hy) hR),
            (distinctUnder_leanToList_iff R tl).mpr hRest⟩)

theorem distinctUnder_listToLean_iff {A : Type u} (R : A → A → Prop) :
    ∀ xs : DaoliKernelExport.List.{u} A,
      DistinctUnder.{u} A R xs ↔ Becoming.DistinctUnder R (listToLean xs)
  | DaoliKernelExport.List.nil => Iff.intro (fun _ => trivial) (fun _ => DTrue.intro)
  | DaoliKernelExport.List.cons _ tl =>
    Iff.intro
      (fun h =>
         let ⟨hApart, hRest⟩ := (dand_iff_and _ _).mp h
         ⟨fun y hy hR => (dnot_iff_not _).mp (hApart y ((mem_listToLean_iff y tl).mpr hy)) hR,
          (distinctUnder_listToLean_iff R tl).mp hRest⟩)
      (fun ⟨hApart, hRest⟩ =>
         (dand_iff_and _ _).mpr
           ⟨fun y hy hR => False.elim (hApart y ((mem_listToLean_iff y tl).mp hy) hR),
            (distinctUnder_listToLean_iff R tl).mpr hRest⟩)

theorem leanToList_eq_nil_iff {A : Type u} (xs : _root_.List A) :
    leanToList xs = DaoliKernelExport.List.nil.{u} ↔ xs = [] :=
  match xs with
  | [] => Iff.intro (fun _ => rfl) (fun _ => rfl)
  | _ :: _ => Iff.intro (fun h => by cases h) (fun h => by cases h)

theorem listToLean_eq_nil_iff {A : Type u} (xs : DaoliKernelExport.List.{u} A) :
    listToLean xs = [] ↔ xs = DaoliKernelExport.List.nil.{u} :=
  match xs with
  | DaoliKernelExport.List.nil => Iff.intro (fun _ => rfl) (fun _ => rfl)
  | DaoliKernelExport.List.cons _ _ => Iff.intro (fun h => by cases h) (fun h => by cases h)

-- ============================================================================
-- 2. Bridges for Deadlines, Courses, Cycles & Euclid GCD
-- ============================================================================

theorem antitoneNat_dn_iff (Rec : DNat → Prop) :
    fc_AntitoneNat Rec ↔ Becoming.Kernel.FiniteCounting.AntitoneNat (fun n => Rec (dnOfNat n)) :=
  ⟨fun h m n hLe hn => h (dnOfNat m) (dnOfNat n) ((dle_iff_le m n).mpr hLe) hn,
   fun h m n hLe hn =>
     Eq.subst (motive := Rec) (dnat_roundtrip m)
       (h ((dle_iff_le_dn m n).mp hLe)
         (Eq.subst (motive := Rec) (dnat_roundtrip n).symm hn))⟩

theorem antitoneNat_nat_iff (Rec : Nat → Prop) :
    Becoming.Kernel.FiniteCounting.AntitoneNat Rec ↔ fc_AntitoneNat (fun n => Rec (natOfDn n)) :=
  ⟨fun h m n hLe hn => h ((dle_iff_le_dn m n).mp hLe) hn,
   fun h m n hLe hn =>
     Eq.subst (motive := Rec) (nat_roundtrip m)
       (h (dnOfNat m) (dnOfNat n) ((dle_iff_le m n).mpr hLe)
         (Eq.subst (motive := Rec) (nat_roundtrip n).symm hn))⟩

theorem monotoneNat_dn_iff (f : DNat → DNat) :
    fc_MonotoneNat f ↔
      Becoming.Kernel.FiniteCounting.MonotoneNat (fun n => natOfDn (f (dnOfNat n))) :=
  ⟨fun h m n hLe => natLe_of_dnatLe (h (dnOfNat m) (dnOfNat n) ((dle_iff_le m n).mpr hLe)),
   fun h m n hLe =>
     Eq.subst (motive := fun x => Le x (f n)) (dnat_roundtrip (f m))
       (Eq.subst (motive := fun y => Le (dnOfNat (natOfDn (f m))) y) (dnat_roundtrip (f n))
         (Eq.subst (motive := fun a => Le (dnOfNat (natOfDn (f a))) (dnOfNat (natOfDn (f n))))
           (dnat_roundtrip m)
           (Eq.subst (motive := fun b =>
               Le (dnOfNat (natOfDn (f (dnOfNat (natOfDn m))))) (dnOfNat (natOfDn (f b))))
             (dnat_roundtrip n)
             (dnatLe_of_natLe (h ((dle_iff_le_dn m n).mp hLe))))))⟩

theorem monotoneNat_nat_iff (f : Nat → Nat) :
    Becoming.Kernel.FiniteCounting.MonotoneNat f ↔ fc_MonotoneNat (fun n => dnOfNat (f (natOfDn n))) :=
  ⟨fun h m n hLe => dnatLe_of_natLe (h ((dle_iff_le_dn m n).mp hLe)),
   fun h m n hLe =>
     Eq.subst (motive := fun x => x ≤ f n) (nat_roundtrip (f m))
       (Eq.subst (motive := fun y => natOfDn (dnOfNat (f m)) ≤ y) (nat_roundtrip (f n))
         (Eq.subst (motive := fun a => natOfDn (dnOfNat (f a)) ≤ natOfDn (dnOfNat (f n)))
           (nat_roundtrip m)
           (Eq.subst (motive := fun b =>
               natOfDn (dnOfNat (f (natOfDn (dnOfNat m)))) ≤ natOfDn (dnOfNat (f b)))
             (nat_roundtrip n)
             (natLe_of_dnatLe (h (dnOfNat m) (dnOfNat n) ((dle_iff_le m n).mpr hLe))))))⟩

theorem cutAt_dn_iff (Rec : DNat → Prop) (N : DNat) :
    fc_CutAt Rec N ↔ Becoming.Kernel.FiniteCounting.CutAt (fun n => Rec (dnOfNat n)) (natOfDn N) :=
  ⟨fun h =>
     ⟨fun hN => (dnot_iff_not _).mp (fstP _ _ h)
        (Eq.subst (motive := Rec) (dnat_roundtrip N) hN),
      fun n hLt => sndP _ _ h (dnOfNat n)
        ((dlt_iff_lt_dn (dnOfNat n) N).mpr (Eq.subst (motive := (· < natOfDn N)) (nat_roundtrip n).symm hLt))⟩,
   fun ⟨hNot, hBefore⟩ =>
     DAnd.conj
       ((dnot_iff_not _).mpr fun hN =>
         hNot (Eq.subst (motive := Rec) (dnat_roundtrip N).symm hN))
       fun n hLt =>
         Eq.subst (motive := Rec) (dnat_roundtrip n)
           (hBefore (natOfDn n) ((dlt_iff_lt_dn n N).mp hLt))⟩

theorem cutAt_nat_iff (Rec : Nat → Prop) (N : Nat) :
    Becoming.Kernel.FiniteCounting.CutAt Rec N ↔ fc_CutAt (fun n => Rec (natOfDn n)) (dnOfNat N) :=
  ⟨fun ⟨hNot, hBefore⟩ =>
     DAnd.conj
       ((dnot_iff_not _).mpr fun hN =>
         hNot (Eq.subst (motive := Rec) (nat_roundtrip N) hN))
       fun n hLt =>
         hBefore (natOfDn n)
           (Eq.subst (motive := (natOfDn n < ·)) (nat_roundtrip N)
             ((dlt_iff_lt_dn n (dnOfNat N)).mp hLt)),
   fun h =>
     ⟨fun hN => (dnot_iff_not _).mp (fstP _ _ h)
        (Eq.subst (motive := Rec) (nat_roundtrip N).symm hN),
      fun n hLt =>
        Eq.subst (motive := Rec) (nat_roundtrip n)
          (sndP _ _ h (dnOfNat n) ((dlt_iff_lt n N).mpr hLt))⟩⟩

def lNat {C : Type u} (l : DNat → C → DNat) : Nat → C → Nat :=
  fun s c => natOfDn (l (dnOfNat s) c)

def lDn {C : Type u} (l : Nat → C → Nat) : DNat → C → DNat :=
  fun s c => dnOfNat (l (natOfDn s) c)

theorem lNat_lDn_pt {C : Type u} (l : Nat → C → Nat) (s : Nat) (c : C) :
    lNat (lDn l) s c = l s c :=
  (congrArg (fun k => natOfDn (dnOfNat (l k c))) (nat_roundtrip s)).trans
    (nat_roundtrip (l s c))

theorem lDn_lNat_pt {C : Type u} (l : DNat → C → DNat) (s : DNat) (c : C) :
    lDn (lNat l) s c = l s c :=
  (dnat_roundtrip (l (dnOfNat (natOfDn s)) c)).trans
    (congrArg (fun k => l k c) (dnat_roundtrip s))

theorem agreeUpTo_lDn_iff {C : Type u} (l' l : Nat → C → Nat) (t : Nat) :
    fc_AgreeUpTo.{u} C (lDn l') (lDn l) (dnOfNat t) ↔
      Becoming.Kernel.FiniteCounting.AgreeUpTo l' l t :=
  ⟨fun h s hLe c =>
     have hEq := (deq_iff_eq _ _).mp (h (dnOfNat s) ((dle_iff_le s t).mpr hLe) c)
     (lNat_lDn_pt l' s c).symm.trans ((congrArg natOfDn hEq).trans (lNat_lDn_pt l s c)),
   fun h s hLe c =>
     (deq_iff_eq _ _).mpr (congrArg dnOfNat (h (natOfDn s)
       (Eq.subst (motive := (natOfDn s ≤ ·)) (nat_roundtrip t)
         ((dle_iff_le_dn s (dnOfNat t)).mp hLe)) c))⟩

theorem agreeUpTo_lNat_iff {C : Type u} (l' l : DNat → C → DNat) (t : DNat) :
    Becoming.Kernel.FiniteCounting.AgreeUpTo (lNat l') (lNat l) (natOfDn t) ↔
      fc_AgreeUpTo.{u} C l' l t :=
  ⟨fun h s hLe c =>
     (deq_iff_eq _ _).mpr
       ((lDn_lNat_pt l' s c).symm.trans
         ((congrArg dnOfNat (h (natOfDn s) ((dle_iff_le_dn s t).mp hLe) c)).trans
           (lDn_lNat_pt l s c))),
   fun h s hLe c =>
     have hEq := (deq_iff_eq _ _).mp (h (dnOfNat s)
       ((dle_iff_le_dn (dnOfNat s) t).mpr
         (Eq.subst (motive := (· ≤ natOfDn t)) (nat_roundtrip s).symm hLe)) c)
     congrArg natOfDn hEq⟩

def feasibleOfNat {C : Type u} (feasible keeps : (Nat → C → Nat) → Prop)
    (m : DNat → C → DNat) : Prop :=
  ∃ m0 : Nat → C → Nat,
    feasible m0 ∧ keeps m0 ∧ ∀ s c, m (dnOfNat s) c = dnOfNat (m0 s c)

def feasibleOfDn {C : Type u} (feasible keeps : (DNat → C → DNat) → Prop)
    (m : Nat → C → Nat) : Prop :=
  ∃ md : DNat → C → DNat,
    feasible md ∧ keeps md ∧ ∀ s c, md s c = dnOfNat (m (natOfDn s) c)

theorem recoverable_nat_iff {C : Type u}
    (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (t : Nat) :
    Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l t ↔
      fc_Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => DTrue)
        (lDn l) (dnOfNat t) := by
  constructor
  · intro ⟨l', hFe, hAg, hKp⟩
    refine DaoliKernelExport.Exists.mk (lDn l') ?_
    refine DAnd.conj
      ⟨l', hFe, hKp, fun s c => congrArg dnOfNat (congrArg (fun k => l' k c) (nat_roundtrip s))⟩ ?_
    exact DAnd.conj ((agreeUpTo_lDn_iff l' l t).mpr hAg) DTrue.intro
  · intro h
    have ⟨m, hRest⟩ := (dexists_iff_exists _).mp h
    have ⟨⟨m0, hFe, hKp, hEq⟩, hRest2⟩ := (dand_iff_and _ _).mp hRest
    have ⟨hAg, _⟩ := (dand_iff_and _ _).mp hRest2
    refine ⟨m0, hFe, ?_, hKp⟩
    intro s hLe c
    have hEq1 := (deq_iff_eq _ _).mp (hAg (dnOfNat s) ((dle_iff_le s t).mpr hLe) c)
    have hEq2 := (hEq s c).symm.trans hEq1
    exact (nat_roundtrip (m0 s c)).symm.trans ((congrArg natOfDn hEq2).trans (lNat_lDn_pt l s c))

theorem recoverable_dn_iff {C : Type u}
    (feasible keeps : (DNat → C → DNat) → Prop) (l : DNat → C → DNat) (t : DNat) :
    fc_Recoverable.{u} C feasible keeps l t ↔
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
    refine DAnd.conj hFe (DAnd.conj ?_ hKp)
    intro s hLe c
    have hEq1 := hAg (natOfDn s) ((dle_iff_le_dn s t).mp hLe) c
    have hEq2 := (hEq s c).trans (congrArg dnOfNat hEq1)
    exact (deq_iff_eq _ _).mpr (hEq2.trans (lDn_lNat_pt l s c))

theorem noReturnAt_nat_iff {C : Type u}
    (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (N : Nat) :
    Becoming.Kernel.FiniteCounting.NoReturnAt feasible keeps l N ↔
      fc_NoReturnAt.{u} C (feasibleOfNat feasible keeps) (fun _ => DTrue)
        (lDn l) (dnOfNat N) :=
  ⟨fun ⟨hNot, hBefore⟩ =>
     DAnd.conj
       ((dnot_iff_not _).mpr fun h => hNot ((recoverable_nat_iff feasible keeps l N).mpr h))
       fun n hLt =>
         Eq.subst (motive := fc_Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => DTrue) (lDn l))
           (dnat_roundtrip n)
           ((recoverable_nat_iff feasible keeps l (natOfDn n)).mp
             (hBefore (natOfDn n)
               (Eq.subst (motive := (natOfDn n < ·)) (nat_roundtrip N)
                 ((dlt_iff_lt_dn n (dnOfNat N)).mp hLt)))),
   fun h =>
     ⟨fun hRec => (dnot_iff_not _).mp (fstP _ _ h)
        ((recoverable_nat_iff feasible keeps l N).mp hRec),
      fun n hLt => (recoverable_nat_iff feasible keeps l n).mpr
        (sndP _ _ h (dnOfNat n) ((dlt_iff_lt n N).mpr hLt))⟩⟩

theorem noReturnAt_dn_iff {C : Type u}
    (feasible keeps : (DNat → C → DNat) → Prop) (l : DNat → C → DNat) (N : DNat) :
    fc_NoReturnAt.{u} C feasible keeps l N ↔
      Becoming.Kernel.FiniteCounting.NoReturnAt (feasibleOfDn feasible keeps) (fun _ => True)
        (lNat l) (natOfDn N) :=
  ⟨fun h =>
     ⟨fun hRec => (dnot_iff_not _).mp (fstP _ _ h)
        ((recoverable_dn_iff feasible keeps l N).mpr hRec),
      fun n hLt =>
        Eq.subst (motive := Becoming.Kernel.FiniteCounting.Recoverable (feasibleOfDn feasible keeps) (fun _ => True) (lNat l))
          (nat_roundtrip n)
          ((recoverable_dn_iff feasible keeps l (dnOfNat n)).mp
            (sndP _ _ h (dnOfNat n)
              ((dlt_iff_lt_dn (dnOfNat n) N).mpr
                (Eq.subst (motive := (· < natOfDn N)) (nat_roundtrip n).symm hLt))))⟩,
   fun ⟨hNot, hBefore⟩ =>
     DAnd.conj
       ((dnot_iff_not _).mpr fun hRec => hNot ((recoverable_dn_iff feasible keeps l N).mp hRec))
       fun n hLt => (recoverable_dn_iff feasible keeps l n).mpr
         (hBefore (natOfDn n) ((dlt_iff_lt_dn n N).mp hLt))⟩

theorem reach_iff_dreach {A : Type u} (R : A → A → Prop) (a b : A) :
    Reach.{u} A R a b ↔ Becoming.Kernel.FiniteCounting.Reach R a b :=
  ⟨fun h => by
    induction h with
    | one _ _ hr => exact Becoming.Kernel.FiniteCounting.Reach.one hr
    | more _ _ _ hr _ ih => exact Becoming.Kernel.FiniteCounting.Reach.more hr ih,
   fun h => by
    induction h with
    | one hr => exact Reach.one _ _ hr
    | more hr _ ih => exact Reach.more _ _ _ hr ih⟩

theorem dreach_mono {A : Type u} {R₁ R₂ : A → A → Prop}
    (h : ∀ x y, R₁ x y → R₂ x y) {a b : A} :
    Reach.{u} A R₁ a b → Reach.{u} A R₂ a b := by
  intro r
  induction r with
  | one x y hxy => exact Reach.one x y (h x y hxy)
  | more x y z hxy _ ih => exact Reach.more x y z (h x y hxy) ih

theorem reach_mono {A : Type u} {R₁ R₂ : A → A → Prop}
    (h : ∀ x y, R₁ x y → R₂ x y) {a b : A} :
    Becoming.Kernel.FiniteCounting.Reach R₁ a b → Becoming.Kernel.FiniteCounting.Reach R₂ a b := by
  intro r
  induction r with
  | one hxy => exact Becoming.Kernel.FiniteCounting.Reach.one (h _ _ hxy)
  | more hxy _ ih => exact Becoming.Kernel.FiniteCounting.Reach.more (h _ _ hxy) ih

theorem pathIn_leanToList_iff {A : Type u} (xs : _root_.List A) (R : A → A → Prop) (a b : A) :
    PathIn.{u} A (leanToList xs) R a b ↔ Becoming.Kernel.FiniteCounting.PathIn xs R a b :=
  ⟨fun h => reach_mono (fun x y hxy =>
      let ⟨ha, hbc⟩ := (dand_iff_and _ _).mp hxy
      let ⟨hb, hR⟩ := (dand_iff_and _ _).mp hbc
      ⟨(mem_leanToList_iff x xs).mp ha, (mem_leanToList_iff y xs).mp hb, hR⟩) ((reach_iff_dreach _ a b).mp h),
   fun h => dreach_mono (fun x y ⟨ha, hb, hR⟩ =>
      (dand_iff_and _ _).mpr ⟨(mem_leanToList_iff x xs).mpr ha,
        (dand_iff_and _ _).mpr ⟨(mem_leanToList_iff y xs).mpr hb, hR⟩⟩) ((reach_iff_dreach _ a b).mpr h)⟩

theorem pathIn_listToLean_iff {A : Type u} (xs : DaoliKernelExport.List.{u} A) (R : A → A → Prop) (a b : A) :
    PathIn.{u} A xs R a b ↔ Becoming.Kernel.FiniteCounting.PathIn (listToLean xs) R a b :=
  ⟨fun h => reach_mono (fun x y hxy =>
      let ⟨ha, hbc⟩ := (dand_iff_and _ _).mp hxy
      let ⟨hb, hR⟩ := (dand_iff_and _ _).mp hbc
      ⟨(mem_listToLean_iff x xs).mp ha, (mem_listToLean_iff y xs).mp hb, hR⟩) ((reach_iff_dreach _ a b).mp h),
   fun h => dreach_mono (fun x y ⟨ha, hb, hR⟩ =>
      (dand_iff_and _ _).mpr ⟨(mem_listToLean_iff x xs).mpr ha,
        (dand_iff_and _ _).mpr ⟨(mem_listToLean_iff y xs).mpr hb, hR⟩⟩) ((reach_iff_dreach _ a b).mpr h)⟩

theorem hasPredecessors_leanToList_iff {A : Type u} (xs : _root_.List A) (R : A → A → Prop) :
    HasPredecessors.{u} A (leanToList xs) R ↔ Becoming.Kernel.FiniteCounting.HasPredecessors xs R :=
  ⟨fun h x hx =>
     let ⟨y, hy⟩ := (dexists_iff_exists _).mp (h x ((mem_leanToList_iff x xs).mpr hx))
     let ⟨hyMem, hyR⟩ := (dand_iff_and _ _).mp hy
     ⟨y, (mem_leanToList_iff y xs).mp hyMem, hyR⟩,
   fun h x hx =>
     let ⟨y, hyMem, hyR⟩ := h x ((mem_leanToList_iff x xs).mp hx)
     DaoliKernelExport.Exists.mk y ((dand_iff_and _ _).mpr ⟨(mem_leanToList_iff y xs).mpr hyMem, hyR⟩)⟩

theorem hasPredecessors_listToLean_iff {A : Type u} (xs : DaoliKernelExport.List.{u} A) (R : A → A → Prop) :
    HasPredecessors.{u} A xs R ↔ Becoming.Kernel.FiniteCounting.HasPredecessors (listToLean xs) R :=
  ⟨fun h x hx =>
     let ⟨y, hy⟩ := (dexists_iff_exists _).mp (h x ((mem_listToLean_iff x xs).mpr hx))
     let ⟨hyMem, hyR⟩ := (dand_iff_and _ _).mp hy
     ⟨y, (mem_listToLean_iff y xs).mp hyMem, hyR⟩,
   fun h x hx =>
     let ⟨y, hyMem, hyR⟩ := h x ((mem_listToLean_iff x xs).mp hx)
     DaoliKernelExport.Exists.mk y ((dand_iff_and _ _).mpr ⟨(mem_listToLean_iff y xs).mpr hyMem, hyR⟩)⟩

theorem natLe_dn_true {a b : Nat} (h : a ≤ b) : p3_natLe (dnOfNat a) (dnOfNat b) = DBool.btrue := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero a h)
    | succ b => exact ih (Nat.le_of_succ_le_succ h)

theorem natLe_dn_false {a b : Nat} (h : b < a) : p3_natLe (dnOfNat a) (dnOfNat b) = DBool.bfalse := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ a => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ a => exact ih (Nat.lt_of_succ_lt_succ h)

theorem natOfDn_euclidGcd : ∀ (fuel a b : Nat),
    natOfDn (euclidGcd (dnOfNat fuel) (dnOfNat a) (dnOfNat b)) =
      Becoming.Kernel.FiniteCounting.euclidGcd fuel a b
  | 0, a, _ => nat_roundtrip a
  | _ + 1, 0, b => nat_roundtrip b
  | _ + 1, a + 1, 0 => nat_roundtrip (a + 1)
  | fuel + 1, a + 1, b + 1 => by
    change natOfDn (p3_condA DNat (p3_natLe (dnOfNat (a + 1)) (dnOfNat (b + 1)))
        (euclidGcd (dnOfNat fuel) (dnOfNat (a + 1)) (p3_sub (dnOfNat (b + 1)) (dnOfNat (a + 1))))
        (euclidGcd (dnOfNat fuel) (p3_sub (dnOfNat (a + 1)) (dnOfNat (b + 1))) (dnOfNat (b + 1)))) =
      match Nat.decLe (a + 1) (b + 1) with
      | .isTrue _ => Becoming.Kernel.FiniteCounting.euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
      | .isFalse _ => Becoming.Kernel.FiniteCounting.euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)
    cases hdec : Nat.decLe (a + 1) (b + 1) with
    | isTrue hle =>
      rw [natLe_dn_true hle]
      change natOfDn (euclidGcd (dnOfNat fuel) (dnOfNat (a + 1))
          (p3_sub (dnOfNat (b + 1)) (dnOfNat (a + 1)))) =
        Becoming.Kernel.FiniteCounting.euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
      rw [← dn_sub_eq (b + 1) (a + 1)]
      exact natOfDn_euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
    | isFalse hgt =>
      rw [natLe_dn_false (Nat.lt_of_not_ge hgt)]
      change natOfDn (euclidGcd (dnOfNat fuel)
          (p3_sub (dnOfNat (a + 1)) (dnOfNat (b + 1))) (dnOfNat (b + 1))) =
        Becoming.Kernel.FiniteCounting.euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)
      rw [← dn_sub_eq (a + 1) (b + 1)]
      exact natOfDn_euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)

theorem bezoutCoprime_dn_iff (p q : Nat) :
    BezoutCoprime (dnOfNat p) (dnOfNat q) ↔ Becoming.Kernel.FiniteCounting.BezoutCoprime p q := by
  constructor
  · intro h
    have ⟨x, hx⟩ := (dexists_iff_exists _).mp h
    have ⟨y, hy⟩ := (dexists_iff_exists _).mp hx
    refine ⟨natOfDn x, natOfDn y, ?_⟩
    cases (dor_iff_or _ _).mp hy with
    | inl hEq =>
      left
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
      rw [mul_eq_mul, dadd_eq_add, mul_eq_mul, nat_roundtrip, nat_roundtrip] at h1
      exact h1
    | inr hEq =>
      right
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
      rw [mul_eq_mul, dadd_eq_add, mul_eq_mul, nat_roundtrip, nat_roundtrip] at h1
      exact h1
  · intro ⟨x, y, hOr⟩
    refine DaoliKernelExport.Exists.mk (dnOfNat x) (DaoliKernelExport.Exists.mk (dnOfNat y) ?_)
    apply (dor_iff_or _ _).mpr
    cases hOr with
    | inl hEq =>
      left
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      rw [mul_eq_mul, dadd_eq_add, mul_eq_mul, nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip]
      exact hEq
    | inr hEq =>
      right
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      rw [mul_eq_mul, dadd_eq_add, mul_eq_mul, nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip]
      exact hEq

-- ============================================================================
-- 3. 26 Domain Equivalence Bridges (`导/限计导.wen` ↔ `Becoming.Kernel.FiniteCounting`)
-- ============================================================================

-- (1) distinct_of_distinctUnder

def distinct_of_distinctUnder_wen_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop),
    (∀ x, R x x) → ∀ xs : DaoliKernelExport.List.{u} α,
      DistinctUnder.{u} α R xs → Distinct.{u} α xs

def distinct_of_distinctUnder_becoming_stmt : Prop :=
  ∀ {α : Type u} {R : α → α → Prop},
    (∀ x, R x x) → ∀ {xs : _root_.List α},
      Becoming.DistinctUnder R xs → Becoming.Distinct xs

theorem distinct_of_distinctUnder_wen_witness : distinct_of_distinctUnder_wen_stmt.{u} :=
  @DaoliKernelExport.distinct_of_distinctUnder.{u}

theorem distinct_of_distinctUnder_becoming_witness : distinct_of_distinctUnder_becoming_stmt.{u} :=
  fun {_ _} hRefl {_} hSep => Becoming.Kernel.FiniteCounting.distinct_of_distinctUnder hRefl hSep

theorem distinct_of_distinctUnder_equiv :
    distinct_of_distinctUnder_wen_stmt.{u} ↔ distinct_of_distinctUnder_becoming_stmt.{u} := by
  constructor
  · intro hWen α R hRefl xs hSep
    exact (distinct_leanToList_iff xs).mp
      (hWen α R hRefl (leanToList xs) ((distinctUnder_leanToList_iff R xs).mpr hSep))
  · intro hBec α R hRefl xs hSep
    exact (distinct_listToLean_iff xs).mpr
      (hBec hRefl ((distinctUnder_listToLean_iff R xs).mp hSep))

-- (2) eq_of_rel_of_distinctUnder

def eq_of_rel_of_distinctUnder_wen_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop),
    (∀ x y, R x y → R y x) → ∀ xs : DaoliKernelExport.List.{u} α,
      DistinctUnder.{u} α R xs → ∀ a b,
        Mem.{u} α a xs → Mem.{u} α b xs → R a b → DEq.{u + 1} α a b

def eq_of_rel_of_distinctUnder_becoming_stmt : Prop :=
  ∀ {α : Type u} {R : α → α → Prop},
    (∀ {x y}, R x y → R y x) → ∀ {xs : _root_.List α},
      Becoming.DistinctUnder R xs → ∀ a b,
        a ∈ xs → b ∈ xs → R a b → a = b

theorem eq_of_rel_of_distinctUnder_wen_witness : eq_of_rel_of_distinctUnder_wen_stmt.{u} :=
  @DaoliKernelExport.eq_of_rel_of_distinctUnder.{u}

theorem eq_of_rel_of_distinctUnder_becoming_witness : eq_of_rel_of_distinctUnder_becoming_stmt.{u} :=
  fun {_ _} hSymm {_} hSep a b ha hb hR =>
    Becoming.Kernel.FiniteCounting.eq_of_rel_of_distinctUnder hSymm hSep a b ha hb hR

theorem eq_of_rel_of_distinctUnder_equiv :
    eq_of_rel_of_distinctUnder_wen_stmt.{u} ↔ eq_of_rel_of_distinctUnder_becoming_stmt.{u} := by
  constructor
  · intro hWen α R hSymm xs hSep a b ha hb hR
    exact (deq_iff_eq a b).mp
      (hWen α R (fun _ _ h => hSymm h) (leanToList xs) ((distinctUnder_leanToList_iff R xs).mpr hSep)
        a b ((mem_leanToList_iff a xs).mpr ha) ((mem_leanToList_iff b xs).mpr hb) hR)
  · intro hBec α R hSymm xs hSep a b ha hb hR
    exact (deq_iff_eq a b).mpr
      (hBec (fun {_ _} h => hSymm _ _ h) ((distinctUnder_listToLean_iff R xs).mp hSep)
        a b ((mem_listToLean_iff a xs).mp ha) ((mem_listToLean_iff b xs).mp hb) hR)

-- (3) card_lower_bound_of_pairwise_sep

def card_lower_bound_of_pairwise_sep_wen_stmt : Prop :=
  ∀ (α : Type u) (β : Type v) (R : α → α → Prop),
    (∀ x, R x x) → (∀ x y, R x y → R y x) →
    ∀ (xs : DaoliKernelExport.List.{u} α) (ys : DaoliKernelExport.List.{v} β),
      DistinctUnder.{u} α R xs → ∀ (q : α → β),
        (∀ x, Mem.{u} α x xs → Mem.{v} β (q x) ys) →
        (∀ x y, Mem.{u} α x xs → Mem.{u} α y xs → DEq.{v + 1} β (q x) (q y) → R x y) →
        Le (p3_length.{u} α xs) (p3_length.{v} β ys)

def card_lower_bound_of_pairwise_sep_becoming_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} {R : α → α → Prop},
    (∀ x, R x x) → (∀ {x y}, R x y → R y x) →
    ∀ {xs : _root_.List α} {ys : _root_.List β},
      Becoming.DistinctUnder R xs → ∀ (q : α → β),
        (∀ x, x ∈ xs → q x ∈ ys) →
        (∀ x y, x ∈ xs → y ∈ xs → q x = q y → R x y) →
        xs.length ≤ ys.length

theorem card_lower_bound_of_pairwise_sep_wen_witness :
    card_lower_bound_of_pairwise_sep_wen_stmt.{u, v} :=
  @DaoliKernelExport.card_lower_bound_of_pairwise_sep.{u, v}

theorem card_lower_bound_of_pairwise_sep_becoming_witness :
    card_lower_bound_of_pairwise_sep_becoming_stmt.{u, v} :=
  fun {_ _ _} hRefl hSymm {_ _} hSep q hCov hSnd =>
    Becoming.Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep hRefl hSymm hSep q hCov hSnd

theorem card_lower_bound_of_pairwise_sep_equiv :
    card_lower_bound_of_pairwise_sep_wen_stmt.{u, v} ↔
      card_lower_bound_of_pairwise_sep_becoming_stmt.{u, v} := by
  constructor
  · intro hWen α β R hRefl hSymm xs ys hSep q hCov hSnd
    have hLe := hWen α β R hRefl (fun _ _ h => hSymm h) (leanToList xs) (leanToList ys)
      ((distinctUnder_leanToList_iff R xs).mpr hSep) q
      (fun x hx => (mem_leanToList_iff (q x) ys).mpr (hCov x ((mem_leanToList_iff x xs).mp hx)))
      (fun x y hx hy hEq => hSnd x y ((mem_leanToList_iff x xs).mp hx) ((mem_leanToList_iff y xs).mp hy)
        ((deq_iff_eq _ _).mp hEq))
    have h1 := natLe_of_dnatLe hLe
    rw [length_leanToList, length_leanToList] at h1
    exact h1
  · intro hBec α β R hRefl hSymm xs ys hSep q hCov hSnd
    have hLe := hBec hRefl (fun {_ _} h => hSymm _ _ h) ((distinctUnder_listToLean_iff R xs).mp hSep) q
      (fun x hx => (mem_listToLean_iff (q x) ys).mp (hCov x ((mem_listToLean_iff x xs).mpr hx)))
      (fun x y hx hy hEq => hSnd x y ((mem_listToLean_iff x xs).mpr hx) ((mem_listToLean_iff y xs).mpr hy)
        ((deq_iff_eq _ _).mpr hEq))
    rw [← length_listToLean xs, ← length_listToLean ys] at hLe
    exact (dle_iff_le_dn _ _).mpr hLe

-- (4) nat_pigeonhole_bounded

def nat_pigeonhole_bounded_wen_stmt : Prop :=
  ∀ (M : DNat) (J : DNat → DNat),
    (∀ i, Le i M → p3_Lt (J i) M) → RevisitsNat J M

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
  · intro hWen M J hBound
    have hB' : ∀ i, Le i (dnOfNat M) → p3_Lt (dnOfNat (J (natOfDn i))) (dnOfNat M) :=
      fun i hLe => (dlt_iff_lt _ _).mpr (hBound (natOfDn i) (by
        have h0 := natLe_of_dnatLe hLe
        rw [nat_roundtrip] at h0
        exact h0))
    have ⟨i, hi⟩ := (dexists_iff_exists _).mp (hWen (dnOfNat M) (fun i => dnOfNat (J (natOfDn i))) hB')
    have ⟨j, hj⟩ := (dexists_iff_exists _).mp hi
    have ⟨hLt, hj'⟩ := (dand_iff_and _ _).mp hj
    have ⟨hLe, hEq⟩ := (dand_iff_and _ _).mp hj'
    refine ⟨natOfDn i, natOfDn j, (dlt_iff_lt_dn i j).mp hLt, ?_, ?_⟩
    · have h0 := natLe_of_dnatLe hLe
      rw [nat_roundtrip] at h0
      exact h0
    · have h0 := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
      rw [nat_roundtrip, nat_roundtrip] at h0
      exact h0
  · intro hBec M J hBound
    have hB' : ∀ i, i ≤ natOfDn M → natOfDn (J (dnOfNat i)) < natOfDn M :=
      fun i hLe => (dlt_iff_lt_dn _ _).mp (hBound (dnOfNat i) (by
        have h0 := dnatLe_of_natLe hLe
        rw [dnat_roundtrip] at h0
        exact h0))
    have ⟨i, j, hLt, hLe, hEq⟩ := hBec (natOfDn M) (fun i => natOfDn (J (dnOfNat i))) hB'
    refine DaoliKernelExport.Exists.mk (dnOfNat i) (DaoliKernelExport.Exists.mk (dnOfNat j) ?_)
    refine (dand_iff_and _ _).mpr ⟨(dlt_iff_lt i j).mpr hLt, (dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩
    · have h0 := dnatLe_of_natLe hLe
      rw [dnat_roundtrip] at h0
      exact h0
    · exact (deq_iff_eq _ _).mpr (natOfDn_inj hEq)

-- (5) two_ne_odd

def two_ne_odd_wen_stmt : Prop :=
  ∀ a b : DNat, DEq.{1} DNat (dadd a a) (DNat.succ (dadd b b)) → DFalse

def two_ne_odd_becoming_stmt : Prop :=
  ∀ a b : Nat, a + a ≠ b + b + 1

theorem two_ne_odd_wen_witness : two_ne_odd_wen_stmt :=
  DaoliKernelExport.two_ne_odd

theorem two_ne_odd_becoming_witness : two_ne_odd_becoming_stmt :=
  Becoming.Kernel.FiniteCounting.two_ne_odd

theorem two_ne_odd_equiv : two_ne_odd_wen_stmt ↔ two_ne_odd_becoming_stmt := by
  constructor
  · intro hWen a b hEq
    exact (dfalse_iff_false).mp (hWen (dnOfNat a) (dnOfNat b) ((deq_iff_eq _ _).mpr (by
      apply natOfDn_inj
      change natOfDn (dadd (dnOfNat a) (dnOfNat a)) = natOfDn (dadd (dnOfNat b) (dnOfNat b)) + 1
      rw [dadd_eq_add, dadd_eq_add, nat_roundtrip, nat_roundtrip]
      exact hEq)))
  · intro hBec a b hEq
    exact (dfalse_iff_false).mpr (hBec (natOfDn a) (natOfDn b) (by
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
      rw [dadd_eq_add] at h1
      change natOfDn a + natOfDn a = natOfDn (dadd b b) + 1 at h1
      rw [dadd_eq_add] at h1
      exact h1))

-- (6) first_of_decided

def first_of_decided_wen_stmt : Prop :=
  ∀ (P Q : DNat → Prop), (∀ t, DOr (P t) (Q t)) → ∀ n,
    DOr (∀ t, Le t n → P t)
        (DaoliKernelExport.Exists.{1} DNat fun m =>
          DAnd (Le m n) (DAnd (Q m) (∀ t, p3_Lt t m → P t)))

def first_of_decided_becoming_stmt : Prop :=
  ∀ {P Q : Nat → Prop}, (∀ t, P t ∨ Q t) → ∀ n,
    (∀ t, t ≤ n → P t) ∨ ∃ m, m ≤ n ∧ Q m ∧ ∀ t, t < m → P t

theorem first_of_decided_wen_witness : first_of_decided_wen_stmt :=
  DaoliKernelExport.first_of_decided

theorem first_of_decided_becoming_witness : first_of_decided_becoming_stmt :=
  fun {_ _} hDec n => Becoming.Kernel.FiniteCounting.first_of_decided hDec n

theorem first_of_decided_equiv : first_of_decided_wen_stmt ↔ first_of_decided_becoming_stmt := by
  constructor
  · intro hWen P Q hDec n
    have hRes := (dor_iff_or _ _).mp
      (hWen (fun t => P (natOfDn t)) (fun t => Q (natOfDn t))
        (fun t => (dor_iff_or _ _).mpr (hDec (natOfDn t))) (dnOfNat n))
    cases hRes with
    | inl hAll =>
      left
      intro t hLe
      have h1 := hAll (dnOfNat t) ((dle_iff_le t n).mpr hLe)
      exact Eq.subst (motive := P) (nat_roundtrip t) h1
    | inr hEx =>
      right
      have ⟨m, hm⟩ := (dexists_iff_exists _).mp hEx
      have ⟨hLe, hm'⟩ := (dand_iff_and _ _).mp hm
      have ⟨hQ, hBef⟩ := (dand_iff_and _ _).mp hm'
      refine ⟨natOfDn m, ?_, hQ, ?_⟩
      · have h0 := natLe_of_dnatLe hLe
        rw [nat_roundtrip] at h0
        exact h0
      · intro t hLt
        have h1 := hBef (dnOfNat t) ((dlt_iff_lt_dn (dnOfNat t) m).mpr
          (Eq.subst (motive := (· < natOfDn m)) (nat_roundtrip t).symm hLt))
        exact Eq.subst (motive := P) (nat_roundtrip t) h1
  · intro hBec P Q hDec n
    have hRes := hBec (P := fun t => P (dnOfNat t)) (Q := fun t => Q (dnOfNat t))
      (fun t => (dor_iff_or _ _).mp (hDec (dnOfNat t))) (natOfDn n)
    apply (dor_iff_or _ _).mpr
    cases hRes with
    | inl hAll =>
      left
      intro t hLe
      exact Eq.subst (motive := P) (dnat_roundtrip t) (hAll (natOfDn t) ((dle_iff_le_dn t n).mp hLe))
    | inr hEx =>
      rcases hEx with ⟨m, hLe, hQ, hBef⟩
      right
      refine DaoliKernelExport.Exists.mk (dnOfNat m) ((dand_iff_and _ _).mpr ⟨?_, (dand_iff_and _ _).mpr ⟨hQ, ?_⟩⟩)
      · have h0 := dnatLe_of_natLe hLe
        rw [dnat_roundtrip] at h0
        exact h0
      · intro t hLt
        have h1 := hBef (natOfDn t) (by
          have h0 := (dlt_iff_lt_dn t (dnOfNat m)).mp hLt
          rw [nat_roundtrip] at h0
          exact h0)
        exact Eq.subst (motive := P) (dnat_roundtrip t) h1

-- (7) fc_CutAt_iff_lt

def fc_CutAt_iff_lt_wen_stmt : Prop :=
  ∀ (Rec : DNat → Prop), fc_AntitoneNat Rec → ∀ (N : DNat), fc_CutAt Rec N → ∀ n,
    DAnd (Rec n → p3_Lt n N) (p3_Lt n N → Rec n)

def fc_CutAt_iff_lt_becoming_stmt : Prop :=
  ∀ {Rec : Nat → Prop}, Becoming.Kernel.FiniteCounting.AntitoneNat Rec →
    ∀ {N : Nat}, Becoming.Kernel.FiniteCounting.CutAt Rec N → ∀ {n : Nat},
      Rec n ↔ n < N

theorem fc_CutAt_iff_lt_wen_witness : fc_CutAt_iff_lt_wen_stmt :=
  DaoliKernelExport.fc_CutAt_iff_lt

theorem fc_CutAt_iff_lt_becoming_witness : fc_CutAt_iff_lt_becoming_stmt :=
  fun {_} hAnti {_} hCut {_} => Becoming.Kernel.FiniteCounting.CutAt.iff_lt hAnti hCut

theorem fc_CutAt_iff_lt_equiv :
    fc_CutAt_iff_lt_wen_stmt ↔ fc_CutAt_iff_lt_becoming_stmt := by
  constructor
  · intro hWen Rec hAnti N hCut n
    have hRaw := (dand_iff_and _ _).mp
      (hWen (fun k => Rec (natOfDn k)) ((antitoneNat_nat_iff Rec).mp hAnti)
        (dnOfNat N) ((cutAt_nat_iff Rec N).mp hCut) (dnOfNat n))
    constructor
    · intro hn
      have h1 := (dlt_iff_lt n N).mp (hRaw.1 (Eq.subst (motive := Rec) (nat_roundtrip n).symm hn))
      exact h1
    · intro hLt
      exact Eq.subst (motive := Rec) (nat_roundtrip n) (hRaw.2 ((dlt_iff_lt n N).mpr hLt))
  · intro hBec Rec hAnti N hCut n
    have hRaw := hBec ((antitoneNat_dn_iff Rec).mp hAnti) ((cutAt_dn_iff Rec N).mp hCut) (n := natOfDn n)
    refine (dand_iff_and _ _).mpr ⟨fun hn => ?_, fun hLt => ?_⟩
    · exact (dlt_iff_lt_dn n N).mpr (hRaw.mp (Eq.subst (motive := Rec) (dnat_roundtrip n).symm hn))
    · exact Eq.subst (motive := Rec) (dnat_roundtrip n) (hRaw.mpr ((dlt_iff_lt_dn n N).mp hLt))

-- (8) fc_CutAt_unique

def fc_CutAt_unique_wen_stmt : Prop :=
  ∀ (Rec : DNat → Prop) (N N' : DNat),
    fc_CutAt Rec N → fc_CutAt Rec N' → DEq.{1} DNat N N'

def fc_CutAt_unique_becoming_stmt : Prop :=
  ∀ {Rec : Nat → Prop} {N N' : Nat},
    Becoming.Kernel.FiniteCounting.CutAt Rec N → Becoming.Kernel.FiniteCounting.CutAt Rec N' → N = N'

theorem fc_CutAt_unique_wen_witness : fc_CutAt_unique_wen_stmt :=
  DaoliKernelExport.fc_CutAt_unique

theorem fc_CutAt_unique_becoming_witness : fc_CutAt_unique_becoming_stmt :=
  fun {_ _ _} h1 h2 => Becoming.Kernel.FiniteCounting.CutAt.unique h1 h2

theorem fc_CutAt_unique_equiv :
    fc_CutAt_unique_wen_stmt ↔ fc_CutAt_unique_becoming_stmt := by
  constructor
  · intro hWen Rec N N' h1 h2
    have hEq := congrArg natOfDn ((deq_iff_eq _ _).mp
      (hWen (fun k => Rec (natOfDn k)) (dnOfNat N) (dnOfNat N')
        ((cutAt_nat_iff Rec N).mp h1) ((cutAt_nat_iff Rec N').mp h2)))
    rw [nat_roundtrip, nat_roundtrip] at hEq
    exact hEq
  · intro hBec Rec N N' h1 h2
    exact (deq_iff_eq N N').mpr (natOfDn_inj
      (hBec ((cutAt_dn_iff Rec N).mp h1) ((cutAt_dn_iff Rec N').mp h2)))

-- (9) fc_cutAt_of_past

def fc_cutAt_of_past_wen_stmt : Prop :=
  ∀ (Rec : DNat → Prop), (∀ n, DOr (Rec n) (Rec n → DFalse)) →
    ∀ n, (Rec n → DFalse) →
      DaoliKernelExport.Exists.{1} DNat fun N => DAnd (Le N n) (fc_CutAt Rec N)

def fc_cutAt_of_past_becoming_stmt : Prop :=
  ∀ {Rec : Nat → Prop}, (∀ n, Rec n ∨ ¬ Rec n) →
    ∀ {n : Nat}, ¬ Rec n → ∃ N, N ≤ n ∧ Becoming.Kernel.FiniteCounting.CutAt Rec N

theorem fc_cutAt_of_past_wen_witness : fc_cutAt_of_past_wen_stmt :=
  DaoliKernelExport.fc_cutAt_of_past

theorem fc_cutAt_of_past_becoming_witness : fc_cutAt_of_past_becoming_stmt :=
  fun {_} hDec {_} hPast => Becoming.Kernel.FiniteCounting.cutAt_of_past hDec hPast

theorem fc_cutAt_of_past_equiv :
    fc_cutAt_of_past_wen_stmt ↔ fc_cutAt_of_past_becoming_stmt := by
  constructor
  · intro hWen Rec hDec n hPast
    have hEx := (dexists_iff_exists _).mp
      (hWen (fun k => Rec (natOfDn k))
        (fun k => (dor_iff_or _ _).mpr (match hDec (natOfDn k) with
          | .inl h => .inl h
          | .inr h => .inr ((dnot_iff_not _).mpr h)))
        (dnOfNat n) ((dnot_iff_not _).mpr (fun h => hPast (Eq.subst (motive := Rec) (nat_roundtrip n) h))))
    have ⟨N, hN⟩ := hEx
    have ⟨hLe, hCut⟩ := (dand_iff_and _ _).mp hN
    have hLe' := natLe_of_dnatLe hLe
    rw [nat_roundtrip] at hLe'
    exact ⟨natOfDn N, hLe', (cutAt_nat_iff Rec (natOfDn N)).mpr (Eq.subst (motive := fc_CutAt (fun k => Rec (natOfDn k))) (dnat_roundtrip N).symm hCut)⟩
  · intro hBec Rec hDec n hPast
    have ⟨N, hLe, hCut⟩ := hBec (Rec := fun k => Rec (dnOfNat k))
      (fun k => match (dor_iff_or _ _).mp (hDec (dnOfNat k)) with
        | .inl h => .inl h
        | .inr h => .inr ((dnot_iff_not _).mp h))
      (fun h => (dnot_iff_not _).mp hPast (Eq.subst (motive := Rec) (dnat_roundtrip n) h))
    refine DaoliKernelExport.Exists.mk (dnOfNat N) ((dand_iff_and _ _).mpr ⟨?_, ?_⟩)
    · have h0 := dnatLe_of_natLe hLe
      rw [dnat_roundtrip] at h0
      exact h0
    · exact (cutAt_dn_iff Rec (dnOfNat N)).mpr (Eq.subst (motive := fun z => Becoming.Kernel.FiniteCounting.CutAt (fun k => Rec (dnOfNat k)) z) (nat_roundtrip N).symm hCut)

-- (10) fc_CutAt_turn_in_time_iff

def fc_CutAt_turn_in_time_iff_wen_stmt : Prop :=
  ∀ (Rec : DNat → Prop), fc_AntitoneNat Rec → ∀ (N : DNat), fc_CutAt Rec N →
    ∀ t δ : DNat, DAnd (Rec (dadd t δ) → p3_Lt (dadd t δ) N) (p3_Lt (dadd t δ) N → Rec (dadd t δ))

def fc_CutAt_turn_in_time_iff_becoming_stmt : Prop :=
  ∀ {Rec : Nat → Prop}, Becoming.Kernel.FiniteCounting.AntitoneNat Rec →
    ∀ {N : Nat}, Becoming.Kernel.FiniteCounting.CutAt Rec N → ∀ t δ : Nat,
      Rec (t + δ) ↔ t + δ < N

theorem fc_CutAt_turn_in_time_iff_wen_witness : fc_CutAt_turn_in_time_iff_wen_stmt :=
  DaoliKernelExport.fc_CutAt_turn_in_time_iff

theorem fc_CutAt_turn_in_time_iff_becoming_witness : fc_CutAt_turn_in_time_iff_becoming_stmt :=
  fun {_} hAnti {_} hCut t δ => Becoming.Kernel.FiniteCounting.CutAt.turn_in_time_iff hAnti hCut t δ

theorem fc_CutAt_turn_in_time_iff_equiv :
    fc_CutAt_turn_in_time_iff_wen_stmt ↔ fc_CutAt_turn_in_time_iff_becoming_stmt := by
  constructor
  · intro hWen Rec hAnti N hCut t δ
    have hRaw := (dand_iff_and _ _).mp
      (hWen (fun k => Rec (natOfDn k)) ((antitoneNat_nat_iff Rec).mp hAnti)
        (dnOfNat N) ((cutAt_nat_iff Rec N).mp hCut) (dnOfNat t) (dnOfNat δ))
    constructor
    · intro hr
      have h1 := hRaw.1 (by
        rw [dadd_eq_add, nat_roundtrip, nat_roundtrip]
        exact hr)
      have h2 := (dlt_iff_lt_dn _ _).mp h1
      rw [dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip] at h2
      exact h2
    · intro hLt
      have h1 := hRaw.2 ((dlt_iff_lt_dn _ _).mpr (by
        rw [dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip]
        exact hLt))
      rw [dadd_eq_add, nat_roundtrip, nat_roundtrip] at h1
      exact h1
  · intro hBec Rec hAnti N hCut t δ
    have hRaw := hBec ((antitoneNat_dn_iff Rec).mp hAnti) ((cutAt_dn_iff Rec N).mp hCut)
      (natOfDn t) (natOfDn δ)
    refine (dand_iff_and _ _).mpr ⟨fun hr => ?_, fun hLt => ?_⟩
    · apply (dlt_iff_lt_dn _ _).mpr
      rw [dadd_eq_add]
      apply hRaw.mp
      rw [← dadd_eq_add]
      exact Eq.subst (motive := Rec) (dnat_roundtrip (dadd t δ)).symm hr
    · apply Eq.subst (motive := Rec) (dnat_roundtrip (dadd t δ))
      rw [dadd_eq_add]
      apply hRaw.mpr
      rw [← dadd_eq_add]
      exact (dlt_iff_lt_dn _ _).mp hLt

-- (11) fc_CutAt_late_turn_fails

def fc_CutAt_late_turn_fails_wen_stmt : Prop :=
  ∀ (Rec : DNat → Prop), fc_AntitoneNat Rec → ∀ (N : DNat), fc_CutAt Rec N →
    ∀ t δ : DNat, Le N (dadd t δ) → Rec (dadd t δ) → DFalse

def fc_CutAt_late_turn_fails_becoming_stmt : Prop :=
  ∀ {Rec : Nat → Prop}, Becoming.Kernel.FiniteCounting.AntitoneNat Rec →
    ∀ {N : Nat}, Becoming.Kernel.FiniteCounting.CutAt Rec N →
      ∀ {t δ : Nat}, N ≤ t + δ → ¬ Rec (t + δ)

theorem fc_CutAt_late_turn_fails_wen_witness : fc_CutAt_late_turn_fails_wen_stmt :=
  DaoliKernelExport.fc_CutAt_late_turn_fails

theorem fc_CutAt_late_turn_fails_becoming_witness : fc_CutAt_late_turn_fails_becoming_stmt :=
  fun {_} hAnti {_} hCut {_ _} hLate => Becoming.Kernel.FiniteCounting.CutAt.late_turn_fails hAnti hCut hLate

theorem fc_CutAt_late_turn_fails_equiv :
    fc_CutAt_late_turn_fails_wen_stmt ↔ fc_CutAt_late_turn_fails_becoming_stmt := by
  constructor
  · intro hWen Rec hAnti N hCut t δ hLate hr
    have hLe : Le (dnOfNat N) (dadd (dnOfNat t) (dnOfNat δ)) := by
      apply (dle_iff_le_dn _ _).mpr
      rw [dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip]
      exact hLate
    have hr' : Rec (natOfDn (dadd (dnOfNat t) (dnOfNat δ))) := by
      rw [dadd_eq_add, nat_roundtrip, nat_roundtrip]
      exact hr
    exact (dfalse_iff_false).mp
      (hWen (fun k => Rec (natOfDn k)) ((antitoneNat_nat_iff Rec).mp hAnti)
        (dnOfNat N) ((cutAt_nat_iff Rec N).mp hCut) (dnOfNat t) (dnOfNat δ) hLe hr')
  · intro hBec Rec hAnti N hCut t δ hLate hr
    have hLe : natOfDn N ≤ natOfDn t + natOfDn δ := by
      rw [← dadd_eq_add]
      exact natLe_of_dnatLe hLate
    have hr' : Rec (dnOfNat (natOfDn t + natOfDn δ)) := by
      rw [← dadd_eq_add, dnat_roundtrip]
      exact hr
    exact (dfalse_iff_false).mpr
      (hBec ((antitoneNat_dn_iff Rec).mp hAnti) ((cutAt_dn_iff Rec N).mp hCut) hLe hr')

-- (12) fc_reserve_margin_viable_iff

def fc_reserve_margin_viable_iff_wen_stmt : Prop :=
  ∀ floor reserve d : DNat, p3_Lt DNat.zero floor → Le floor reserve →
    DAnd (Le floor (p3_sub reserve d) → Le d (p3_sub reserve floor))
         (Le d (p3_sub reserve floor) → Le floor (p3_sub reserve d))

def fc_reserve_margin_viable_iff_becoming_stmt : Prop :=
  ∀ {floor reserve d : Nat}, 0 < floor → floor ≤ reserve →
    (floor ≤ reserve - d ↔ d ≤ reserve - floor)

theorem fc_reserve_margin_viable_iff_wen_witness : fc_reserve_margin_viable_iff_wen_stmt :=
  DaoliKernelExport.fc_reserve_margin_viable_iff

theorem fc_reserve_margin_viable_iff_becoming_witness : fc_reserve_margin_viable_iff_becoming_stmt :=
  fun {_ _ _} hPos hInit => Becoming.Kernel.FiniteCounting.reserve_margin_viable_iff hPos hInit

theorem fc_reserve_margin_viable_iff_equiv :
    fc_reserve_margin_viable_iff_wen_stmt ↔ fc_reserve_margin_viable_iff_becoming_stmt := by
  constructor
  · intro hWen floor reserve d hPos hInit
    have hRaw := (dand_iff_and _ _).mp
      (hWen (dnOfNat floor) (dnOfNat reserve) (dnOfNat d)
        ((dlt_iff_lt 0 floor).mpr hPos) ((dle_iff_le floor reserve).mpr hInit))
    constructor
    · intro h1
      have h2 := natLe_of_dnatLe (hRaw.1 (by
        apply (dle_iff_le_dn _ _).mpr
        rw [sub_eq_sub, nat_roundtrip, nat_roundtrip, nat_roundtrip]
        exact h1))
      rw [sub_eq_sub, nat_roundtrip, nat_roundtrip, nat_roundtrip] at h2
      exact h2
    · intro h1
      have h2 := natLe_of_dnatLe (hRaw.2 (by
        apply (dle_iff_le_dn _ _).mpr
        rw [sub_eq_sub, nat_roundtrip, nat_roundtrip, nat_roundtrip]
        exact h1))
      rw [sub_eq_sub, nat_roundtrip, nat_roundtrip, nat_roundtrip] at h2
      exact h2
  · intro hBec floor reserve d hPos hInit
    have hRaw := hBec ((dlt_iff_lt_dn DNat.zero floor).mp hPos) (natLe_of_dnatLe hInit) (d := natOfDn d)
    refine (dand_iff_and _ _).mpr ⟨fun h1 => ?_, fun h1 => ?_⟩
    · apply (dle_iff_le_dn _ _).mpr
      rw [sub_eq_sub]
      apply hRaw.mp
      rw [← sub_eq_sub]
      exact natLe_of_dnatLe h1
    · apply (dle_iff_le_dn _ _).mpr
      rw [sub_eq_sub]
      apply hRaw.mpr
      rw [← sub_eq_sub]
      exact natLe_of_dnatLe h1

-- (13) fc_late_margin_breach

def fc_late_margin_breach_wen_stmt : Prop :=
  ∀ floor reserve d : DNat, p3_Lt DNat.zero floor → Le floor reserve →
    p3_Lt (p3_sub reserve floor) d → p3_Lt (p3_sub reserve d) floor

def fc_late_margin_breach_becoming_stmt : Prop :=
  ∀ {floor reserve d : Nat}, 0 < floor → floor ≤ reserve →
    reserve - floor < d → reserve - d < floor

theorem fc_late_margin_breach_wen_witness : fc_late_margin_breach_wen_stmt :=
  DaoliKernelExport.fc_late_margin_breach

theorem fc_late_margin_breach_becoming_witness : fc_late_margin_breach_becoming_stmt :=
  fun {_ _ _} hPos hInit hLate => Becoming.Kernel.FiniteCounting.late_margin_breach hPos hInit hLate

theorem fc_late_margin_breach_equiv :
    fc_late_margin_breach_wen_stmt ↔ fc_late_margin_breach_becoming_stmt := by
  constructor
  · intro hWen floor reserve d hPos hInit hLate
    have h1 := (dlt_iff_lt_dn _ _).mp
      (hWen (dnOfNat floor) (dnOfNat reserve) (dnOfNat d)
        ((dlt_iff_lt 0 floor).mpr hPos) ((dle_iff_le floor reserve).mpr hInit)
        ((dlt_iff_lt_dn _ _).mpr (by
          rw [sub_eq_sub, nat_roundtrip, nat_roundtrip, nat_roundtrip]
          exact hLate)))
    rw [sub_eq_sub, nat_roundtrip, nat_roundtrip, nat_roundtrip] at h1
    exact h1
  · intro hBec floor reserve d hPos hInit hLate
    apply (dlt_iff_lt_dn _ _).mpr
    rw [sub_eq_sub]
    apply hBec ((dlt_iff_lt_dn DNat.zero floor).mp hPos) (natLe_of_dnatLe hInit)
    rw [← sub_eq_sub]
    exact (dlt_iff_lt_dn _ _).mp hLate

-- (14) fc_monotone_drain_antitone

def fc_monotone_drain_antitone_wen_stmt : Prop :=
  ∀ (drain : DNat → DNat), fc_MonotoneNat drain → ∀ headroom : DNat,
    fc_AntitoneNat fun t => Le (drain t) headroom

def fc_monotone_drain_antitone_becoming_stmt : Prop :=
  ∀ {drain : Nat → Nat}, Becoming.Kernel.FiniteCounting.MonotoneNat drain → ∀ headroom : Nat,
    Becoming.Kernel.FiniteCounting.AntitoneNat fun t => drain t ≤ headroom

theorem fc_monotone_drain_antitone_wen_witness : fc_monotone_drain_antitone_wen_stmt :=
  DaoliKernelExport.fc_monotone_drain_antitone

theorem fc_monotone_drain_antitone_becoming_witness : fc_monotone_drain_antitone_becoming_stmt :=
  fun {_} hMono headroom => Becoming.Kernel.FiniteCounting.monotone_drain_antitone hMono headroom

theorem fc_monotone_drain_antitone_equiv :
    fc_monotone_drain_antitone_wen_stmt ↔ fc_monotone_drain_antitone_becoming_stmt := by
  constructor
  · intro hWen drain hMono headroom m n hLe hn
    have hRaw := hWen (fun t => dnOfNat (drain (natOfDn t)))
      ((monotoneNat_nat_iff drain).mp hMono) (dnOfNat headroom) (dnOfNat m) (dnOfNat n)
      ((dle_iff_le m n).mpr hLe) ((dle_iff_le (drain (natOfDn (dnOfNat n))) headroom).mpr
        (by rw [nat_roundtrip]; exact hn))
    have h0 := (dle_iff_le (drain (natOfDn (dnOfNat m))) headroom).mp hRaw
    rw [nat_roundtrip] at h0
    exact h0
  · intro hBec drain hMono headroom m n hLe hn
    have hn' : natOfDn (drain (dnOfNat (natOfDn n))) ≤ natOfDn headroom := by
      rw [dnat_roundtrip]
      exact natLe_of_dnatLe hn
    have hRaw := hBec ((monotoneNat_dn_iff drain).mp hMono) (natOfDn headroom)
      ((dle_iff_le_dn m n).mp hLe) hn'
    dsimp at hRaw
    rw [dnat_roundtrip] at hRaw
    exact (dle_iff_le_dn _ _).mpr hRaw

-- (15) fc_monotone_reserve_antitone

def fc_monotone_reserve_antitone_wen_stmt : Prop :=
  ∀ (floor reserve : DNat) (drain : DNat → DNat),
    p3_Lt DNat.zero floor → Le floor reserve → fc_MonotoneNat drain →
    fc_AntitoneNat fun t => Le floor (p3_sub reserve (drain t))

def fc_monotone_reserve_antitone_becoming_stmt : Prop :=
  ∀ {floor reserve : Nat} {drain : Nat → Nat},
    0 < floor → floor ≤ reserve → Becoming.Kernel.FiniteCounting.MonotoneNat drain →
    Becoming.Kernel.FiniteCounting.AntitoneNat fun t => floor ≤ reserve - drain t

theorem fc_monotone_reserve_antitone_wen_witness : fc_monotone_reserve_antitone_wen_stmt :=
  DaoliKernelExport.fc_monotone_reserve_antitone

theorem fc_monotone_reserve_antitone_becoming_witness : fc_monotone_reserve_antitone_becoming_stmt :=
  fun {_ _ _} hPos hInit hMono => Becoming.Kernel.FiniteCounting.monotone_reserve_antitone hPos hInit hMono

theorem fc_monotone_reserve_antitone_equiv :
    fc_monotone_reserve_antitone_wen_stmt ↔ fc_monotone_reserve_antitone_becoming_stmt := by
  constructor
  · intro hWen floor reserve drain hPos hInit hMono m n hLe hn
    have hIn : Le (dnOfNat floor) (p3_sub (dnOfNat reserve) (dnOfNat (drain (natOfDn (dnOfNat n))))) := by
      apply (dle_iff_le_dn _ _).mpr
      rw [sub_eq_sub, nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip]
      exact hn
    have hOut := natLe_of_dnatLe (hWen (dnOfNat floor) (dnOfNat reserve)
      (fun t => dnOfNat (drain (natOfDn t))) ((dlt_iff_lt 0 floor).mpr hPos)
      ((dle_iff_le floor reserve).mpr hInit) ((monotoneNat_nat_iff drain).mp hMono)
      (dnOfNat m) (dnOfNat n) ((dle_iff_le m n).mpr hLe) hIn)
    rw [sub_eq_sub, nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip] at hOut
    exact hOut
  · intro hBec floor reserve drain hPos hInit hMono m n hLe hn
    have hIn : natOfDn floor ≤ natOfDn reserve - natOfDn (drain (dnOfNat (natOfDn n))) := by
      rw [dnat_roundtrip, ← sub_eq_sub]
      exact natLe_of_dnatLe hn
    have hOut := hBec ((dlt_iff_lt_dn DNat.zero floor).mp hPos) (natLe_of_dnatLe hInit)
      ((monotoneNat_dn_iff drain).mp hMono) ((dle_iff_le_dn m n).mp hLe) hIn
    dsimp at hOut
    rw [dnat_roundtrip] at hOut
    apply (dle_iff_le_dn _ _).mpr
    rw [sub_eq_sub]
    exact hOut

-- (16) fc_Recoverable_earlier

def fc_Recoverable_earlier_wen_stmt : Prop :=
  ∀ (C : Type u) (feasible keeps : (DNat → C → DNat) → Prop) (l : DNat → C → DNat) (N : DNat),
    fc_Recoverable.{u} C feasible keeps l N → ∀ n, Le n N → fc_Recoverable.{u} C feasible keeps l n

def fc_Recoverable_earlier_becoming_stmt : Prop :=
  ∀ {C : Type u} {feasible keeps : (Nat → C → Nat) → Prop} {l : Nat → C → Nat} {N : Nat},
    Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l N →
    ∀ {n : Nat}, n ≤ N → Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l n

theorem fc_Recoverable_earlier_wen_witness : fc_Recoverable_earlier_wen_stmt.{u} :=
  @DaoliKernelExport.fc_Recoverable_earlier.{u}

theorem fc_Recoverable_earlier_becoming_witness : fc_Recoverable_earlier_becoming_stmt.{u} :=
  fun {_ _ _ _ _} hRec {_} hLe => Becoming.Kernel.FiniteCounting.Recoverable.earlier hRec hLe

theorem fc_Recoverable_earlier_equiv :
    fc_Recoverable_earlier_wen_stmt.{u} ↔ fc_Recoverable_earlier_becoming_stmt.{u} := by
  constructor
  · intro hWen C feasible keeps l N hRec n hLe
    exact (recoverable_nat_iff feasible keeps l n).mpr
      (hWen C (feasibleOfNat feasible keeps) (fun _ => DTrue) (lDn l) (dnOfNat N)
        ((recoverable_nat_iff feasible keeps l N).mp hRec) (dnOfNat n) ((dle_iff_le n N).mpr hLe))
  · intro hBec C feasible keeps l N hRec n hLe
    exact (recoverable_dn_iff feasible keeps l n).mpr
      (hBec ((recoverable_dn_iff feasible keeps l N).mp hRec) ((dle_iff_le_dn n N).mp hLe))

-- (17) fc_NoReturnAt_recoverable_iff

def fc_NoReturnAt_recoverable_iff_wen_stmt : Prop :=
  ∀ (C : Type u) (feasible keeps : (DNat → C → DNat) → Prop) (l : DNat → C → DNat) (N : DNat),
    fc_NoReturnAt.{u} C feasible keeps l N → ∀ n,
      DAnd (fc_Recoverable.{u} C feasible keeps l n → p3_Lt n N)
           (p3_Lt n N → fc_Recoverable.{u} C feasible keeps l n)

def fc_NoReturnAt_recoverable_iff_becoming_stmt : Prop :=
  ∀ {C : Type u} {feasible keeps : (Nat → C → Nat) → Prop} {l : Nat → C → Nat} {N : Nat},
    Becoming.Kernel.FiniteCounting.NoReturnAt feasible keeps l N →
    ∀ {n : Nat}, Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l n ↔ n < N

theorem fc_NoReturnAt_recoverable_iff_wen_witness :
    fc_NoReturnAt_recoverable_iff_wen_stmt.{u} :=
  @DaoliKernelExport.fc_NoReturnAt_recoverable_iff.{u}

theorem fc_NoReturnAt_recoverable_iff_becoming_witness :
    fc_NoReturnAt_recoverable_iff_becoming_stmt.{u} :=
  fun {_ _ _ _ _} hPt {_} => Becoming.Kernel.FiniteCounting.NoReturnAt.recoverable_iff hPt

theorem fc_NoReturnAt_recoverable_iff_equiv :
    fc_NoReturnAt_recoverable_iff_wen_stmt.{u} ↔ fc_NoReturnAt_recoverable_iff_becoming_stmt.{u} := by
  constructor
  · intro hWen C feasible keeps l N hPt n
    have hRaw := (dand_iff_and _ _).mp
      (hWen C (feasibleOfNat feasible keeps) (fun _ => DTrue) (lDn l) (dnOfNat N)
        ((noReturnAt_nat_iff feasible keeps l N).mp hPt) (dnOfNat n))
    constructor
    · intro hRec
      exact (dlt_iff_lt n N).mp (hRaw.1 ((recoverable_nat_iff feasible keeps l n).mp hRec))
    · intro hLt
      exact (recoverable_nat_iff feasible keeps l n).mpr (hRaw.2 ((dlt_iff_lt n N).mpr hLt))
  · intro hBec C feasible keeps l N hPt n
    have hRaw := hBec ((noReturnAt_dn_iff feasible keeps l N).mp hPt) (n := natOfDn n)
    refine (dand_iff_and _ _).mpr ⟨fun hRec => ?_, fun hLt => ?_⟩
    · exact (dlt_iff_lt_dn n N).mpr (hRaw.mp ((recoverable_dn_iff feasible keeps l n).mp hRec))
    · exact (recoverable_dn_iff feasible keeps l n).mpr (hRaw.mpr ((dlt_iff_lt_dn n N).mp hLt))

-- (18) fc_NoReturnAt_unique

def fc_NoReturnAt_unique_wen_stmt : Prop :=
  ∀ (C : Type u) (feasible keeps : (DNat → C → DNat) → Prop) (l : DNat → C → DNat) (N N' : DNat),
    fc_NoReturnAt.{u} C feasible keeps l N → fc_NoReturnAt.{u} C feasible keeps l N' →
    DEq.{1} DNat N N'

def fc_NoReturnAt_unique_becoming_stmt : Prop :=
  ∀ {C : Type u} {feasible keeps : (Nat → C → Nat) → Prop} {l : Nat → C → Nat} {N N' : Nat},
    Becoming.Kernel.FiniteCounting.NoReturnAt feasible keeps l N →
    Becoming.Kernel.FiniteCounting.NoReturnAt feasible keeps l N' → N = N'

theorem fc_NoReturnAt_unique_wen_witness : fc_NoReturnAt_unique_wen_stmt.{u} :=
  @DaoliKernelExport.fc_NoReturnAt_unique.{u}

theorem fc_NoReturnAt_unique_becoming_witness : fc_NoReturnAt_unique_becoming_stmt.{u} :=
  fun {_ _ _ _ _ _} h1 h2 => Becoming.Kernel.FiniteCounting.NoReturnAt.unique h1 h2

theorem fc_NoReturnAt_unique_equiv :
    fc_NoReturnAt_unique_wen_stmt.{u} ↔ fc_NoReturnAt_unique_becoming_stmt.{u} := by
  constructor
  · intro hWen C feasible keeps l N N' h1 h2
    have hEq := congrArg natOfDn ((deq_iff_eq _ _).mp
      (hWen C (feasibleOfNat feasible keeps) (fun _ => DTrue) (lDn l) (dnOfNat N) (dnOfNat N')
        ((noReturnAt_nat_iff feasible keeps l N).mp h1)
        ((noReturnAt_nat_iff feasible keeps l N').mp h2)))
    rw [nat_roundtrip, nat_roundtrip] at hEq
    exact hEq
  · intro hBec C feasible keeps l N N' h1 h2
    exact (deq_iff_eq N N').mpr (natOfDn_inj
      (hBec ((noReturnAt_dn_iff feasible keeps l N).mp h1)
            ((noReturnAt_dn_iff feasible keeps l N').mp h2)))

-- (19) fc_NoReturnAt_parts

def fc_NoReturnAt_parts_wen_stmt : Prop :=
  ∀ (C : Type u) (feasible keeps : (DNat → C → DNat) → Prop) (l : DNat → C → DNat) (N : DNat),
    fc_NoReturnAt.{u} C feasible keeps l (DNat.succ N) →
    DAnd (DaoliKernelExport.Exists.{u + 1} (DNat → C → DNat) fun l' =>
            DAnd (feasible l') (DAnd (fc_AgreeUpTo.{u} C l' l N) (keeps l')))
         (∀ l' : DNat → C → DNat,
            feasible l' → fc_AgreeUpTo.{u} C l' l (DNat.succ N) → keeps l' → DFalse)

def fc_NoReturnAt_parts_becoming_stmt : Prop :=
  ∀ {C : Type u} {feasible keeps : (Nat → C → Nat) → Prop} {l : Nat → C → Nat} {N : Nat},
    Becoming.Kernel.FiniteCounting.NoReturnAt feasible keeps l (N + 1) →
    (∃ l', feasible l' ∧ Becoming.Kernel.FiniteCounting.AgreeUpTo l' l N ∧ keeps l') ∧
      ∀ l', feasible l' → Becoming.Kernel.FiniteCounting.AgreeUpTo l' l (N + 1) → ¬ keeps l'

theorem fc_NoReturnAt_parts_wen_witness : fc_NoReturnAt_parts_wen_stmt.{u} :=
  @DaoliKernelExport.fc_NoReturnAt_parts.{u}

theorem fc_NoReturnAt_parts_becoming_witness : fc_NoReturnAt_parts_becoming_stmt.{u} :=
  fun {_ _ _ _ _} hPt => Becoming.Kernel.FiniteCounting.NoReturnAt.parts hPt

theorem fc_NoReturnAt_parts_equiv :
    fc_NoReturnAt_parts_wen_stmt.{u} ↔ fc_NoReturnAt_parts_becoming_stmt.{u} := by
  constructor
  · intro hWen C feasible keeps l N hPt
    have hRaw := (dand_iff_and _ _).mp
      (hWen C (feasibleOfNat feasible keeps) (fun _ => DTrue) (lDn l) (dnOfNat N)
        ((noReturnAt_nat_iff feasible keeps l (N + 1)).mp hPt))
    constructor
    · have ⟨m, hm⟩ := (dexists_iff_exists _).mp hRaw.1
      have ⟨⟨m0, hFe, hKp, hEq⟩, hm2⟩ := (dand_iff_and _ _).mp hm
      have ⟨hAg, _⟩ := (dand_iff_and _ _).mp hm2
      refine ⟨m0, hFe, ?_, hKp⟩
      intro s hLe c
      have h1 := (deq_iff_eq _ _).mp (hAg (dnOfNat s) ((dle_iff_le s N).mpr hLe) c)
      have h2 := (hEq s c).symm.trans h1
      exact (nat_roundtrip (m0 s c)).symm.trans ((congrArg natOfDn h2).trans (lNat_lDn_pt l s c))
    · intro l' hFe hAg hKp
      exact (dfalse_iff_false).mp
        (hRaw.2 (lDn l')
          ⟨l', hFe, hKp, fun s c => congrArg dnOfNat (congrArg (fun k => l' k c) (nat_roundtrip s))⟩
          ((agreeUpTo_lDn_iff l' l (N + 1)).mpr hAg)
          DTrue.intro)
  · intro hBec C feasible keeps l N hPt
    have hRaw := hBec ((noReturnAt_dn_iff feasible keeps l (DNat.succ N)).mp hPt)
    refine (dand_iff_and _ _).mpr ⟨?_, fun l' hFe hAg hKp => ?_⟩
    · have ⟨_, ⟨md, hFe, hKp, hEq⟩, hAg, _⟩ := hRaw.1
      refine DaoliKernelExport.Exists.mk md (DAnd.conj hFe (DAnd.conj ?_ hKp))
      intro s hLe c
      have hEq1 := hAg (natOfDn s) ((dle_iff_le_dn s N).mp hLe) c
      have hEq2 := (hEq s c).trans (congrArg dnOfNat hEq1)
      exact (deq_iff_eq _ _).mpr (hEq2.trans (lDn_lNat_pt l s c))
    · exact (dfalse_iff_false).mpr
        (hRaw.2 (lNat l') ⟨l', hFe, hKp, fun s c => (lDn_lNat_pt l' s c).symm⟩
          ((agreeUpTo_lNat_iff l' l (DNat.succ N)).mpr hAg) trivial)

-- (20) fc_noReturnAt_of_past

def fc_noReturnAt_of_past_wen_stmt : Prop :=
  ∀ (C : Type u) (feasible keeps : (DNat → C → DNat) → Prop) (l : DNat → C → DNat),
    (∀ n, DOr (fc_Recoverable.{u} C feasible keeps l n)
              (fc_Recoverable.{u} C feasible keeps l n → DFalse)) →
    ∀ n, (fc_Recoverable.{u} C feasible keeps l n → DFalse) →
      DaoliKernelExport.Exists.{1} DNat fun N =>
        DAnd (Le N n) (fc_NoReturnAt.{u} C feasible keeps l N)

def fc_noReturnAt_of_past_becoming_stmt : Prop :=
  ∀ {C : Type u} {feasible keeps : (Nat → C → Nat) → Prop} {l : Nat → C → Nat},
    (∀ n, Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l n ∨
          ¬ Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l n) →
    ∀ {n : Nat}, ¬ Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l n →
      ∃ N, N ≤ n ∧ Becoming.Kernel.FiniteCounting.NoReturnAt feasible keeps l N

theorem fc_noReturnAt_of_past_wen_witness : fc_noReturnAt_of_past_wen_stmt.{u} :=
  @DaoliKernelExport.fc_noReturnAt_of_past.{u}

theorem fc_noReturnAt_of_past_becoming_witness : fc_noReturnAt_of_past_becoming_stmt.{u} :=
  fun {_ _ _ _} hDec {_} hPast => Becoming.Kernel.FiniteCounting.noReturnAt_of_past hDec hPast

theorem fc_noReturnAt_of_past_equiv :
    fc_noReturnAt_of_past_wen_stmt.{u} ↔ fc_noReturnAt_of_past_becoming_stmt.{u} := by
  constructor
  · intro hWen C feasible keeps l hDec n hPast
    have hDec' : ∀ k : DNat,
        DOr (fc_Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => DTrue) (lDn l) k)
            (fc_Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => DTrue) (lDn l) k → DFalse) := by
      intro k
      apply (dor_iff_or _ _).mpr
      cases hDec (natOfDn k) with
      | inl h =>
        left
        exact Eq.subst (motive := fc_Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => DTrue) (lDn l))
          (dnat_roundtrip k) ((recoverable_nat_iff feasible keeps l (natOfDn k)).mp h)
      | inr h =>
        right
        apply (dnot_iff_not _).mpr
        intro hk
        exact h ((recoverable_nat_iff feasible keeps l (natOfDn k)).mpr
          (Eq.subst (motive := fc_Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => DTrue) (lDn l))
            (dnat_roundtrip k).symm hk))
    have hPast' : fc_Recoverable.{u} C (feasibleOfNat feasible keeps) (fun _ => DTrue) (lDn l) (dnOfNat n) → DFalse :=
      (dnot_iff_not _).mpr fun hk => hPast ((recoverable_nat_iff feasible keeps l n).mpr hk)
    have ⟨N, hN⟩ := (dexists_iff_exists _).mp
      (hWen C (feasibleOfNat feasible keeps) (fun _ => DTrue) (lDn l) hDec' (dnOfNat n) hPast')
    have ⟨hLe, hNR⟩ := (dand_iff_and _ _).mp hN
    have hLe' := natLe_of_dnatLe hLe
    rw [nat_roundtrip] at hLe'
    exact ⟨natOfDn N, hLe', (noReturnAt_nat_iff feasible keeps l (natOfDn N)).mpr
      (Eq.subst (motive := fc_NoReturnAt.{u} C (feasibleOfNat feasible keeps) (fun _ => DTrue) (lDn l))
        (dnat_roundtrip N).symm hNR)⟩
  · intro hBec C feasible keeps l hDec n hPast
    have hDec' : ∀ k : Nat,
        Becoming.Kernel.FiniteCounting.Recoverable (feasibleOfDn feasible keeps) (fun _ => True) (lNat l) k ∨
        ¬ Becoming.Kernel.FiniteCounting.Recoverable (feasibleOfDn feasible keeps) (fun _ => True) (lNat l) k := by
      intro k
      cases (dor_iff_or _ _).mp (hDec (dnOfNat k)) with
      | inl h =>
        left
        exact Eq.subst (motive := Becoming.Kernel.FiniteCounting.Recoverable (feasibleOfDn feasible keeps) (fun _ => True) (lNat l))
          (nat_roundtrip k) ((recoverable_dn_iff feasible keeps l (dnOfNat k)).mp h)
      | inr h =>
        right
        intro hk
        exact (dnot_iff_not _).mp h ((recoverable_dn_iff feasible keeps l (dnOfNat k)).mpr
          (Eq.subst (motive := Becoming.Kernel.FiniteCounting.Recoverable (feasibleOfDn feasible keeps) (fun _ => True) (lNat l))
            (nat_roundtrip k).symm hk))
    have hPast' : ¬ Becoming.Kernel.FiniteCounting.Recoverable (feasibleOfDn feasible keeps) (fun _ => True) (lNat l) (natOfDn n) :=
      fun hk => (dnot_iff_not _).mp hPast ((recoverable_dn_iff feasible keeps l n).mpr hk)
    have ⟨N, hLe, hNR⟩ := hBec hDec' hPast'
    refine DaoliKernelExport.Exists.mk (dnOfNat N) ((dand_iff_and _ _).mpr ⟨?_, ?_⟩)
    · have h0 := dnatLe_of_natLe hLe
      rw [dnat_roundtrip] at h0
      exact h0
    · exact (noReturnAt_dn_iff feasible keeps l (dnOfNat N)).mpr
        (Eq.subst (motive := Becoming.Kernel.FiniteCounting.NoReturnAt (feasibleOfDn feasible keeps) (fun _ => True) (lNat l))
          (nat_roundtrip N).symm hNR)

-- (21) Reach_trans

def Reach_trans_wen_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop) (a b c : α),
    Reach.{u} α R a b → Reach.{u} α R b c → Reach.{u} α R a c

def Reach_trans_becoming_stmt : Prop :=
  ∀ {α : Type u} {R : α → α → Prop} {a b c : α},
    Becoming.Kernel.FiniteCounting.Reach R a b →
    Becoming.Kernel.FiniteCounting.Reach R b c →
    Becoming.Kernel.FiniteCounting.Reach R a c

theorem Reach_trans_wen_witness : Reach_trans_wen_stmt.{u} :=
  @DaoliKernelExport.Reach_trans.{u}

theorem Reach_trans_becoming_witness : Reach_trans_becoming_stmt.{u} :=
  fun {_ _ _ _ _} p q => Becoming.Kernel.FiniteCounting.Reach.trans p q

theorem Reach_trans_equiv : Reach_trans_wen_stmt.{u} ↔ Reach_trans_becoming_stmt.{u} := by
  constructor
  · intro hWen α R a b c p q
    exact (reach_iff_dreach R a c).mp
      (hWen α R a b c ((reach_iff_dreach R a b).mpr p) ((reach_iff_dreach R b c).mpr q))
  · intro hBec α R a b c p q
    exact (reach_iff_dreach R a c).mpr
      (hBec ((reach_iff_dreach R a b).mp p) ((reach_iff_dreach R b c).mp q))

-- (22) Reach_head_step

def Reach_head_step_wen_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop) (a b : α),
    Reach.{u} α R a b → DaoliKernelExport.Exists.{u + 1} α fun y => R a y

def Reach_head_step_becoming_stmt : Prop :=
  ∀ {α : Type u} {R : α → α → Prop} {a b : α},
    Becoming.Kernel.FiniteCounting.Reach R a b → ∃ y, R a y

theorem Reach_head_step_wen_witness : Reach_head_step_wen_stmt.{u} :=
  @DaoliKernelExport.Reach_head_step.{u}

theorem Reach_head_step_becoming_witness : Reach_head_step_becoming_stmt.{u} :=
  fun {_ _ _ _} p => Becoming.Kernel.FiniteCounting.Reach.head_step p

theorem Reach_head_step_equiv : Reach_head_step_wen_stmt.{u} ↔ Reach_head_step_becoming_stmt.{u} := by
  constructor
  · intro hWen α R a b p
    exact (dexists_iff_exists _).mp (hWen α R a b ((reach_iff_dreach R a b).mpr p))
  · intro hBec α R a b p
    exact (dexists_iff_exists _).mpr (hBec ((reach_iff_dreach R a b).mp p))

-- (23) exists_cycle_iff_nonempty

def exists_cycle_iff_nonempty_wen_stmt : Prop :=
  ∀ (α : Type u) (xs : DaoliKernelExport.List.{u} α) (R : α → α → Prop),
    HasPredecessors.{u} α xs R →
    DAnd ((DaoliKernelExport.Exists.{u + 1} α fun c => PathIn.{u} α xs R c c) →
            (DEq.{u + 1} (DaoliKernelExport.List.{u} α) xs (DaoliKernelExport.List.nil.{u}) → DFalse))
         ((DEq.{u + 1} (DaoliKernelExport.List.{u} α) xs (DaoliKernelExport.List.nil.{u}) → DFalse) →
            (DaoliKernelExport.Exists.{u + 1} α fun c => PathIn.{u} α xs R c c))

def exists_cycle_iff_nonempty_becoming_stmt : Prop :=
  ∀ {α : Type u} {xs : _root_.List α} {R : α → α → Prop},
    Becoming.Kernel.FiniteCounting.HasPredecessors xs R →
    ((∃ c, Becoming.Kernel.FiniteCounting.PathIn xs R c c) ↔ xs ≠ [])

theorem exists_cycle_iff_nonempty_wen_witness : exists_cycle_iff_nonempty_wen_stmt.{u} :=
  @DaoliKernelExport.exists_cycle_iff_nonempty.{u}

theorem exists_cycle_iff_nonempty_becoming_witness : exists_cycle_iff_nonempty_becoming_stmt.{u} :=
  fun {_ _ _} hP => Becoming.Kernel.FiniteCounting.exists_cycle_iff_nonempty hP

theorem exists_cycle_iff_nonempty_equiv :
    exists_cycle_iff_nonempty_wen_stmt.{u} ↔ exists_cycle_iff_nonempty_becoming_stmt.{u} := by
  constructor
  · intro hWen α xs R hP
    have hRaw := (dand_iff_and _ _).mp
      (hWen α (leanToList xs) R ((hasPredecessors_leanToList_iff xs R).mpr hP))
    constructor
    · intro ⟨c, hc⟩ hNil
      exact (dfalse_iff_false).mp
        (hRaw.1 (DaoliKernelExport.Exists.mk c ((pathIn_leanToList_iff xs R c c).mpr hc))
          ((deq_iff_eq _ _).mpr ((leanToList_eq_nil_iff xs).mpr hNil)))
    · intro hNon
      have ⟨c, hc⟩ := (dexists_iff_exists _).mp
        (hRaw.2 ((dnot_iff_not _).mpr fun hNil =>
          hNon ((leanToList_eq_nil_iff xs).mp ((deq_iff_eq _ _).mp hNil))))
      exact ⟨c, (pathIn_leanToList_iff xs R c c).mp hc⟩
  · intro hBec α xs R hP
    have hRaw := hBec ((hasPredecessors_listToLean_iff xs R).mp hP)
    refine (dand_iff_and _ _).mpr ⟨fun hEx hNil => ?_, fun hNon => ?_⟩
    · have ⟨c, hc⟩ := (dexists_iff_exists _).mp hEx
      exact (dfalse_iff_false).mpr
        (hRaw.mp ⟨c, (pathIn_listToLean_iff xs R c c).mp hc⟩
          ((listToLean_eq_nil_iff xs).mpr ((deq_iff_eq _ _).mp hNil)))
    · have ⟨c, hc⟩ := hRaw.mpr fun hNil =>
        (dnot_iff_not _).mp hNon ((deq_iff_eq _ _).mpr ((listToLean_eq_nil_iff xs).mp hNil))
      exact @DaoliKernelExport.Exists.mk.{u + 1} α _ c ((pathIn_listToLean_iff xs R c c).mpr hc)

-- (24) cycle_has_distinct_predecessor

def cycle_has_distinct_predecessor_wen_stmt : Prop :=
  ∀ (α : Type u) (xs : DaoliKernelExport.List.{u} α) (R : α → α → Prop) (x : α),
    (R x x → DFalse) → PathIn.{u} α xs R x x →
    DaoliKernelExport.Exists.{u + 1} α fun y =>
      DAnd (Mem.{u} α y xs)
           (DAnd (DEq.{u + 1} α y x → DFalse) (DAnd (R y x) (PathIn.{u} α xs R x y)))

def cycle_has_distinct_predecessor_becoming_stmt : Prop :=
  ∀ {α : Type u} {xs : _root_.List α} {R : α → α → Prop} {x : α},
    ¬ R x x → Becoming.Kernel.FiniteCounting.PathIn xs R x x →
    ∃ y, y ∈ xs ∧ y ≠ x ∧ R y x ∧ Becoming.Kernel.FiniteCounting.PathIn xs R x y

theorem cycle_has_distinct_predecessor_wen_witness : cycle_has_distinct_predecessor_wen_stmt.{u} :=
  @DaoliKernelExport.cycle_has_distinct_predecessor.{u}

theorem cycle_has_distinct_predecessor_becoming_witness :
    cycle_has_distinct_predecessor_becoming_stmt.{u} :=
  fun {_ _ _ _} hNo hLoop => Becoming.Kernel.FiniteCounting.cycle_has_distinct_predecessor hNo hLoop

theorem cycle_has_distinct_predecessor_equiv :
    cycle_has_distinct_predecessor_wen_stmt.{u} ↔ cycle_has_distinct_predecessor_becoming_stmt.{u} := by
  constructor
  · intro hWen α xs R x hNo hLoop
    have ⟨y, hy⟩ := (dexists_iff_exists _).mp
      (hWen α (leanToList xs) R x ((dnot_iff_not _).mpr hNo) ((pathIn_leanToList_iff xs R x x).mpr hLoop))
    have ⟨hMem, hy1⟩ := (dand_iff_and _ _).mp hy
    have ⟨hNe, hy2⟩ := (dand_iff_and _ _).mp hy1
    have ⟨hR, hPath⟩ := (dand_iff_and _ _).mp hy2
    exact ⟨y, (mem_leanToList_iff y xs).mp hMem,
      fun hEq => (dnot_iff_not _).mp hNe ((deq_iff_eq y x).mpr hEq),
      hR, (pathIn_leanToList_iff xs R x y).mp hPath⟩
  · intro hBec α xs R x hNo hLoop
    have ⟨y, hMem, hNe, hR, hPath⟩ := hBec ((dnot_iff_not _).mp hNo) ((pathIn_listToLean_iff xs R x x).mp hLoop)
    refine DaoliKernelExport.Exists.mk y ((dand_iff_and _ _).mpr ⟨(mem_listToLean_iff y xs).mpr hMem, ?_⟩)
    exact (dand_iff_and _ _).mpr
      ⟨(dnot_iff_not _).mpr (fun hEq => hNe ((deq_iff_eq y x).mp hEq)),
       (dand_iff_and _ _).mpr ⟨hR, (pathIn_listToLean_iff xs R x y).mpr hPath⟩⟩

-- (25) singleton_hasPredecessors_iff

def singleton_hasPredecessors_iff_wen_stmt : Prop :=
  ∀ (α : Type u) (R : α → α → Prop) (x : α),
    DAnd (HasPredecessors.{u} α (DaoliKernelExport.List.cons.{u} x (DaoliKernelExport.List.nil.{u})) R → R x x)
         (R x x → HasPredecessors.{u} α (DaoliKernelExport.List.cons.{u} x (DaoliKernelExport.List.nil.{u})) R)

def singleton_hasPredecessors_iff_becoming_stmt : Prop :=
  ∀ {α : Type u} {R : α → α → Prop} (x : α),
    Becoming.Kernel.FiniteCounting.HasPredecessors [x] R ↔ R x x

theorem singleton_hasPredecessors_iff_wen_witness : singleton_hasPredecessors_iff_wen_stmt.{u} :=
  @DaoliKernelExport.singleton_hasPredecessors_iff.{u}

theorem singleton_hasPredecessors_iff_becoming_witness :
    singleton_hasPredecessors_iff_becoming_stmt.{u} :=
  fun {_ _} x => Becoming.Kernel.FiniteCounting.singleton_hasPredecessors_iff x

theorem singleton_hasPredecessors_iff_equiv :
    singleton_hasPredecessors_iff_wen_stmt.{u} ↔ singleton_hasPredecessors_iff_becoming_stmt.{u} := by
  constructor
  · intro hWen α R x
    have hRaw := (dand_iff_and _ _).mp (hWen α R x)
    constructor
    · intro hP
      exact hRaw.1 ((hasPredecessors_leanToList_iff [x] R).mpr hP)
    · intro hR
      exact (hasPredecessors_leanToList_iff [x] R).mp (hRaw.2 hR)
  · intro hBec α R x
    have hRaw := @hBec α R x
    refine (dand_iff_and _ _).mpr ⟨fun hP => ?_, fun hR => ?_⟩
    · exact hRaw.mp ((hasPredecessors_listToLean_iff (DaoliKernelExport.List.cons x DaoliKernelExport.List.nil) R).mp hP)
    · exact (hasPredecessors_listToLean_iff (DaoliKernelExport.List.cons x DaoliKernelExport.List.nil) R).mpr (hRaw.mpr hR)

-- (26) bezoutCoprime_of_euclidGcd_one

def bezoutCoprime_of_euclidGcd_one_wen_stmt : Prop :=
  ∀ p q : DNat,
    DEq.{1} DNat (euclidGcd (dadd p q) p q) (DNat.succ DNat.zero) → BezoutCoprime p q

def bezoutCoprime_of_euclidGcd_one_becoming_stmt : Prop :=
  ∀ {p q : Nat},
    Becoming.Kernel.FiniteCounting.euclidGcd (p + q) p q = 1 →
    Becoming.Kernel.FiniteCounting.BezoutCoprime p q

theorem bezoutCoprime_of_euclidGcd_one_wen_witness : bezoutCoprime_of_euclidGcd_one_wen_stmt :=
  DaoliKernelExport.bezoutCoprime_of_euclidGcd_one

theorem bezoutCoprime_of_euclidGcd_one_becoming_witness : bezoutCoprime_of_euclidGcd_one_becoming_stmt :=
  fun {_ _} h => Becoming.Kernel.FiniteCounting.bezoutCoprime_of_euclidGcd_one h

theorem bezoutCoprime_of_euclidGcd_one_equiv :
    bezoutCoprime_of_euclidGcd_one_wen_stmt ↔ bezoutCoprime_of_euclidGcd_one_becoming_stmt := by
  constructor
  · intro hWen p q hGcd
    apply (bezoutCoprime_dn_iff p q).mp
    apply hWen (dnOfNat p) (dnOfNat q) ((deq_iff_eq _ _).mpr (natOfDn_inj ?_))
    rw [← dn_add_eq, natOfDn_euclidGcd]
    exact hGcd.trans (nat_roundtrip 1).symm
  · intro hBec p q hGcd
    have hCop := hBec (p := natOfDn p) (q := natOfDn q) (by
      have hg := (natOfDn_euclidGcd (natOfDn p + natOfDn q) (natOfDn p) (natOfDn q)).symm
      rw [dn_add_eq, dnat_roundtrip, dnat_roundtrip] at hg
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hGcd)
      exact hg.trans h1)
    have hCop' := (bezoutCoprime_dn_iff (natOfDn p) (natOfDn q)).mpr hCop
    rw [dnat_roundtrip, dnat_roundtrip] at hCop'
    exact hCop'

-- ============================================================================
-- 4. Zero-Axiom Verification Prints
-- ============================================================================

#print axioms distinct_of_distinctUnder_wen_witness
#print axioms distinct_of_distinctUnder_becoming_witness
#print axioms distinct_of_distinctUnder_equiv
#print axioms eq_of_rel_of_distinctUnder_wen_witness
#print axioms eq_of_rel_of_distinctUnder_becoming_witness
#print axioms eq_of_rel_of_distinctUnder_equiv
#print axioms card_lower_bound_of_pairwise_sep_wen_witness
#print axioms card_lower_bound_of_pairwise_sep_becoming_witness
#print axioms card_lower_bound_of_pairwise_sep_equiv
#print axioms nat_pigeonhole_bounded_wen_witness
#print axioms nat_pigeonhole_bounded_becoming_witness
#print axioms nat_pigeonhole_bounded_equiv
#print axioms two_ne_odd_wen_witness
#print axioms two_ne_odd_becoming_witness
#print axioms two_ne_odd_equiv
#print axioms first_of_decided_wen_witness
#print axioms first_of_decided_becoming_witness
#print axioms first_of_decided_equiv
#print axioms fc_CutAt_iff_lt_wen_witness
#print axioms fc_CutAt_iff_lt_becoming_witness
#print axioms fc_CutAt_iff_lt_equiv
#print axioms fc_CutAt_unique_wen_witness
#print axioms fc_CutAt_unique_becoming_witness
#print axioms fc_CutAt_unique_equiv
#print axioms fc_cutAt_of_past_wen_witness
#print axioms fc_cutAt_of_past_becoming_witness
#print axioms fc_cutAt_of_past_equiv
#print axioms fc_CutAt_turn_in_time_iff_wen_witness
#print axioms fc_CutAt_turn_in_time_iff_becoming_witness
#print axioms fc_CutAt_turn_in_time_iff_equiv
#print axioms fc_CutAt_late_turn_fails_wen_witness
#print axioms fc_CutAt_late_turn_fails_becoming_witness
#print axioms fc_CutAt_late_turn_fails_equiv
#print axioms fc_reserve_margin_viable_iff_wen_witness
#print axioms fc_reserve_margin_viable_iff_becoming_witness
#print axioms fc_reserve_margin_viable_iff_equiv
#print axioms fc_late_margin_breach_wen_witness
#print axioms fc_late_margin_breach_becoming_witness
#print axioms fc_late_margin_breach_equiv
#print axioms fc_monotone_drain_antitone_wen_witness
#print axioms fc_monotone_drain_antitone_becoming_witness
#print axioms fc_monotone_drain_antitone_equiv
#print axioms fc_monotone_reserve_antitone_wen_witness
#print axioms fc_monotone_reserve_antitone_becoming_witness
#print axioms fc_monotone_reserve_antitone_equiv
#print axioms fc_Recoverable_earlier_wen_witness
#print axioms fc_Recoverable_earlier_becoming_witness
#print axioms fc_Recoverable_earlier_equiv
#print axioms fc_NoReturnAt_recoverable_iff_wen_witness
#print axioms fc_NoReturnAt_recoverable_iff_becoming_witness
#print axioms fc_NoReturnAt_recoverable_iff_equiv
#print axioms fc_NoReturnAt_unique_wen_witness
#print axioms fc_NoReturnAt_unique_becoming_witness
#print axioms fc_NoReturnAt_unique_equiv
#print axioms fc_NoReturnAt_parts_wen_witness
#print axioms fc_NoReturnAt_parts_becoming_witness
#print axioms fc_NoReturnAt_parts_equiv
#print axioms fc_noReturnAt_of_past_wen_witness
#print axioms fc_noReturnAt_of_past_becoming_witness
#print axioms fc_noReturnAt_of_past_equiv
#print axioms Reach_trans_wen_witness
#print axioms Reach_trans_becoming_witness
#print axioms Reach_trans_equiv
#print axioms Reach_head_step_wen_witness
#print axioms Reach_head_step_becoming_witness
#print axioms Reach_head_step_equiv
#print axioms exists_cycle_iff_nonempty_wen_witness
#print axioms exists_cycle_iff_nonempty_becoming_witness
#print axioms exists_cycle_iff_nonempty_equiv
#print axioms cycle_has_distinct_predecessor_wen_witness
#print axioms cycle_has_distinct_predecessor_becoming_witness
#print axioms cycle_has_distinct_predecessor_equiv
#print axioms singleton_hasPredecessors_iff_wen_witness
#print axioms singleton_hasPredecessors_iff_becoming_witness
#print axioms singleton_hasPredecessors_iff_equiv
#print axioms bezoutCoprime_of_euclidGcd_one_wen_witness
#print axioms bezoutCoprime_of_euclidGcd_one_becoming_witness
#print axioms bezoutCoprime_of_euclidGcd_one_equiv

end WenCoreEquiv.DeriveCounting
