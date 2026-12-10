import Becoming.Kernel.Modal
import WenExport.ModalExport

set_option autoImplicit false

namespace WenEquivalence.Modal

open DaoliKernelExport
open Becoming.Kernel.Modal

universe u v w x

-- 0. Structural bridges between DaoliKernelExport and Init / Becoming

def dnOfNat : Nat → DNat
  | 0 => DNat.zero
  | n + 1 => DNat.succ (dnOfNat n)

def natOfDn : DNat → Nat
  | DNat.zero => 0
  | DNat.succ n => natOfDn n + 1

theorem natOfDn_dnOfNat : ∀ n : Nat, natOfDn (dnOfNat n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (natOfDn_dnOfNat n)

theorem dnOfNat_natOfDn : ∀ n : DNat, dnOfNat (natOfDn n) = n
  | DNat.zero => rfl
  | DNat.succ n => congrArg DNat.succ (dnOfNat_natOfDn n)

theorem deq_iff_eq {A : Type u} (a b : A) : DEq.{u + 1} A a b ↔ a = b :=
  ⟨fun h => @DEq.rec.{0, u + 1} A a (fun c _ => a = c) rfl b h,
   fun h => by subst h; exact DEq.refl⟩

theorem dand_iff_and (A B : Prop) : DAnd A B ↔ A ∧ B :=
  ⟨fun h => ⟨fstP A B h, sndP A B h⟩, fun ⟨a, b⟩ => DAnd.conj a b⟩

theorem dand_to_iff {A B : Prop} (h : DAnd (A → B) (B → A)) : A ↔ B :=
  have ⟨h1, h2⟩ := (dand_iff_and _ _).mp h
  ⟨h1, h2⟩

theorem iff_to_dand {A B : Prop} (h : A ↔ B) : DAnd (A → B) (B → A) :=
  (dand_iff_and _ _).mpr ⟨h.1, h.2⟩

theorem dnot_iff_not (A : Prop) : (A → DFalse) ↔ ¬ A :=
  ⟨fun h a => DFalse.rec (fun _ => False) (h a), fun h a => False.elim (h a)⟩

theorem dexists_iff_exists {α : Type u} (P : α → Prop) :
    DaoliKernelExport.Exists.{u + 1} α P ↔ ∃ y : α, P y :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{u + 1} α P (fun _ => ∃ y : α, P y) (fun z hz => ⟨z, hz⟩) h,
   fun ⟨z, hz⟩ => DaoliKernelExport.Exists.mk z hz⟩

noncomputable def prodToLean {A : Type u} {B : Type v} (p : DaoliKernelExport.Prod.{u, v} A B) : A × B :=
  (DaoliKernelExport.Prod.fst.{u, v} A B p, DaoliKernelExport.Prod.snd.{u, v} A B p)

noncomputable def leanToProd {A : Type u} {B : Type v} (p : A × B) : DaoliKernelExport.Prod.{u, v} A B :=
  DaoliKernelExport.Prod.mk p.1 p.2

theorem prodToLean_leanToProd {A : Type u} {B : Type v} (p : A × B) :
    prodToLean (leanToProd p) = p :=
  Prod.ext rfl rfl

theorem leanToProd_prodToLean {A : Type u} {B : Type v} (p : DaoliKernelExport.Prod.{u, v} A B) :
    leanToProd (prodToLean p) = p :=
  @DaoliKernelExport.Prod.rec.{0, u, v} A B (fun q => leanToProd (prodToLean q) = q) (fun _ _ => rfl) p

noncomputable def listToLean {A : Type u} : DaoliKernelExport.List.{u} A → _root_.List A
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons hd tl => hd :: listToLean tl

noncomputable def leanToList {A : Type u} : _root_.List A → DaoliKernelExport.List.{u} A
  | [] => DaoliKernelExport.List.nil
  | hd :: tl => DaoliKernelExport.List.cons hd (leanToList tl)

theorem listToLean_leanToList {A : Type u} :
    ∀ xs : _root_.List A, listToLean (leanToList xs) = xs
  | [] => rfl
  | _ :: tl => congrArg _ (listToLean_leanToList tl)

theorem leanToList_listToLean {A : Type u} :
    ∀ xs : DaoliKernelExport.List.{u} A, leanToList (listToLean xs) = xs
  | DaoliKernelExport.List.nil => rfl
  | DaoliKernelExport.List.cons _ tl => congrArg _ (leanToList_listToLean tl)

noncomputable def procToLean {S : Type u} {A : Type v} (P : DaoliKernelExport.Process.{u, v} S A) : Generative.Process S A :=
  ⟨fun s a t => DaoliKernelExport.Process.step.{u, v} S A P s a t⟩

noncomputable def leanToProc {S : Type u} {A : Type v} (P : Generative.Process S A) : DaoliKernelExport.Process.{u, v} S A :=
  DaoliKernelExport.Process.mk P.step

theorem trace_of_dtrace {S : Type u} {A : Type v} {P : DaoliKernelExport.Process.{u, v} S A}
    {s t : S} {as : DaoliKernelExport.List.{v} A}
    (h : DaoliKernelExport.Trace.{u, v} S A P s as t) :
    Generative.Trace (procToLean P) s (listToLean as) t :=
  @DaoliKernelExport.Trace.rec.{u, v} S A P
    (fun s' as' t' _ => Generative.Trace (procToLean P) s' (listToLean as') t')
    (fun s' => Generative.Trace.nil s')
    (fun _ _ _ _ _ hs _ ih => Generative.Trace.cons hs ih)
    s as t h

theorem dtrace_of_trace {S : Type u} {A : Type v} {P : Generative.Process S A}
    {s t : S} {as : _root_.List A} (h : Generative.Trace P s as t) :
    DaoliKernelExport.Trace.{u, v} S A (leanToProc P) s (leanToList as) t := by
  induction h with
  | nil s' => exact DaoliKernelExport.Trace.nil s'
  | @cons s' m' t' a' as' hStep _ ih =>
    exact DaoliKernelExport.Trace.cons s' m' t' a' (leanToList as') hStep ih

theorem dtrace_iff_trace {S : Type u} {A : Type v} {P : Generative.Process S A}
    {s t : S} {as : _root_.List A} :
    DaoliKernelExport.Trace.{u, v} S A (leanToProc P) s (leanToList as) t ↔ Generative.Trace P s as t :=
  ⟨fun h => by
    have ht := trace_of_dtrace h
    rw [listToLean_leanToList] at ht
    exact ht,
   fun h => dtrace_of_trace h⟩

theorem dnatLe_of_natLe {m n : Nat} (h : m ≤ n) : DaoliKernelExport.Le (dnOfNat m) (dnOfNat n) := by
  induction h with
  | refl => exact DaoliKernelExport.Le.refl
  | step _ ih => exact DaoliKernelExport.Le.step _ ih

theorem natLe_of_dnatLe {m n : DNat} (h : DaoliKernelExport.Le m n) : natOfDn m ≤ natOfDn n :=
  @DaoliKernelExport.Le.rec m (fun k _ => natOfDn m ≤ natOfDn k)
    (Nat.le_refl (natOfDn m)) (fun _ _ ih => Nat.le_succ_of_le ih) n h

-- Definition pointwise equivalences

theorem box_iff {S : Type u} (R : S → S → Prop) (P : S → Prop) (z : S) :
    DaoliKernelExport.Box.{u} S R P z ↔ Becoming.Kernel.Modal.Box R P z := Iff.rfl

theorem closed_iff {S : Type u} (R : S → S → Prop) (P : S → Prop) :
    DaoliKernelExport.Closed.{u} S R P ↔ Becoming.Kernel.Modal.Closed R P := Iff.rfl

theorem procStepRel_iff {S : Type u} {A : Type v} (P : Generative.Process S A) (s t : S) :
    DaoliKernelExport.procStepRel.{u, v} S A (leanToProc P) s t ↔
    Becoming.Kernel.Modal.procStepRel P s t :=
  dexists_iff_exists _

theorem fiberDecode_iff {S : Type u} {Q : Type v} (q : S → Q) (P : S → Prop) (z : Q) :
    DaoliKernelExport.fiberDecode.{u, v} S Q q P z ↔ Becoming.Kernel.Modal.fiberDecode q P z := by
  unfold DaoliKernelExport.fiberDecode Becoming.Kernel.Modal.fiberDecode
  constructor
  · intro h
    rcases (dexists_iff_exists _).mp h with ⟨s, hs⟩
    have ⟨hq, hp⟩ := (dand_iff_and _ _).mp hs
    exact ⟨s, (deq_iff_eq _ _).mp hq, hp⟩
  · intro ⟨s, hq, hp⟩
    exact DaoliKernelExport.Exists.mk s ((dand_iff_and _ _).mpr ⟨(deq_iff_eq _ _).mpr hq, hp⟩)

theorem contextEq_iff {C : Type u} {S : Type v} (live : C → S → Prop) (s t : S) :
    DaoliKernelExport.ContextEq.{u, v} C S live s t ↔ Becoming.Kernel.Modal.ContextEq live s t :=
  ⟨fun h c => dand_to_iff (h c),
   fun h c => iff_to_dand (h c)⟩

theorem exactSummary_iff {C : Type u} {S : Type v} {Q : Type w}
    (live : C → S → Prop) (q : S → Q) :
    DaoliKernelExport.ExactSummary.{u, v, w} C S Q live q ↔
    Becoming.Kernel.Modal.ExactSummary live q := by
  unfold DaoliKernelExport.ExactSummary Becoming.Kernel.Modal.ExactSummary
  constructor
  · intro h
    rcases (dexists_iff_exists _).mp h with ⟨dec, hDec⟩
    exact ⟨dec, fun c s => dand_to_iff (hDec c s)⟩
  · intro ⟨dec, hDec⟩
    exact DaoliKernelExport.Exists.mk dec (fun c s => iff_to_dand (hDec c s))

theorem paramIndep_iff {D : Type u} {V : Type v} (law : D → V → Prop) :
    DaoliKernelExport.ParamIndep.{u, v} D V law ↔ Becoming.Kernel.Modal.ParamIndep law := Iff.rfl

theorem monotoneOp_iff {S : Type u} (F : (S → Prop) → (S → Prop)) :
    DaoliKernelExport.MonotoneOp.{u} S F ↔ Becoming.Kernel.Modal.MonotoneOp F := Iff.rfl

theorem postFixed_iff {S : Type u} (F : (S → Prop) → (S → Prop)) (K : S → Prop) :
    DaoliKernelExport.PostFixed.{u} S F K ↔ Becoming.Kernel.Modal.PostFixed F K := Iff.rfl

theorem gfp_iff {S : Type u} (F : (S → Prop) → (S → Prop)) (z : S) :
    DaoliKernelExport.Gfp.{u} S F z ↔ Becoming.Kernel.Modal.Gfp F z := by
  unfold DaoliKernelExport.Gfp Becoming.Kernel.Modal.Gfp
  constructor
  · intro h
    rcases (dexists_iff_exists _).mp h with ⟨K, hK⟩
    exact ⟨K, (dand_iff_and _ _).mp hK⟩
  · intro ⟨K, hP, hK⟩
    exact DaoliKernelExport.Exists.mk K ((dand_iff_and _ _).mpr ⟨hP, hK⟩)

theorem guardBoxOp_iff {S : Type u} (R : S → S → Prop) (guard K : S → Prop) (z : S) :
    DaoliKernelExport.guardBoxOp.{u} S R guard K z ↔ Becoming.Kernel.Modal.guardBoxOp R guard K z :=
  dand_iff_and _ _

theorem soundFor_iff {U : Type u} (Agree : U → U → Prop) (S T : U → Prop) :
    DaoliKernelExport.SoundFor.{u} U Agree S T ↔ Becoming.Kernel.Modal.SoundFor Agree S T :=
  dand_iff_and _ _

theorem bestSound_iff {U : Type u} (Agree : U → U → Prop) (T : U → Prop) (z : U) :
    DaoliKernelExport.BestSound.{u} U Agree T z ↔ Becoming.Kernel.Modal.BestSound Agree T z :=
  Iff.trans (gfp_iff _ z)
    ⟨fun ⟨K, hPost, hKz⟩ => ⟨K, fun y hy => (guardBoxOp_iff _ _ _ _).mp (hPost y hy), hKz⟩,
     fun ⟨K, hPost, hKz⟩ => ⟨K, fun y hy => (guardBoxOp_iff _ _ _ _).mpr (hPost y hy), hKz⟩⟩

theorem diamond_iff {S : Type u} (R : S → S → Prop) (P : S → Prop) (z : S) :
    DaoliKernelExport.Diamond.{u} S R P z ↔ Becoming.Kernel.Modal.Diamond R P z := by
  unfold DaoliKernelExport.Diamond Becoming.Kernel.Modal.Diamond
  constructor
  · intro h
    rcases (dexists_iff_exists _).mp h with ⟨y, hy⟩
    exact ⟨y, (dand_iff_and _ _).mp hy⟩
  · intro ⟨y, hr, hp⟩
    exact DaoliKernelExport.Exists.mk y ((dand_iff_and _ _).mpr ⟨hr, hp⟩)

theorem preFixed_iff {S : Type u} (F : (S → Prop) → (S → Prop)) (K : S → Prop) :
    DaoliKernelExport.PreFixed.{u} S F K ↔ Becoming.Kernel.Modal.PreFixed F K := Iff.rfl

theorem lfp_iff {S : Type u} (F : (S → Prop) → (S → Prop)) (z : S) :
    DaoliKernelExport.Lfp.{u} S F z ↔ Becoming.Kernel.Modal.Lfp F z := Iff.rfl

theorem relClosure_iff {S : Type u} (Q : S → S → Prop) (a b : S) :
    DaoliKernelExport.relClosure.{u} S Q a b ↔ Becoming.Kernel.Modal.relClosure Q a b := Iff.rfl

-- Helper for equating monotone/pre/post-fixed across pointwise-equivalent operators
theorem postFixed_congr {S : Type u} {F G : (S → Prop) → (S → Prop)}
    (hFG : ∀ K z, F K z ↔ G K z) (K : S → Prop) :
    Becoming.Kernel.Modal.PostFixed F K ↔ Becoming.Kernel.Modal.PostFixed G K :=
  ⟨fun h z hz => (hFG K z).mp (h z hz), fun h z hz => (hFG K z).mpr (h z hz)⟩

theorem gfp_congr {S : Type u} {F G : (S → Prop) → (S → Prop)}
    (hFG : ∀ K z, F K z ↔ G K z) (z : S) :
    Becoming.Kernel.Modal.Gfp F z ↔ Becoming.Kernel.Modal.Gfp G z :=
  ⟨fun ⟨K, hP, hK⟩ => ⟨K, (postFixed_congr hFG K).mp hP, hK⟩,
   fun ⟨K, hP, hK⟩ => ⟨K, (postFixed_congr hFG K).mpr hP, hK⟩⟩

theorem dor_iff_or (A B : Prop) : DOr A B ↔ A ∨ B :=
  ⟨fun h => match h with | DOr.inl a => Or.inl a | DOr.inr b => Or.inr b,
   fun h => Or.elim h DOr.inl DOr.inr⟩

theorem mem_iff_listToLean {α : Type u} (x : α) (l : DaoliKernelExport.List.{u} α) :
    DaoliKernelExport.Mem.{u} α x l ↔ x ∈ listToLean l := by
  constructor
  · intro h
    induction h with
    | head _ => exact _root_.List.Mem.head _
    | tail b _ _ ih => exact _root_.List.Mem.tail b ih
  · intro h
    induction l with
    | nil => cases h
    | cons y ys ih =>
      cases h with
      | head _ => exact DaoliKernelExport.Mem.head ys
      | tail _ h' => exact DaoliKernelExport.Mem.tail y ys (ih h')

theorem mem_iff_leanToList {α : Type u} (x : α) (l : _root_.List α) :
    DaoliKernelExport.Mem.{u} α x (leanToList l) ↔ x ∈ l := by
  constructor
  · intro h
    induction l with
    | nil => cases h
    | cons y ys ih =>
      cases h with
      | head _ => exact _root_.List.Mem.head _
      | tail _ _ h' => exact _root_.List.Mem.tail _ (ih h')
  · intro h
    induction h with
    | head _ => exact DaoliKernelExport.Mem.head _
    | tail b _ ih => exact DaoliKernelExport.Mem.tail b _ ih

def decOfDecidable {P : Prop} : Decidable P → Dec P
  | isTrue h => Dec.isTrue h
  | isFalse h => Dec.isFalse (fun hp => False.elim (h hp))

def decidableOfDec {P : Prop} : Dec P → Decidable P
  | Dec.isTrue h => isTrue h
  | Dec.isFalse h => isFalse (fun hp => (nomatch h hp))

def decDeqOfDecEq {S : Type v} (decEq : DecidableEq S) (a b : S) : Dec (DEq.{(v + 1)} S a b) :=
  match decEq a b with
  | isTrue h => Dec.isTrue ((deq_iff_eq a b).mpr h)
  | isFalse h => Dec.isFalse (fun hd => False.elim (h ((deq_iff_eq a b).mp hd)))

def decEqOfDecDeq {S : Type v} (d : ∀ a b : S, Dec (DEq.{(v + 1)} S a b)) : DecidableEq S :=
  fun a b => match d a b with
  | Dec.isTrue h => isTrue ((deq_iff_eq a b).mp h)
  | Dec.isFalse h => isFalse (fun he => nomatch h ((deq_iff_eq a b).mpr he))

theorem quotRel_iff {S : Type u} {Q : Type v} (q : S → Q) (R : S → S → Prop) (k k' : Q) :
    DaoliKernelExport.quotRel.{u, v} S Q q R k k' ↔ Becoming.Kernel.Modal.quotRel q R k k' := by
  unfold DaoliKernelExport.quotRel Becoming.Kernel.Modal.quotRel
  constructor
  · intro h
    rcases (dexists_iff_exists _).mp h with ⟨s, hs⟩
    rcases (dexists_iff_exists _).mp hs with ⟨t, ht⟩
    have ⟨hq1, rest⟩ := (dand_iff_and _ _).mp ht
    have ⟨hr, hq2⟩ := (dand_iff_and _ _).mp rest
    exact ⟨s, t, (deq_iff_eq _ _).mp hq1, hr, (deq_iff_eq _ _).mp hq2⟩
  · intro ⟨s, t, hq1, hr, hq2⟩
    exact DaoliKernelExport.Exists.mk s (DaoliKernelExport.Exists.mk t
      ((dand_iff_and _ _).mpr ⟨(deq_iff_eq _ _).mpr hq1, (dand_iff_and _ _).mpr ⟨hr, (deq_iff_eq _ _).mpr hq2⟩⟩))

theorem seqRel_iff {S : Type u} (R₁ R₂ : S → S → Prop) (x z : S) :
    DaoliKernelExport.seqRel.{u} S R₁ R₂ x z ↔ Becoming.Kernel.Modal.seqRel R₁ R₂ x z := by
  unfold DaoliKernelExport.seqRel Becoming.Kernel.Modal.seqRel
  constructor
  · intro h
    rcases (dexists_iff_exists _).mp h with ⟨y, hy⟩
    exact ⟨y, (dand_iff_and _ _).mp hy⟩
  · intro ⟨y, h1, h2⟩
    exact DaoliKernelExport.Exists.mk y ((dand_iff_and _ _).mpr ⟨h1, h2⟩)

theorem fiberSplit_iff {S₁ : Type u} {S₂ : Type v} (q : S₁ → S₂) (P : S₁ → Prop) :
    DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ q P ↔ Becoming.Kernel.Modal.FiberSplit q P := by
  unfold DaoliKernelExport.FiberSplit Becoming.Kernel.Modal.FiberSplit
  constructor
  · intro h
    rcases (dexists_iff_exists _).mp h with ⟨x, hx⟩
    rcases (dexists_iff_exists _).mp hx with ⟨y, hy⟩
    have ⟨hq, rest⟩ := (dand_iff_and _ _).mp hy
    have ⟨hPx, hNy⟩ := (dand_iff_and _ _).mp rest
    exact ⟨x, y, (deq_iff_eq _ _).mp hq, hPx, (dnot_iff_not _).mp hNy⟩
  · intro ⟨x, y, hq, hPx, hNy⟩
    exact DaoliKernelExport.Exists.mk x (DaoliKernelExport.Exists.mk y
      ((dand_iff_and _ _).mpr ⟨(deq_iff_eq _ _).mpr hq, (dand_iff_and _ _).mpr ⟨hPx, (dnot_iff_not _).mpr hNy⟩⟩))

theorem box_congr {S : Type u} {R₁ R₂ : S → S → Prop}
    (hR : ∀ a b, R₁ a b ↔ R₂ a b) (K : S → Prop) (z : S) :
    Becoming.Kernel.Modal.Box R₁ K z ↔ Becoming.Kernel.Modal.Box R₂ K z :=
  ⟨fun h y r => h y ((hR z y).mpr r), fun h y r => h y ((hR z y).mp r)⟩

theorem closed_congr {S : Type u} {R₁ R₂ : S → S → Prop}
    (hR : ∀ a b, R₁ a b ↔ R₂ a b) (P : S → Prop) :
    Becoming.Kernel.Modal.Closed R₁ P ↔ Becoming.Kernel.Modal.Closed R₂ P :=
  ⟨fun h x hx y r => h x hx y ((hR x y).mpr r), fun h x hx y r => h x hx y ((hR x y).mp r)⟩

theorem preFixed_congr {S : Type u} {F G : (S → Prop) → (S → Prop)}
    (hFG : ∀ K z, F K z ↔ G K z) (K : S → Prop) :
    Becoming.Kernel.Modal.PreFixed F K ↔ Becoming.Kernel.Modal.PreFixed G K :=
  ⟨fun h z hz => h z ((hFG K z).mpr hz), fun h z hz => h z ((hFG K z).mp hz)⟩

theorem lfp_congr {S : Type u} {F G : (S → Prop) → (S → Prop)}
    (hFG : ∀ K z, F K z ↔ G K z) (z : S) :
    Becoming.Kernel.Modal.Lfp F z ↔ Becoming.Kernel.Modal.Lfp G z :=
  ⟨fun h K hP => h K ((preFixed_congr hFG K).mpr hP),
   fun h K hP => h K ((preFixed_congr hFG K).mp hP)⟩

-- Section 1: Box & Closed (8/8)

def box_mono_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P Q : S → Prop),
    (∀ z, P z → Q z) → ∀ z, DaoliKernelExport.Box.{u} S R P z → DaoliKernelExport.Box.{u} S R Q z

def box_mono_becoming_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P Q : S → Prop),
    (∀ z, P z → Q z) → ∀ z, Becoming.Kernel.Modal.Box R P z → Becoming.Kernel.Modal.Box R Q z

theorem box_mono_wen_witness : box_mono_wen_stmt.{u} := @DaoliKernelExport.box_mono.{u}
theorem box_mono_becoming_witness : box_mono_becoming_stmt.{u} :=
  fun S R P Q hSub z hBox => @Becoming.Kernel.Modal.box_mono.{u} S R P Q hSub z hBox
theorem box_mono_equiv : box_mono_wen_stmt.{u} ↔ box_mono_becoming_stmt.{u} := Iff.rfl

def box_antitone_rel_wen_stmt : Prop :=
  ∀ (S : Type u) (R R' : S → S → Prop),
    (∀ a b, R' a b → R a b) → ∀ (P : S → Prop) (z : S),
      DaoliKernelExport.Box.{u} S R P z → DaoliKernelExport.Box.{u} S R' P z

def box_antitone_rel_becoming_stmt : Prop :=
  ∀ (S : Type u) (R R' : S → S → Prop),
    (∀ a b, R' a b → R a b) → ∀ (P : S → Prop) (z : S),
      Becoming.Kernel.Modal.Box R P z → Becoming.Kernel.Modal.Box R' P z

theorem box_antitone_rel_wen_witness : box_antitone_rel_wen_stmt.{u} := @DaoliKernelExport.box_antitone_rel.{u}
theorem box_antitone_rel_becoming_witness : box_antitone_rel_becoming_stmt.{u} :=
  fun S R R' hRef P z hBox => @Becoming.Kernel.Modal.box_antitone_rel.{u} S R R' hRef P z hBox
theorem box_antitone_rel_equiv : box_antitone_rel_wen_stmt.{u} ↔ box_antitone_rel_becoming_stmt.{u} := Iff.rfl

def closed_iff_respects_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P : S → Prop),
    DAnd (DaoliKernelExport.Closed.{u} S R P → ∀ a b, R a b → P a → P b)
         ((∀ a b, R a b → P a → P b) → DaoliKernelExport.Closed.{u} S R P)

def closed_iff_respects_becoming_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P : S → Prop),
    Becoming.Kernel.Modal.Closed R P ↔ ∀ a b, R a b → P a → P b

theorem closed_iff_respects_wen_witness : closed_iff_respects_wen_stmt.{u} :=
  @DaoliKernelExport.closed_iff_respects.{u}
theorem closed_iff_respects_becoming_witness : closed_iff_respects_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.closed_iff_respects.{u}
theorem closed_iff_respects_equiv :
    closed_iff_respects_wen_stmt.{u} ↔ closed_iff_respects_becoming_stmt.{u} :=
  ⟨fun h S R P => dand_to_iff (h S R P),
   fun h S R P => iff_to_dand (h S R P)⟩

def closed_antitone_rel_wen_stmt : Prop :=
  ∀ (S : Type u) (R R' : S → S → Prop),
    (∀ a b, R' a b → R a b) → ∀ (P : S → Prop),
      DaoliKernelExport.Closed.{u} S R P → DaoliKernelExport.Closed.{u} S R' P

def closed_antitone_rel_becoming_stmt : Prop :=
  ∀ (S : Type u) (R R' : S → S → Prop),
    (∀ a b, R' a b → R a b) → ∀ (P : S → Prop),
      Becoming.Kernel.Modal.Closed R P → Becoming.Kernel.Modal.Closed R' P

theorem closed_antitone_rel_wen_witness : closed_antitone_rel_wen_stmt.{u} :=
  @DaoliKernelExport.closed_antitone_rel.{u}
theorem closed_antitone_rel_becoming_witness : closed_antitone_rel_becoming_stmt.{u} :=
  fun S R R' hRef P hC => @Becoming.Kernel.Modal.closed_antitone_rel.{u} S R R' hRef P hC
theorem closed_antitone_rel_equiv :
    closed_antitone_rel_wen_stmt.{u} ↔ closed_antitone_rel_becoming_stmt.{u} := Iff.rfl

def closed_iff_process_invariant_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (I : S → Prop),
    DAnd (DaoliKernelExport.Closed.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) I →
            ∀ s a t, DaoliKernelExport.Process.step.{u, v} S A P s a t → I s → I t)
         ((∀ s a t, DaoliKernelExport.Process.step.{u, v} S A P s a t → I s → I t) →
            DaoliKernelExport.Closed.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) I)

def closed_iff_process_invariant_becoming_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : Generative.Process S A) (I : S → Prop),
    Becoming.Kernel.Modal.Closed (Becoming.Kernel.Modal.procStepRel P) I ↔
    ∀ s a t, P.step s a t → I s → I t

theorem closed_iff_process_invariant_wen_witness :
    closed_iff_process_invariant_wen_stmt.{u, v} :=
  @DaoliKernelExport.closed_iff_process_invariant.{u, v}
theorem closed_iff_process_invariant_becoming_witness :
    closed_iff_process_invariant_becoming_stmt.{u, v} :=
  fun S A P I => @Becoming.Kernel.Modal.closed_iff_process_invariant.{u, v} S A P I
theorem closed_iff_process_invariant_equiv :
    closed_iff_process_invariant_wen_stmt.{u, v} ↔
    closed_iff_process_invariant_becoming_stmt.{u, v} := by
  constructor
  · intro h S A P I
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S A (leanToProc P) I)
    exact ⟨fun hc => h1 (fun s hs t ht => hc s hs t ((procStepRel_iff P s t).mp ht)),
           fun hi s hs t ht => h2 hi s hs t ((procStepRel_iff P s t).mpr ht)⟩
  · intro h S A P
    cases P with
    | mk stepFn =>
      intro I
      have ⟨h1, h2⟩ := h S A ⟨stepFn⟩ I
      exact (dand_iff_and _ _).mpr
        ⟨fun hc => h1 (fun s hs t ht => hc s hs t ((dexists_iff_exists _).mpr ht)),
         fun hi s hs t ht => h2 hi s hs t ((dexists_iff_exists _).mp ht)⟩

def respecting_reads_alike_wen_stmt : Prop :=
  ∀ (U : Type u) (W : Type v) (V : Type w) (R : U → U → Prop)
    (reads : W → V → Prop) (same : V → V → Prop),
    (∀ y a b, reads y a → reads y b → same a b) →
    ∀ (j : U → W) (u1 u2 : U), R u1 u2 → ∀ a b,
      (R u1 u2 → reads (j u1) a → reads (j u2) a) →
      reads (j u1) a → reads (j u2) b → same a b

def respecting_reads_alike_becoming_stmt : Prop := respecting_reads_alike_wen_stmt.{u, v, w}

theorem respecting_reads_alike_wen_witness : respecting_reads_alike_wen_stmt.{u, v, w} :=
  @DaoliKernelExport.respecting_reads_alike.{u, v, w}
theorem respecting_reads_alike_becoming_witness : respecting_reads_alike_becoming_stmt.{u, v, w} :=
  fun U W V R reads same hOne j u1 u2 hR a b hPass ha hb =>
    @Becoming.Kernel.Modal.respecting_reads_alike.{u, v, w}
      U W V R reads same hOne j u1 u2 hR a b hPass ha hb
theorem respecting_reads_alike_equiv :
    respecting_reads_alike_wen_stmt.{u, v, w} ↔ respecting_reads_alike_becoming_stmt.{u, v, w} :=
  Iff.rfl

def Closed_not_entails_wen_stmt : Prop :=
  ∀ (U : Type u) (R : U → U → Prop) (P Target : U → Prop),
    DaoliKernelExport.Closed.{u} U R P → (∀ z, P z → Target z) →
    ∀ z z0, R z z0 → (Target z0 → DFalse) → P z → DFalse

def Closed_not_entails_becoming_stmt : Prop :=
  ∀ (U : Type u) (R : U → U → Prop) (P Target : U → Prop),
    Becoming.Kernel.Modal.Closed R P → (∀ z, P z → Target z) →
    ∀ z z0, R z z0 → ¬ Target z0 → ¬ P z

theorem Closed_not_entails_wen_witness : Closed_not_entails_wen_stmt.{u} :=
  @DaoliKernelExport.Closed.not_entails.{u}
theorem Closed_not_entails_becoming_witness : Closed_not_entails_becoming_stmt.{u} :=
  fun U R P Target hC hE z z0 hR hF =>
    @Becoming.Kernel.Modal.Closed.not_entails.{u} U R P Target hC hE z z0 hR hF
theorem Closed_not_entails_equiv :
    Closed_not_entails_wen_stmt.{u} ↔ Closed_not_entails_becoming_stmt.{u} :=
  ⟨fun h U R P Target hC hE z z0 hR hF hz =>
     (dnot_iff_not _).mp (h U R P Target hC hE z z0 hR ((dnot_iff_not _).mpr hF)) hz,
   fun h U R P Target hC hE z z0 hR hF hz =>
     (dnot_iff_not _).mpr (h U R P Target hC hE z z0 hR ((dnot_iff_not _).mp hF)) hz⟩

def Closed_cannot_entail_wen_stmt : Prop :=
  ∀ (U : Type u) (R : U → U → Prop) (P Target : U → Prop),
    DaoliKernelExport.Closed.{u} U R P → ∀ z z0, P z → R z z0 →
    (Target z0 → DFalse) → (∀ y, P y → Target y) → DFalse

def Closed_cannot_entail_becoming_stmt : Prop :=
  ∀ (U : Type u) (R : U → U → Prop) (P Target : U → Prop),
    Becoming.Kernel.Modal.Closed R P → ∀ z z0, P z → R z z0 →
    ¬ Target z0 → ¬ (∀ y, P y → Target y)

theorem Closed_cannot_entail_wen_witness : Closed_cannot_entail_wen_stmt.{u} :=
  @DaoliKernelExport.Closed.cannot_entail.{u}
theorem Closed_cannot_entail_becoming_witness : Closed_cannot_entail_becoming_stmt.{u} :=
  fun U R P Target hC z z0 hH hR hF =>
    @Becoming.Kernel.Modal.Closed.cannot_entail.{u} U R P Target hC z z0 hH hR hF
theorem Closed_cannot_entail_equiv :
    Closed_cannot_entail_wen_stmt.{u} ↔ Closed_cannot_entail_becoming_stmt.{u} :=
  ⟨fun h U R P Target hC z z0 hH hR hF =>
     (dnot_iff_not _).mp (h U R P Target hC z z0 hH hR ((dnot_iff_not _).mpr hF)),
   fun h U R P Target hC z z0 hH hR hF =>
     (dnot_iff_not _).mpr (h U R P Target hC z z0 hH hR ((dnot_iff_not _).mp hF))⟩

-- Section 2: Indistinguishability Bus & Context Summaries (9/15)

def factorizing_cert_iff_closed_wen_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop),
    DAnd (DaoliKernelExport.Exists.{u + 1} (U → Prop)
            (fun cert => DAnd (DaoliKernelExport.Closed.{u} U Agree cert)
                              (∀ z, DAnd (cert z → PropU z) (PropU z → cert z))) →
            DaoliKernelExport.Closed.{u} U Agree PropU)
         (DaoliKernelExport.Closed.{u} U Agree PropU →
          DaoliKernelExport.Exists.{u + 1} (U → Prop)
            (fun cert => DAnd (DaoliKernelExport.Closed.{u} U Agree cert)
                              (∀ z, DAnd (cert z → PropU z) (PropU z → cert z))))

def factorizing_cert_iff_closed_becoming_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop),
    (∃ cert : U → Prop, Becoming.Kernel.Modal.Closed Agree cert ∧ ∀ z, cert z ↔ PropU z) ↔
    Becoming.Kernel.Modal.Closed Agree PropU

theorem factorizing_cert_iff_closed_wen_witness : factorizing_cert_iff_closed_wen_stmt.{u} :=
  @DaoliKernelExport.factorizing_cert_iff_closed.{u}
theorem factorizing_cert_iff_closed_becoming_witness :
    factorizing_cert_iff_closed_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.factorizing_cert_iff_closed.{u}
theorem factorizing_cert_iff_closed_equiv :
    factorizing_cert_iff_closed_wen_stmt.{u} ↔ factorizing_cert_iff_closed_becoming_stmt.{u} := by
  have helper : ∀ (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop),
      DaoliKernelExport.Exists.{u + 1} (U → Prop)
        (fun cert => DAnd (DaoliKernelExport.Closed.{u} U Agree cert)
                          (∀ z, DAnd (cert z → PropU z) (PropU z → cert z))) ↔
      ∃ cert : U → Prop, Becoming.Kernel.Modal.Closed Agree cert ∧ ∀ z, cert z ↔ PropU z := by
    intro U Agree PropU
    constructor
    · intro h
      rcases (dexists_iff_exists _).mp h with ⟨cert, hc⟩
      have ⟨hCl, hIff⟩ := (dand_iff_and _ _).mp hc
      exact ⟨cert, hCl, fun z => dand_to_iff (hIff z)⟩
    · intro ⟨cert, hCl, hIff⟩
      exact DaoliKernelExport.Exists.mk cert
        ((dand_iff_and _ _).mpr ⟨hCl, fun z => iff_to_dand (hIff z)⟩)
  constructor
  · intro h U Agree PropU
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h U Agree PropU)
    exact ⟨fun hex => h1 ((helper U Agree PropU).mpr hex),
           fun hcl => (helper U Agree PropU).mp (h2 hcl)⟩
  · intro h U Agree PropU
    have ⟨h1, h2⟩ := h U Agree PropU
    exact (dand_iff_and _ _).mpr
      ⟨fun hex => h1 ((helper U Agree PropU).mp hex),
       fun hcl => (helper U Agree PropU).mpr (h2 hcl)⟩

def agree_refutes_closed_cert_wen_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U),
    Agree u1 u2 → PropU u1 → (PropU u2 → DFalse) → ∀ (cert : U → Prop),
      DaoliKernelExport.Closed.{u} U Agree cert →
      DAnd ((∀ z, cert z → PropU z) → cert u1 → DFalse)
        (DAnd ((∀ z, PropU z → cert z) → cert u2)
              (DAnd (∀ z, PropU z → cert z) (∀ z, cert z → PropU z) → DFalse))

def agree_refutes_closed_cert_becoming_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U),
    Agree u1 u2 → PropU u1 → ¬ PropU u2 → ∀ (cert : U → Prop),
      Becoming.Kernel.Modal.Closed Agree cert →
      ((∀ z, cert z → PropU z) → ¬ cert u1) ∧
      ((∀ z, PropU z → cert z) → cert u2) ∧
      ¬ ((∀ z, PropU z → cert z) ∧ (∀ z, cert z → PropU z))

theorem agree_refutes_closed_cert_wen_witness : agree_refutes_closed_cert_wen_stmt.{u} :=
  @DaoliKernelExport.agree_refutes_closed_cert.{u}
theorem agree_refutes_closed_cert_becoming_witness :
    agree_refutes_closed_cert_becoming_stmt.{u} :=
  fun U Agree PropU u1 u2 hA hY hN cert hC =>
    @Becoming.Kernel.Modal.agree_refutes_closed_cert.{u} U Agree PropU u1 u2 hA hY hN cert hC
theorem agree_refutes_closed_cert_equiv :
    agree_refutes_closed_cert_wen_stmt.{u} ↔ agree_refutes_closed_cert_becoming_stmt.{u} := by
  constructor
  · intro h U Agree PropU u1 u2 hA hY hN cert hC
    have ⟨h1, rest⟩ := (dand_iff_and _ _).mp
      (h U Agree PropU u1 u2 hA hY ((dnot_iff_not _).mpr hN) cert hC)
    have ⟨h2, h3⟩ := (dand_iff_and _ _).mp rest
    exact ⟨fun hs hc => (dnot_iff_not _).mp (h1 hs) hc, h2,
      fun hb => (dnot_iff_not _).mp h3 ((dand_iff_and _ _).mpr hb)⟩
  · intro h U Agree PropU u1 u2 hA hY hN cert hC
    have ⟨h1, h2, h3⟩ := h U Agree PropU u1 u2 hA hY ((dnot_iff_not _).mp hN) cert hC
    exact (dand_iff_and _ _).mpr
      ⟨fun hs hc => (dnot_iff_not _).mpr (h1 hs) hc,
       (dand_iff_and _ _).mpr ⟨h2, (dnot_iff_not _).mpr fun hb => h3 ((dand_iff_and _ _).mp hb)⟩⟩

def widening_preserves_closed_wen_stmt : Prop :=
  ∀ (U : Type u) (AgreeCoarse AgreeWide : U → U → Prop) (P : U → Prop),
    (∀ a b, AgreeWide a b → AgreeCoarse a b) →
    DaoliKernelExport.Closed.{u} U AgreeCoarse P → DaoliKernelExport.Closed.{u} U AgreeWide P

def widening_preserves_closed_becoming_stmt : Prop :=
  ∀ (U : Type u) (AgreeCoarse AgreeWide : U → U → Prop) (P : U → Prop),
    (∀ a b, AgreeWide a b → AgreeCoarse a b) →
    Becoming.Kernel.Modal.Closed AgreeCoarse P → Becoming.Kernel.Modal.Closed AgreeWide P

theorem widening_preserves_closed_wen_witness : widening_preserves_closed_wen_stmt.{u} :=
  @DaoliKernelExport.widening_preserves_closed.{u}
theorem widening_preserves_closed_becoming_witness :
    widening_preserves_closed_becoming_stmt.{u} :=
  fun U AC AW P hRef hC => @Becoming.Kernel.Modal.widening_preserves_closed.{u} U AC AW P hRef hC
theorem widening_preserves_closed_equiv :
    widening_preserves_closed_wen_stmt.{u} ↔ widening_preserves_closed_becoming_stmt.{u} := Iff.rfl

def merged_reads_alike_wen_stmt : Prop :=
  ∀ (Q : Type u) (W : Type v) (V : Type w) (reads : W → V → Prop) (same : V → V → Prop),
    (∀ y a b, reads y a → reads y b → same a b) →
    ∀ (judge : Q → W) (k k' : Q), DEq.{(u + 1)} Q k k' →
    ∀ a b, reads (judge k) a → reads (judge k') b → same a b

def merged_reads_alike_becoming_stmt : Prop :=
  ∀ (Q : Type u) (W : Type v) (V : Type w) (reads : W → V → Prop) (same : V → V → Prop),
    (∀ y a b, reads y a → reads y b → same a b) →
    ∀ (judge : Q → W) (k k' : Q), k = k' →
    ∀ a b, reads (judge k) a → reads (judge k') b → same a b

theorem merged_reads_alike_wen_witness : merged_reads_alike_wen_stmt.{u, v, w} :=
  @DaoliKernelExport.merged_reads_alike.{u, v, w}
theorem merged_reads_alike_becoming_witness : merged_reads_alike_becoming_stmt.{u, v, w} :=
  fun Q W V reads same hOne judge k k' hk a b ha hb =>
    @Becoming.Kernel.Modal.merged_reads_alike.{u, v, w} Q W V reads same hOne judge k k' hk a b ha hb
theorem merged_reads_alike_equiv :
    merged_reads_alike_wen_stmt.{u, v, w} ↔ merged_reads_alike_becoming_stmt.{u, v, w} :=
  ⟨fun h Q W V reads same hOne judge k k' hk =>
     h Q W V reads same hOne judge k k' ((deq_iff_eq _ _).mpr hk),
   fun h Q W V reads same hOne judge k k' hk =>
     h Q W V reads same hOne judge k k' ((deq_iff_eq _ _).mp hk)⟩

def judge_alike_on_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (W : Type w) (V : Type x)
    (reads : W → V → Prop) (same : V → V → Prop),
    (∀ y a b, reads y a → reads y b → same a b) →
    ∀ (D : S → Prop) (q : S → Q) (f : S → V) (judge : Q → W),
      (∀ s, D s → reads (judge (q s)) (f s)) →
      ∀ s t, D s → D t → DEq.{(v + 1)} Q (q s) (q t) → same (f s) (f t)

def judge_alike_on_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (W : Type w) (V : Type x)
    (reads : W → V → Prop) (same : V → V → Prop),
    (∀ y a b, reads y a → reads y b → same a b) →
    ∀ (D : S → Prop) (q : S → Q) (f : S → V) (judge : Q → W),
      (∀ s, D s → reads (judge (q s)) (f s)) →
      ∀ s t, D s → D t → q s = q t → same (f s) (f t)

theorem judge_alike_on_wen_witness : judge_alike_on_wen_stmt.{u, v, w, x} :=
  @DaoliKernelExport.judge_alike_on.{u, v, w, x}
theorem judge_alike_on_becoming_witness : judge_alike_on_becoming_stmt.{u, v, w, x} :=
  fun S Q W V reads same hOne D q f judge hJ =>
    @Becoming.Kernel.Modal.judge_alike_on.{u, v, w, x} S Q W V reads same hOne D q f judge hJ
theorem judge_alike_on_equiv :
    judge_alike_on_wen_stmt.{u, v, w, x} ↔ judge_alike_on_becoming_stmt.{u, v, w, x} :=
  ⟨fun h S Q W V reads same hOne D q f judge hJ s t hs ht hq =>
     h S Q W V reads same hOne D q f judge hJ s t hs ht ((deq_iff_eq _ _).mpr hq),
   fun h S Q W V reads same hOne D q f judge hJ s t hs ht hq =>
     h S Q W V reads same hOne D q f judge hJ s t hs ht ((deq_iff_eq _ _).mp hq)⟩

def merged_refutes_judge_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (W : Type w) (V : Type x)
    (reads : W → V → Prop) (same : V → V → Prop),
    (∀ y a b, reads y a → reads y b → same a b) →
    ∀ (D : S → Prop) (q : S → Q) (f : S → V) (s t : S),
      D s → D t → DEq.{(v + 1)} Q (q s) (q t) → (same (f s) (f t) → DFalse) →
      DaoliKernelExport.Exists.{(max v w) + 1} (Q → W)
        (fun judge => ∀ z, D z → reads (judge (q z)) (f z)) → DFalse

def merged_refutes_judge_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (W : Type w) (V : Type x)
    (reads : W → V → Prop) (same : V → V → Prop),
    (∀ y a b, reads y a → reads y b → same a b) →
    ∀ (D : S → Prop) (q : S → Q) (f : S → V) (s t : S),
      D s → D t → q s = q t → ¬ same (f s) (f t) →
      ¬ ∃ judge : Q → W, ∀ z, D z → reads (judge (q z)) (f z)

theorem merged_refutes_judge_wen_witness : merged_refutes_judge_wen_stmt.{u, v, w, x} :=
  @DaoliKernelExport.merged_refutes_judge.{u, v, w, x}
theorem merged_refutes_judge_becoming_witness : merged_refutes_judge_becoming_stmt.{u, v, w, x} :=
  fun S Q W V reads same hOne D q f s t hs ht hq hAp =>
    @Becoming.Kernel.Modal.merged_refutes_judge.{u, v, w, x} S Q W V reads same hOne D q f s t hs ht hq hAp
theorem merged_refutes_judge_equiv :
    merged_refutes_judge_wen_stmt.{u, v, w, x} ↔ merged_refutes_judge_becoming_stmt.{u, v, w, x} :=
  ⟨fun h S Q W V reads same hOne D q f s t hs ht hq hAp hex =>
     (dnot_iff_not _).mp (h S Q W V reads same hOne D q f s t hs ht
       ((deq_iff_eq _ _).mpr hq) ((dnot_iff_not _).mpr hAp))
       ((dexists_iff_exists _).mpr hex),
   fun h S Q W V reads same hOne D q f s t hs ht hq hAp hex =>
     (dnot_iff_not _).mpr (h S Q W V reads same hOne D q f s t hs ht
       ((deq_iff_eq _ _).mp hq) ((dnot_iff_not _).mp hAp))
       ((dexists_iff_exists _).mp hex)⟩

def fiberDecode_exact_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (q : S → Q) (P : S → Prop),
    DAnd ((∀ s, DAnd (DaoliKernelExport.fiberDecode.{u, v} S Q q P (q s) → P s)
                     (P s → DaoliKernelExport.fiberDecode.{u, v} S Q q P (q s))) →
            ∀ s t, DEq.{(v + 1)} Q (q s) (q t) → P s → P t)
         ((∀ s t, DEq.{(v + 1)} Q (q s) (q t) → P s → P t) →
            ∀ s, DAnd (DaoliKernelExport.fiberDecode.{u, v} S Q q P (q s) → P s)
                      (P s → DaoliKernelExport.fiberDecode.{u, v} S Q q P (q s)))

def fiberDecode_exact_iff_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (q : S → Q) (P : S → Prop),
    (∀ s, Becoming.Kernel.Modal.fiberDecode q P (q s) ↔ P s) ↔
    ∀ s t, q s = q t → P s → P t

theorem fiberDecode_exact_iff_wen_witness : fiberDecode_exact_iff_wen_stmt.{u, v} :=
  @DaoliKernelExport.fiberDecode_exact_iff.{u, v}
theorem fiberDecode_exact_iff_becoming_witness : fiberDecode_exact_iff_becoming_stmt.{u, v} :=
  @Becoming.Kernel.Modal.fiberDecode_exact_iff.{u, v}
theorem fiberDecode_exact_iff_equiv :
    fiberDecode_exact_iff_wen_stmt.{u, v} ↔ fiberDecode_exact_iff_becoming_stmt.{u, v} := by
  have helper : ∀ (S : Type u) (Q : Type v) (q : S → Q) (P : S → Prop),
      (∀ s, DAnd (DaoliKernelExport.fiberDecode.{u, v} S Q q P (q s) → P s)
                 (P s → DaoliKernelExport.fiberDecode.{u, v} S Q q P (q s))) ↔
      (∀ s, Becoming.Kernel.Modal.fiberDecode q P (q s) ↔ P s) := by
    intro S Q q P
    constructor
    · intro h s
      have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h s)
      exact ⟨fun hd => h1 ((fiberDecode_iff q P (q s)).mpr hd),
             fun hp => (fiberDecode_iff q P (q s)).mp (h2 hp)⟩
    · intro h s
      have ⟨h1, h2⟩ := h s
      exact (dand_iff_and _ _).mpr
        ⟨fun hd => h1 ((fiberDecode_iff q P (q s)).mp hd),
         fun hp => (fiberDecode_iff q P (q s)).mpr (h2 hp)⟩
  constructor
  · intro h S Q q P
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S Q q P)
    exact ⟨fun ha s t hq => h1 ((helper S Q q P).mpr ha) s t ((deq_iff_eq _ _).mpr hq),
           fun hb => (helper S Q q P).mp (h2 fun s t hq => hb s t ((deq_iff_eq _ _).mp hq))⟩
  · intro h S Q q P
    have ⟨h1, h2⟩ := h S Q q P
    exact (dand_iff_and _ _).mpr
      ⟨fun ha s t hq => h1 ((helper S Q q P).mp ha) s t ((deq_iff_eq _ _).mp hq),
       fun hb => (helper S Q q P).mpr (h2 fun s t hq => hb s t ((deq_iff_eq _ _).mpr hq))⟩

def exactSummary_iff_fibers_wen_stmt : Prop :=
  ∀ (C : Type u) (S : Type v) (Q : Type w) (live : C → S → Prop) (q : S → Q),
    DAnd (DaoliKernelExport.ExactSummary.{u, v, w} C S Q live q →
            ∀ s t, DEq.{(w + 1)} Q (q s) (q t) → DaoliKernelExport.ContextEq.{u, v} C S live s t)
         ((∀ s t, DEq.{(w + 1)} Q (q s) (q t) → DaoliKernelExport.ContextEq.{u, v} C S live s t) →
            DaoliKernelExport.ExactSummary.{u, v, w} C S Q live q)

def exactSummary_iff_fibers_becoming_stmt : Prop :=
  ∀ (C : Type u) (S : Type v) (Q : Type w) (live : C → S → Prop) (q : S → Q),
    Becoming.Kernel.Modal.ExactSummary live q ↔
    ∀ s t, q s = q t → Becoming.Kernel.Modal.ContextEq live s t

theorem exactSummary_iff_fibers_wen_witness : exactSummary_iff_fibers_wen_stmt.{u, v, w} :=
  @DaoliKernelExport.exactSummary_iff_fibers.{u, v, w}
theorem exactSummary_iff_fibers_becoming_witness : exactSummary_iff_fibers_becoming_stmt.{u, v, w} :=
  @Becoming.Kernel.Modal.exactSummary_iff_fibers.{u, v, w}
theorem exactSummary_iff_fibers_equiv :
    exactSummary_iff_fibers_wen_stmt.{u, v, w} ↔ exactSummary_iff_fibers_becoming_stmt.{u, v, w} := by
  constructor
  · intro h C S Q live q
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h C S Q live q)
    exact ⟨fun hs s t hq => (contextEq_iff live s t).mp
             (h1 ((exactSummary_iff live q).mpr hs) s t ((deq_iff_eq _ _).mpr hq)),
           fun hf => (exactSummary_iff live q).mp
             (h2 fun s t hq => (contextEq_iff live s t).mpr (hf s t ((deq_iff_eq _ _).mp hq)))⟩
  · intro h C S Q live q
    have ⟨h1, h2⟩ := h C S Q live q
    exact (dand_iff_and _ _).mpr
      ⟨fun hs s t hq => (contextEq_iff live s t).mpr
         (h1 ((exactSummary_iff live q).mp hs) s t ((deq_iff_eq _ _).mp hq)),
       fun hf => (exactSummary_iff live q).mpr
         (h2 fun s t hq => (contextEq_iff live s t).mp (hf s t ((deq_iff_eq _ _).mpr hq)))⟩

def exactSummary_iff_closed_fibers_wen_stmt : Prop :=
  ∀ (C : Type u) (S : Type v) (Q : Type w) (live : C → S → Prop) (q : S → Q),
    DAnd (DaoliKernelExport.ExactSummary.{u, v, w} C S Q live q →
            ∀ c, DaoliKernelExport.Closed.{v} S (fun s t => DEq.{(w + 1)} Q (q s) (q t)) (live c))
         ((∀ c, DaoliKernelExport.Closed.{v} S (fun s t => DEq.{(w + 1)} Q (q s) (q t)) (live c)) →
            DaoliKernelExport.ExactSummary.{u, v, w} C S Q live q)

def exactSummary_iff_closed_fibers_becoming_stmt : Prop :=
  ∀ (C : Type u) (S : Type v) (Q : Type w) (live : C → S → Prop) (q : S → Q),
    Becoming.Kernel.Modal.ExactSummary live q ↔
    ∀ c, Becoming.Kernel.Modal.Closed (fun s t => q s = q t) (live c)

theorem exactSummary_iff_closed_fibers_wen_witness :
    exactSummary_iff_closed_fibers_wen_stmt.{u, v, w} :=
  @DaoliKernelExport.exactSummary_iff_closed_fibers.{u, v, w}
theorem exactSummary_iff_closed_fibers_becoming_witness :
    exactSummary_iff_closed_fibers_becoming_stmt.{u, v, w} :=
  @Becoming.Kernel.Modal.exactSummary_iff_closed_fibers.{u, v, w}
theorem exactSummary_iff_closed_fibers_equiv :
    exactSummary_iff_closed_fibers_wen_stmt.{u, v, w} ↔
    exactSummary_iff_closed_fibers_becoming_stmt.{u, v, w} := by
  constructor
  · intro h C S Q live q
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h C S Q live q)
    exact ⟨fun hs c s hs' t hq => h1 ((exactSummary_iff live q).mpr hs) c s hs' t ((deq_iff_eq _ _).mpr hq),
           fun hc => (exactSummary_iff live q).mp (h2 fun c s hs' t hq => hc c s hs' t ((deq_iff_eq _ _).mp hq))⟩
  · intro h C S Q live q
    have ⟨h1, h2⟩ := h C S Q live q
    exact (dand_iff_and _ _).mpr
      ⟨fun hs c s hs' t hq => h1 ((exactSummary_iff live q).mp hs) c s hs' t ((deq_iff_eq _ _).mp hq),
       fun hc => (exactSummary_iff live q).mpr (h2 fun c s hs' t hq => hc c s hs' t ((deq_iff_eq _ _).mpr hq))⟩

-- Section 3: General Parameter Firewall (6/12)

def paramIndep_iff_closed_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DAnd (DaoliKernelExport.ParamIndep.{u, v} D V law →
            DaoliKernelExport.Closed.{(max u v)} (DaoliKernelExport.Prod.{u, v} D V)
              (fun p q => DEq.{(u + 1)} D (DaoliKernelExport.Prod.fst.{u, v} D V p)
                                          (DaoliKernelExport.Prod.fst.{u, v} D V q))
              (fun p => law (DaoliKernelExport.Prod.fst.{u, v} D V p)
                            (DaoliKernelExport.Prod.snd.{u, v} D V p)))
         (DaoliKernelExport.Closed.{(max u v)} (DaoliKernelExport.Prod.{u, v} D V)
            (fun p q => DEq.{(u + 1)} D (DaoliKernelExport.Prod.fst.{u, v} D V p)
                                        (DaoliKernelExport.Prod.fst.{u, v} D V q))
            (fun p => law (DaoliKernelExport.Prod.fst.{u, v} D V p)
                          (DaoliKernelExport.Prod.snd.{u, v} D V p)) →
          DaoliKernelExport.ParamIndep.{u, v} D V law)

def paramIndep_iff_closed_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.Kernel.Modal.ParamIndep law ↔
    Becoming.Kernel.Modal.Closed (fun (p q : D × V) => p.1 = q.1) (fun p => law p.1 p.2)

theorem paramIndep_iff_closed_wen_witness : paramIndep_iff_closed_wen_stmt.{u, v} :=
  @DaoliKernelExport.paramIndep_iff_closed.{u, v}
theorem paramIndep_iff_closed_becoming_witness : paramIndep_iff_closed_becoming_stmt.{u, v} :=
  @Becoming.Kernel.Modal.paramIndep_iff_closed.{u, v}
theorem paramIndep_iff_closed_equiv :
    paramIndep_iff_closed_wen_stmt.{u, v} ↔ paramIndep_iff_closed_becoming_stmt.{u, v} := by
  have helper : ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
      DaoliKernelExport.Closed.{(max u v)} (DaoliKernelExport.Prod.{u, v} D V)
        (fun p q => DEq.{(u + 1)} D (DaoliKernelExport.Prod.fst.{u, v} D V p)
                                    (DaoliKernelExport.Prod.fst.{u, v} D V q))
        (fun p => law (DaoliKernelExport.Prod.fst.{u, v} D V p)
                      (DaoliKernelExport.Prod.snd.{u, v} D V p)) ↔
      Becoming.Kernel.Modal.Closed (fun (p q : D × V) => p.1 = q.1) (fun p => law p.1 p.2) := by
    intro D V law
    constructor
    · intro h p hp q hEq
      exact h (leanToProd p) hp (leanToProd q) ((deq_iff_eq _ _).mpr hEq)
    · intro h p hp q hEq
      exact h (prodToLean p) hp (prodToLean q) ((deq_iff_eq _ _).mp hEq)
  constructor
  · intro h D V law
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h D V law)
    exact ⟨fun hi => (helper D V law).mp (h1 hi),
           fun hc => h2 ((helper D V law).mpr hc)⟩
  · intro h D V law
    have ⟨h1, h2⟩ := h D V law
    exact (dand_iff_and _ _).mpr
      ⟨fun hi => (helper D V law).mpr (h1 hi),
       fun hc => h2 ((helper D V law).mp hc)⟩

def paramIndep_of_dynamics_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → Prop),
    DaoliKernelExport.ParamIndep.{u, v} D V (fun d (_ : V) => law d)

def paramIndep_of_dynamics_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → Prop),
    Becoming.Kernel.Modal.ParamIndep (fun d (_ : V) => law d)

theorem paramIndep_of_dynamics_wen_witness : paramIndep_of_dynamics_wen_stmt.{u, v} :=
  @DaoliKernelExport.paramIndep_of_dynamics.{u, v}
theorem paramIndep_of_dynamics_becoming_witness : paramIndep_of_dynamics_becoming_stmt.{u, v} :=
  @Becoming.Kernel.Modal.paramIndep_of_dynamics.{u, v}
theorem paramIndep_of_dynamics_equiv :
    paramIndep_of_dynamics_wen_stmt.{u, v} ↔ paramIndep_of_dynamics_becoming_stmt.{u, v} := Iff.rfl

def ParamIndep_not_entails_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.ParamIndep.{u, v} D V law → ∀ (Target : V → Prop),
      (∀ d a, law d a → Target a) → ∀ a0, (Target a0 → DFalse) → ∀ d a, law d a → DFalse

def ParamIndep_not_entails_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.Kernel.Modal.ParamIndep law → ∀ (Target : V → Prop),
      (∀ d a, law d a → Target a) → ∀ a0, ¬ Target a0 → ∀ d a, ¬ law d a

theorem ParamIndep_not_entails_wen_witness : ParamIndep_not_entails_wen_stmt.{u, v} :=
  @DaoliKernelExport.ParamIndep.not_entails.{u, v}
theorem ParamIndep_not_entails_becoming_witness : ParamIndep_not_entails_becoming_stmt.{u, v} :=
  fun D V law ind Target entails a0 fails d a =>
    @Becoming.Kernel.Modal.ParamIndep.not_entails.{u, v} D V law ind Target entails a0 fails d a
theorem ParamIndep_not_entails_equiv :
    ParamIndep_not_entails_wen_stmt.{u, v} ↔ ParamIndep_not_entails_becoming_stmt.{u, v} :=
  ⟨fun h D V law ind Target entails a0 fails d a =>
     (dnot_iff_not _).mp (h D V law ind Target entails a0 ((dnot_iff_not _).mpr fails) d a),
   fun h D V law ind Target entails a0 fails d a =>
     (dnot_iff_not _).mpr (h D V law ind Target entails a0 ((dnot_iff_not _).mp fails) d a)⟩

def ParamIndep_cannot_entail_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.ParamIndep.{u, v} D V law → ∀ (Target : V → Prop) (d : D) (a : V),
      law d a → ∀ a0, (Target a0 → DFalse) → (∀ d' a', law d' a' → Target a') → DFalse

def ParamIndep_cannot_entail_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.Kernel.Modal.ParamIndep law → ∀ (Target : V → Prop) (d : D) (a : V),
      law d a → ∀ a0, ¬ Target a0 → ¬ (∀ d' a', law d' a' → Target a')

theorem ParamIndep_cannot_entail_wen_witness : ParamIndep_cannot_entail_wen_stmt.{u, v} :=
  @DaoliKernelExport.ParamIndep.cannot_entail.{u, v}
theorem ParamIndep_cannot_entail_becoming_witness : ParamIndep_cannot_entail_becoming_stmt.{u, v} :=
  fun D V law ind Target d a holds a0 fails =>
    @Becoming.Kernel.Modal.ParamIndep.cannot_entail.{u, v} D V law ind Target d a holds a0 fails
theorem ParamIndep_cannot_entail_equiv :
    ParamIndep_cannot_entail_wen_stmt.{u, v} ↔ ParamIndep_cannot_entail_becoming_stmt.{u, v} :=
  ⟨fun h D V law ind Target d a holds a0 fails =>
     (dnot_iff_not _).mp (h D V law ind Target d a holds a0 ((dnot_iff_not _).mpr fails)),
   fun h D V law ind Target d a holds a0 fails =>
     (dnot_iff_not _).mpr (h D V law ind Target d a holds a0 ((dnot_iff_not _).mp fails))⟩

def ParamIndep_entails_iff_universal_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.ParamIndep.{u, v} D V law → ∀ (Target : V → Prop) (d : D) (a : V),
      law d a → DAnd ((∀ d' a', law d' a' → Target a') → ∀ a', Target a')
                     ((∀ a', Target a') → ∀ d' a', law d' a' → Target a')

def ParamIndep_entails_iff_universal_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.Kernel.Modal.ParamIndep law → ∀ (Target : V → Prop) (d : D) (a : V),
      law d a → ((∀ d' a', law d' a' → Target a') ↔ ∀ a', Target a')

theorem ParamIndep_entails_iff_universal_wen_witness :
    ParamIndep_entails_iff_universal_wen_stmt.{u, v} :=
  @DaoliKernelExport.ParamIndep.entails_iff_universal.{u, v}
theorem ParamIndep_entails_iff_universal_becoming_witness :
    ParamIndep_entails_iff_universal_becoming_stmt.{u, v} :=
  fun D V law ind Target d a holds =>
    @Becoming.Kernel.Modal.ParamIndep.entails_iff_universal.{u, v} D V law ind Target d a holds
theorem ParamIndep_entails_iff_universal_equiv :
    ParamIndep_entails_iff_universal_wen_stmt.{u, v} ↔
    ParamIndep_entails_iff_universal_becoming_stmt.{u, v} :=
  ⟨fun h D V law ind Target d a holds => dand_to_iff (h D V law ind Target d a holds),
   fun h D V law ind Target d a holds => iff_to_dand (h D V law ind Target d a holds)⟩

def ParamIndep_implies_target_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    DaoliKernelExport.ParamIndep.{u, v} D V help → ∀ (Target premise : V → Prop) (d : D),
      (∀ a, premise a → help d a → Target a) → ∀ a0, help d a0 → ∀ a, premise a → Target a

def ParamIndep_implies_target_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    Becoming.Kernel.Modal.ParamIndep help → ∀ (Target premise : V → Prop) (d : D),
      (∀ a, premise a → help d a → Target a) → ∀ a0, help d a0 → ∀ a, premise a → Target a

theorem ParamIndep_implies_target_wen_witness : ParamIndep_implies_target_wen_stmt.{u, v} :=
  @DaoliKernelExport.ParamIndep.implies_target.{u, v}
theorem ParamIndep_implies_target_becoming_witness : ParamIndep_implies_target_becoming_stmt.{u, v} :=
  fun D V help ind Target premise d entails a0 holds a given =>
    @Becoming.Kernel.Modal.ParamIndep.implies_target.{u, v} D V help ind Target premise d entails a0 holds a given
theorem ParamIndep_implies_target_equiv :
    ParamIndep_implies_target_wen_stmt.{u, v} ↔ ParamIndep_implies_target_becoming_stmt.{u, v} :=
  Iff.rfl

-- Section 4: Gfp & Step Viability (13/14)

def gfp_greatest_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)) (K : S → Prop),
    DaoliKernelExport.PostFixed.{u} S F K → ∀ z, K z → DaoliKernelExport.Gfp.{u} S F z

def gfp_greatest_becoming_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)) (K : S → Prop),
    Becoming.Kernel.Modal.PostFixed F K → ∀ z, K z → Becoming.Kernel.Modal.Gfp F z

theorem gfp_greatest_wen_witness : gfp_greatest_wen_stmt.{u} := @DaoliKernelExport.gfp_greatest.{u}
theorem gfp_greatest_becoming_witness : gfp_greatest_becoming_stmt.{u} :=
  fun S F K hP => @Becoming.Kernel.Modal.gfp_greatest.{u} S F K hP
theorem gfp_greatest_equiv : gfp_greatest_wen_stmt.{u} ↔ gfp_greatest_becoming_stmt.{u} :=
  ⟨fun h S F K hP z hz => (gfp_iff F z).mp (h S F K hP z hz),
   fun h S F K hP z hz => (gfp_iff F z).mpr (h S F K hP z hz)⟩

def gfp_postfixed_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)),
    DaoliKernelExport.MonotoneOp.{u} S F → DaoliKernelExport.PostFixed.{u} S F (DaoliKernelExport.Gfp.{u} S F)

def gfp_postfixed_becoming_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)),
    Becoming.Kernel.Modal.MonotoneOp F → Becoming.Kernel.Modal.PostFixed F (Becoming.Kernel.Modal.Gfp F)

theorem gfp_postfixed_wen_witness : gfp_postfixed_wen_stmt.{u} := @DaoliKernelExport.gfp_postfixed.{u}
theorem gfp_postfixed_becoming_witness : gfp_postfixed_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.gfp_postfixed.{u}
theorem gfp_postfixed_equiv : gfp_postfixed_wen_stmt.{u} ↔ gfp_postfixed_becoming_stmt.{u} :=
  ⟨fun h S F hM z hz => hM _ _ (fun y hy => (gfp_iff F y).mp hy) z
     (h S F hM z ((gfp_iff F z).mpr hz)),
   fun h S F hM z hz => hM _ _ (fun y hy => (gfp_iff F y).mpr hy) z
     (h S F hM z ((gfp_iff F z).mp hz))⟩

def gfp_prefixed_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)),
    DaoliKernelExport.MonotoneOp.{u} S F → ∀ z, F (DaoliKernelExport.Gfp.{u} S F) z → DaoliKernelExport.Gfp.{u} S F z

def gfp_prefixed_becoming_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)),
    Becoming.Kernel.Modal.MonotoneOp F → ∀ z, F (Becoming.Kernel.Modal.Gfp F) z → Becoming.Kernel.Modal.Gfp F z

theorem gfp_prefixed_wen_witness : gfp_prefixed_wen_stmt.{u} := @DaoliKernelExport.gfp_prefixed.{u}
theorem gfp_prefixed_becoming_witness : gfp_prefixed_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.gfp_prefixed.{u}
theorem gfp_prefixed_equiv : gfp_prefixed_wen_stmt.{u} ↔ gfp_prefixed_becoming_stmt.{u} :=
  ⟨fun h S F hM z hz => (gfp_iff F z).mp (h S F hM z (hM _ _ (fun y hy => (gfp_iff F y).mpr hy) z hz)),
   fun h S F hM z hz => (gfp_iff F z).mpr (h S F hM z (hM _ _ (fun y hy => (gfp_iff F y).mp hy) z hz))⟩

def gfp_fixed_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)),
    DaoliKernelExport.MonotoneOp.{u} S F →
    ∀ z, DAnd (DaoliKernelExport.Gfp.{u} S F z → F (DaoliKernelExport.Gfp.{u} S F) z)
              (F (DaoliKernelExport.Gfp.{u} S F) z → DaoliKernelExport.Gfp.{u} S F z)

def gfp_fixed_becoming_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)),
    Becoming.Kernel.Modal.MonotoneOp F →
    ∀ z, Becoming.Kernel.Modal.Gfp F z ↔ F (Becoming.Kernel.Modal.Gfp F) z

theorem gfp_fixed_wen_witness : gfp_fixed_wen_stmt.{u} := @DaoliKernelExport.gfp_fixed.{u}
theorem gfp_fixed_becoming_witness : gfp_fixed_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.gfp_fixed.{u}
theorem gfp_fixed_equiv : gfp_fixed_wen_stmt.{u} ↔ gfp_fixed_becoming_stmt.{u} :=
  ⟨fun h S F hM z =>
     let ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S F hM z)
     ⟨fun hg => hM _ _ (fun y hy => (gfp_iff F y).mp hy) z (h1 ((gfp_iff F z).mpr hg)),
      fun hf => (gfp_iff F z).mp (h2 (hM _ _ (fun y hy => (gfp_iff F y).mpr hy) z hf))⟩,
   fun h S F hM z =>
     let ⟨h1, h2⟩ := h S F hM z
     (dand_iff_and _ _).mpr
       ⟨fun hg => hM _ _ (fun y hy => (gfp_iff F y).mpr hy) z (h1 ((gfp_iff F z).mp hg)),
        fun hf => (gfp_iff F z).mpr (h2 (hM _ _ (fun y hy => (gfp_iff F y).mp hy) z hf))⟩⟩

def gfp_mono_wen_stmt : Prop :=
  ∀ (S : Type u) (F G : (S → Prop) → (S → Prop)),
    (∀ P z, F P z → G P z) → ∀ z, DaoliKernelExport.Gfp.{u} S F z → DaoliKernelExport.Gfp.{u} S G z

def gfp_mono_becoming_stmt : Prop :=
  ∀ (S : Type u) (F G : (S → Prop) → (S → Prop)),
    (∀ P z, F P z → G P z) → ∀ z, Becoming.Kernel.Modal.Gfp F z → Becoming.Kernel.Modal.Gfp G z

theorem gfp_mono_wen_witness : gfp_mono_wen_stmt.{u} := @DaoliKernelExport.gfp_mono.{u}
theorem gfp_mono_becoming_witness : gfp_mono_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.gfp_mono.{u}
theorem gfp_mono_equiv : gfp_mono_wen_stmt.{u} ↔ gfp_mono_becoming_stmt.{u} :=
  ⟨fun h S F G hLe z hz => (gfp_iff G z).mp (h S F G hLe z ((gfp_iff F z).mpr hz)),
   fun h S F G hLe z hz => (gfp_iff G z).mpr (h S F G hLe z ((gfp_iff F z).mp hz))⟩

def guardBoxOp_mono_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (guard : S → Prop),
    DaoliKernelExport.MonotoneOp.{u} S (DaoliKernelExport.guardBoxOp.{u} S R guard)

def guardBoxOp_mono_becoming_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (guard : S → Prop),
    Becoming.Kernel.Modal.MonotoneOp (Becoming.Kernel.Modal.guardBoxOp R guard)

theorem guardBoxOp_mono_wen_witness : guardBoxOp_mono_wen_stmt.{u} :=
  @DaoliKernelExport.guardBoxOp_mono.{u}
theorem guardBoxOp_mono_becoming_witness : guardBoxOp_mono_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.guardBoxOp_mono.{u}
theorem guardBoxOp_mono_equiv :
    guardBoxOp_mono_wen_stmt.{u} ↔ guardBoxOp_mono_becoming_stmt.{u} :=
  ⟨fun h S R guard P Q hSub z hz =>
     (guardBoxOp_iff R guard Q z).mp (h S R guard P Q hSub z ((guardBoxOp_iff R guard P z).mpr hz)),
   fun h S R guard P Q hSub z hz =>
     (guardBoxOp_iff R guard Q z).mpr (h S R guard P Q hSub z ((guardBoxOp_iff R guard P z).mp hz))⟩

def postFixed_guardBoxOp_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (guard K : S → Prop),
    DAnd (DaoliKernelExport.PostFixed.{u} S (DaoliKernelExport.guardBoxOp.{u} S R guard) K →
            DAnd (∀ z, K z → guard z) (DaoliKernelExport.Closed.{u} S R K))
         (DAnd (∀ z, K z → guard z) (DaoliKernelExport.Closed.{u} S R K) →
            DaoliKernelExport.PostFixed.{u} S (DaoliKernelExport.guardBoxOp.{u} S R guard) K)

def postFixed_guardBoxOp_iff_becoming_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (guard K : S → Prop),
    Becoming.Kernel.Modal.PostFixed (Becoming.Kernel.Modal.guardBoxOp R guard) K ↔
    (∀ z, K z → guard z) ∧ Becoming.Kernel.Modal.Closed R K

theorem postFixed_guardBoxOp_iff_wen_witness : postFixed_guardBoxOp_iff_wen_stmt.{u} :=
  @DaoliKernelExport.postFixed_guardBoxOp_iff.{u}
theorem postFixed_guardBoxOp_iff_becoming_witness : postFixed_guardBoxOp_iff_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.postFixed_guardBoxOp_iff.{u}
theorem postFixed_guardBoxOp_iff_equiv :
    postFixed_guardBoxOp_iff_wen_stmt.{u} ↔ postFixed_guardBoxOp_iff_becoming_stmt.{u} := by
  constructor
  · intro h S R guard K
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S R guard K)
    exact ⟨fun hp => (dand_iff_and _ _).mp (h1 ((postFixed_congr (guardBoxOp_iff R guard) K).mpr hp)),
           fun hb => (postFixed_congr (guardBoxOp_iff R guard) K).mp (h2 ((dand_iff_and _ _).mpr hb))⟩
  · intro h S R guard K
    have ⟨h1, h2⟩ := h S R guard K
    exact (dand_iff_and _ _).mpr
      ⟨fun hp => (dand_iff_and _ _).mpr (h1 ((postFixed_congr (guardBoxOp_iff R guard) K).mp hp)),
       fun hb => (postFixed_congr (guardBoxOp_iff R guard) K).mpr (h2 ((dand_iff_and _ _).mp hb))⟩

def soundFor_iff_postFixed_wen_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (S T : U → Prop),
    DAnd (DaoliKernelExport.SoundFor.{u} U Agree S T →
            DaoliKernelExport.PostFixed.{u} U (DaoliKernelExport.guardBoxOp.{u} U Agree T) S)
         (DaoliKernelExport.PostFixed.{u} U (DaoliKernelExport.guardBoxOp.{u} U Agree T) S →
            DaoliKernelExport.SoundFor.{u} U Agree S T)

def soundFor_iff_postFixed_becoming_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (S T : U → Prop),
    Becoming.Kernel.Modal.SoundFor Agree S T ↔
    Becoming.Kernel.Modal.PostFixed (Becoming.Kernel.Modal.guardBoxOp Agree T) S

theorem soundFor_iff_postFixed_wen_witness : soundFor_iff_postFixed_wen_stmt.{u} :=
  @DaoliKernelExport.soundFor_iff_postFixed.{u}
theorem soundFor_iff_postFixed_becoming_witness : soundFor_iff_postFixed_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.soundFor_iff_postFixed.{u}
theorem soundFor_iff_postFixed_equiv :
    soundFor_iff_postFixed_wen_stmt.{u} ↔ soundFor_iff_postFixed_becoming_stmt.{u} := by
  constructor
  · intro h U Agree S T
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h U Agree S T)
    exact ⟨fun hs => (postFixed_congr (guardBoxOp_iff Agree T) S).mp (h1 ((soundFor_iff Agree S T).mpr hs)),
           fun hp => (soundFor_iff Agree S T).mp (h2 ((postFixed_congr (guardBoxOp_iff Agree T) S).mpr hp))⟩
  · intro h U Agree S T
    have ⟨h1, h2⟩ := h U Agree S T
    exact (dand_iff_and _ _).mpr
      ⟨fun hs => (postFixed_congr (guardBoxOp_iff Agree T) S).mpr (h1 ((soundFor_iff Agree S T).mp hs)),
       fun hp => (soundFor_iff Agree S T).mpr (h2 ((postFixed_congr (guardBoxOp_iff Agree T) S).mp hp))⟩

def SoundFor_within_best_wen_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (S T : U → Prop),
    DaoliKernelExport.SoundFor.{u} U Agree S T → ∀ z, S z → DaoliKernelExport.BestSound.{u} U Agree T z

def SoundFor_within_best_becoming_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (S T : U → Prop),
    Becoming.Kernel.Modal.SoundFor Agree S T → ∀ z, S z → Becoming.Kernel.Modal.BestSound Agree T z

theorem SoundFor_within_best_wen_witness : SoundFor_within_best_wen_stmt.{u} :=
  @DaoliKernelExport.SoundFor.within_best.{u}
theorem SoundFor_within_best_becoming_witness : SoundFor_within_best_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.SoundFor.within_best.{u}
theorem SoundFor_within_best_equiv :
    SoundFor_within_best_wen_stmt.{u} ↔ SoundFor_within_best_becoming_stmt.{u} :=
  ⟨fun h U Agree S T hs z hz =>
     (bestSound_iff Agree T z).mp (h U Agree S T ((soundFor_iff Agree S T).mpr hs) z hz),
   fun h U Agree S T hs z hz =>
     (bestSound_iff Agree T z).mpr (h U Agree S T ((soundFor_iff Agree S T).mp hs) z hz)⟩

def best_soundFor_wen_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (T : U → Prop),
    DaoliKernelExport.SoundFor.{u} U Agree (DaoliKernelExport.BestSound.{u} U Agree T) T

def best_soundFor_becoming_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (T : U → Prop),
    Becoming.Kernel.Modal.SoundFor Agree (Becoming.Kernel.Modal.BestSound Agree T) T

theorem best_soundFor_wen_witness : best_soundFor_wen_stmt.{u} := @DaoliKernelExport.best_soundFor.{u}
theorem best_soundFor_becoming_witness : best_soundFor_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.best_soundFor.{u}
theorem best_soundFor_equiv : best_soundFor_wen_stmt.{u} ↔ best_soundFor_becoming_stmt.{u} := by
  constructor
  · intro h U Agree T
    have ⟨hCl, hSub⟩ := (soundFor_iff Agree _ T).mp (h U Agree T)
    exact ⟨fun z hz y hy => (bestSound_iff Agree T y).mp
             (hCl z ((bestSound_iff Agree T z).mpr hz) y hy),
           fun z hz => hSub z ((bestSound_iff Agree T z).mpr hz)⟩
  · intro h U Agree T
    have ⟨hCl, hSub⟩ := h U Agree T
    exact (soundFor_iff Agree _ T).mpr
      ⟨fun z hz y hy => (bestSound_iff Agree T y).mpr
         (hCl z ((bestSound_iff Agree T z).mp hz) y hy),
       fun z hz => hSub z ((bestSound_iff Agree T z).mp hz)⟩

def SoundFor_refuses_blurred_wen_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (S T : U → Prop),
    DaoliKernelExport.SoundFor.{u} U Agree S T →
    ∀ u1 u2, Agree u1 u2 → (T u2 → DFalse) → S u1 → DFalse

def SoundFor_refuses_blurred_becoming_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (S T : U → Prop),
    Becoming.Kernel.Modal.SoundFor Agree S T →
    ∀ u1 u2, Agree u1 u2 → ¬ T u2 → ¬ S u1

theorem SoundFor_refuses_blurred_wen_witness : SoundFor_refuses_blurred_wen_stmt.{u} :=
  @DaoliKernelExport.SoundFor.refuses_blurred.{u}
theorem SoundFor_refuses_blurred_becoming_witness : SoundFor_refuses_blurred_becoming_stmt.{u} :=
  fun U Agree S T hs u1 u2 hA hNo =>
    @Becoming.Kernel.Modal.SoundFor.refuses_blurred.{u} U Agree S T hs u1 u2 hA hNo
theorem SoundFor_refuses_blurred_equiv :
    SoundFor_refuses_blurred_wen_stmt.{u} ↔ SoundFor_refuses_blurred_becoming_stmt.{u} :=
  ⟨fun h U Agree S T hs u1 u2 hA hNo =>
     (dnot_iff_not _).mp (h U Agree S T ((soundFor_iff Agree S T).mpr hs) u1 u2 hA ((dnot_iff_not _).mpr hNo)),
   fun h U Agree S T hs u1 u2 hA hNo =>
     (dnot_iff_not _).mpr (h U Agree S T ((soundFor_iff Agree S T).mp hs) u1 u2 hA ((dnot_iff_not _).mp hNo))⟩

def postFixed_trace_preserved_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard K : S → Prop),
    DaoliKernelExport.PostFixed.{u} S (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) guard) K →
    ∀ (s t : S) (as : DaoliKernelExport.List.{v} A),
      DaoliKernelExport.Trace.{u, v} S A P s as t → K s → K t

def postFixed_trace_preserved_becoming_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : Generative.Process S A) (guard K : S → Prop),
    Becoming.Kernel.Modal.PostFixed (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) K →
    ∀ (s t : S) (as : _root_.List A), Generative.Trace P s as t → K s → K t

theorem postFixed_trace_preserved_wen_witness : postFixed_trace_preserved_wen_stmt.{u, v} :=
  @DaoliKernelExport.postFixed_trace_preserved.{u, v}
theorem postFixed_trace_preserved_becoming_witness :
    postFixed_trace_preserved_becoming_stmt.{u, v} :=
  fun S A P guard K hPost s t as hTr =>
    @Becoming.Kernel.Modal.postFixed_trace_preserved.{u, v} S A P guard K hPost s t as hTr
theorem postFixed_trace_preserved_equiv :
    postFixed_trace_preserved_wen_stmt.{u, v} ↔ postFixed_trace_preserved_becoming_stmt.{u, v} := by
  have pfBridge : ∀ {S : Type u} {A : Type v} (P : Generative.Process S A) (guard K : S → Prop),
      DaoliKernelExport.PostFixed.{u} S
        (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A (leanToProc P)) guard) K ↔
      Becoming.Kernel.Modal.PostFixed
        (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) K := by
    intro S A P guard K
    constructor
    · intro h z hz
      have ⟨hg, hb⟩ := (dand_iff_and _ _).mp (h z hz)
      exact ⟨hg, fun y hy => hb y ((procStepRel_iff P z y).mpr hy)⟩
    · intro h z hz
      have ⟨hg, hb⟩ := h z hz
      exact (dand_iff_and _ _).mpr ⟨hg, fun y hy => hb y ((procStepRel_iff P z y).mp hy)⟩
  constructor
  · intro h S A P guard K hPost s t as hTr hs
    exact h S A (leanToProc P) guard K ((pfBridge P guard K).mpr hPost) s t (leanToList as) (dtrace_of_trace hTr) hs
  · intro h S A P
    cases P with
    | mk stepFn =>
      intro guard K hPost s t as hTr hs
      exact h S A ⟨stepFn⟩ guard K ((pfBridge ⟨stepFn⟩ guard K).mp hPost) s t (listToLean as) (trace_of_dtrace hTr) hs

def gfp_step_viability_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop) (s : S),
    DAnd (DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) guard) s →
            ∀ t, DaoliKernelExport.Exists.{v + 1} (DaoliKernelExport.List.{v} A)
                   (fun as => DaoliKernelExport.Trace.{u, v} S A P s as t) → guard t)
         ((∀ t, DaoliKernelExport.Exists.{v + 1} (DaoliKernelExport.List.{v} A)
                  (fun as => DaoliKernelExport.Trace.{u, v} S A P s as t) → guard t) →
            DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) guard) s)

def gfp_step_viability_becoming_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : Generative.Process S A) (guard : S → Prop) (s : S),
    Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) s ↔
    ∀ t, (∃ as, Generative.Trace P s as t) → guard t

theorem gfp_step_viability_wen_witness : gfp_step_viability_wen_stmt.{u, v} :=
  @DaoliKernelExport.gfp_step_viability.{u, v}
theorem gfp_step_viability_becoming_witness : gfp_step_viability_becoming_stmt.{u, v} :=
  fun S A P guard s => @Becoming.Kernel.Modal.gfp_step_viability.{u, v} S A P guard s
theorem gfp_step_viability_equiv :
    gfp_step_viability_wen_stmt.{u, v} ↔ gfp_step_viability_becoming_stmt.{u, v} := by
  have gfpBridge : ∀ {S : Type u} {A : Type v} (P : Generative.Process S A) (guard : S → Prop) (s : S),
      DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A (leanToProc P)) guard) s ↔
      Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) s := by
    intro S A P guard s
    refine Iff.trans (gfp_iff _ s) (gfp_congr ?_ s)
    intro K z
    constructor
    · intro h
      have ⟨hg, hb⟩ := (guardBoxOp_iff _ _ _ _).mp h
      exact ⟨hg, fun y hy => hb y ((procStepRel_iff P z y).mpr hy)⟩
    · intro ⟨hg, hb⟩
      exact (guardBoxOp_iff _ _ _ _).mpr ⟨hg, fun y hy => hb y ((procStepRel_iff P z y).mp hy)⟩
  have reachBridge : ∀ {S : Type u} {A : Type v} (P : Generative.Process S A) (s t : S),
      DaoliKernelExport.Exists.{v + 1} (DaoliKernelExport.List.{v} A)
        (fun as => DaoliKernelExport.Trace.{u, v} S A (leanToProc P) s as t) ↔
      ∃ as, Generative.Trace P s as t := by
    intro S A P s t
    constructor
    · intro h
      rcases (dexists_iff_exists _).mp h with ⟨as, hTr⟩
      exact ⟨listToLean as, trace_of_dtrace hTr⟩
    · intro ⟨as, hTr⟩
      exact DaoliKernelExport.Exists.mk (leanToList as) (dtrace_of_trace hTr)
  constructor
  · intro h S A P guard s
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S A (leanToProc P) guard s)
    exact ⟨fun hg t hr => h1 ((gfpBridge P guard s).mpr hg) t ((reachBridge P s t).mpr hr),
           fun hr => (gfpBridge P guard s).mp (h2 fun t hw => hr t ((reachBridge P s t).mp hw))⟩
  · intro h S A P
    cases P with
    | mk stepFn =>
      intro guard s
      have ⟨h1, h2⟩ := h S A ⟨stepFn⟩ guard s
      exact (dand_iff_and _ _).mpr
        ⟨fun hg t hr => h1 ((gfpBridge ⟨stepFn⟩ guard s).mp hg) t ((reachBridge ⟨stepFn⟩ s t).mp hr),
         fun hr => (gfpBridge ⟨stepFn⟩ guard s).mpr (h2 fun t hw => hr t ((reachBridge ⟨stepFn⟩ s t).mpr hw))⟩

-- Section 5: Dual Fixed Point & relClosure Non-recurrence (12/18)

def closed_iff_postFixed_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P : S → Prop),
    DAnd (DaoliKernelExport.Closed.{u} S R P → DaoliKernelExport.PostFixed.{u} S (DaoliKernelExport.Box.{u} S R) P)
         (DaoliKernelExport.PostFixed.{u} S (DaoliKernelExport.Box.{u} S R) P → DaoliKernelExport.Closed.{u} S R P)

def closed_iff_postFixed_becoming_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P : S → Prop),
    Becoming.Kernel.Modal.Closed R P ↔ Becoming.Kernel.Modal.PostFixed (Becoming.Kernel.Modal.Box R) P

theorem closed_iff_postFixed_wen_witness : closed_iff_postFixed_wen_stmt.{u} :=
  @DaoliKernelExport.closed_iff_postFixed.{u}
theorem closed_iff_postFixed_becoming_witness : closed_iff_postFixed_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.closed_iff_postFixed.{u}
theorem closed_iff_postFixed_equiv :
    closed_iff_postFixed_wen_stmt.{u} ↔ closed_iff_postFixed_becoming_stmt.{u} :=
  ⟨fun h S R P => dand_to_iff (h S R P),
   fun h S R P => iff_to_dand (h S R P)⟩

def diamond_mono_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P Q : S → Prop),
    (∀ z, P z → Q z) → ∀ z, DaoliKernelExport.Diamond.{u} S R P z → DaoliKernelExport.Diamond.{u} S R Q z

def diamond_mono_becoming_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P Q : S → Prop),
    (∀ z, P z → Q z) → ∀ z, Becoming.Kernel.Modal.Diamond R P z → Becoming.Kernel.Modal.Diamond R Q z

theorem diamond_mono_wen_witness : diamond_mono_wen_stmt.{u} := @DaoliKernelExport.diamond_mono.{u}
theorem diamond_mono_becoming_witness : diamond_mono_becoming_stmt.{u} :=
  fun S R P Q hSub z hD => @Becoming.Kernel.Modal.diamond_mono.{u} S R P Q hSub z hD
theorem diamond_mono_equiv : diamond_mono_wen_stmt.{u} ↔ diamond_mono_becoming_stmt.{u} :=
  ⟨fun h S R P Q hSub z hD => (diamond_iff R Q z).mp (h S R P Q hSub z ((diamond_iff R P z).mpr hD)),
   fun h S R P Q hSub z hD => (diamond_iff R Q z).mpr (h S R P Q hSub z ((diamond_iff R P z).mp hD))⟩

def box_not_diamond_not_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P : S → Prop) (z : S),
    DaoliKernelExport.Box.{u} S R P z → DaoliKernelExport.Diamond.{u} S R (fun y => P y → DFalse) z → DFalse

def box_not_diamond_not_becoming_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P : S → Prop) (z : S),
    Becoming.Kernel.Modal.Box R P z → ¬ Becoming.Kernel.Modal.Diamond R (fun y => ¬ P y) z

theorem box_not_diamond_not_wen_witness : box_not_diamond_not_wen_stmt.{u} :=
  @DaoliKernelExport.box_not_diamond_not.{u}
theorem box_not_diamond_not_becoming_witness : box_not_diamond_not_becoming_stmt.{u} :=
  fun S R P z hB => @Becoming.Kernel.Modal.box_not_diamond_not.{u} S R P z hB
theorem box_not_diamond_not_equiv :
    box_not_diamond_not_wen_stmt.{u} ↔ box_not_diamond_not_becoming_stmt.{u} := by
  have dBridge : ∀ (S : Type u) (R : S → S → Prop) (P : S → Prop) (z : S),
      DaoliKernelExport.Diamond.{u} S R (fun y => P y → DFalse) z ↔
      Becoming.Kernel.Modal.Diamond R (fun y => ¬ P y) z := by
    intro S R P z
    constructor
    · intro h
      have ⟨y, hr, hn⟩ := (diamond_iff R (fun y => P y → DFalse) z).mp h
      exact ⟨y, hr, (dnot_iff_not _).mp hn⟩
    · intro ⟨y, hr, hn⟩
      exact (diamond_iff R (fun y => P y → DFalse) z).mpr ⟨y, hr, (dnot_iff_not _).mpr hn⟩
  constructor
  · intro h S R P z hB hD
    exact nomatch (h S R P z hB ((dBridge S R P z).mpr hD))
  · intro h S R P z hB hD
    exact False.elim (h S R P z hB ((dBridge S R P z).mp hD))

def lfp_least_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)) (K : S → Prop),
    DaoliKernelExport.PreFixed.{u} S F K → ∀ z, DaoliKernelExport.Lfp.{u} S F z → K z

def lfp_least_becoming_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)) (K : S → Prop),
    Becoming.Kernel.Modal.PreFixed F K → ∀ z, Becoming.Kernel.Modal.Lfp F z → K z

theorem lfp_least_wen_witness : lfp_least_wen_stmt.{u} := @DaoliKernelExport.lfp_least.{u}
theorem lfp_least_becoming_witness : lfp_least_becoming_stmt.{u} :=
  fun S F K hP => @Becoming.Kernel.Modal.lfp_least.{u} S F K hP
theorem lfp_least_equiv : lfp_least_wen_stmt.{u} ↔ lfp_least_becoming_stmt.{u} := Iff.rfl

def lfp_prefixed_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)),
    DaoliKernelExport.MonotoneOp.{u} S F → DaoliKernelExport.PreFixed.{u} S F (DaoliKernelExport.Lfp.{u} S F)

def lfp_prefixed_becoming_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)),
    Becoming.Kernel.Modal.MonotoneOp F → Becoming.Kernel.Modal.PreFixed F (Becoming.Kernel.Modal.Lfp F)

theorem lfp_prefixed_wen_witness : lfp_prefixed_wen_stmt.{u} := @DaoliKernelExport.lfp_prefixed.{u}
theorem lfp_prefixed_becoming_witness : lfp_prefixed_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.lfp_prefixed.{u}
theorem lfp_prefixed_equiv : lfp_prefixed_wen_stmt.{u} ↔ lfp_prefixed_becoming_stmt.{u} := Iff.rfl

def lfp_postfixed_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)),
    DaoliKernelExport.MonotoneOp.{u} S F → ∀ z, DaoliKernelExport.Lfp.{u} S F z → F (DaoliKernelExport.Lfp.{u} S F) z

def lfp_postfixed_becoming_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)),
    Becoming.Kernel.Modal.MonotoneOp F → ∀ z, Becoming.Kernel.Modal.Lfp F z → F (Becoming.Kernel.Modal.Lfp F) z

theorem lfp_postfixed_wen_witness : lfp_postfixed_wen_stmt.{u} := @DaoliKernelExport.lfp_postfixed.{u}
theorem lfp_postfixed_becoming_witness : lfp_postfixed_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.lfp_postfixed.{u}
theorem lfp_postfixed_equiv : lfp_postfixed_wen_stmt.{u} ↔ lfp_postfixed_becoming_stmt.{u} := Iff.rfl

def lfp_fixed_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)),
    DaoliKernelExport.MonotoneOp.{u} S F →
    ∀ z, DAnd (DaoliKernelExport.Lfp.{u} S F z → F (DaoliKernelExport.Lfp.{u} S F) z)
              (F (DaoliKernelExport.Lfp.{u} S F) z → DaoliKernelExport.Lfp.{u} S F z)

def lfp_fixed_becoming_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → (S → Prop)),
    Becoming.Kernel.Modal.MonotoneOp F →
    ∀ z, Becoming.Kernel.Modal.Lfp F z ↔ F (Becoming.Kernel.Modal.Lfp F) z

theorem lfp_fixed_wen_witness : lfp_fixed_wen_stmt.{u} := @DaoliKernelExport.lfp_fixed.{u}
theorem lfp_fixed_becoming_witness : lfp_fixed_becoming_stmt.{u} := @Becoming.Kernel.Modal.lfp_fixed.{u}
theorem lfp_fixed_equiv : lfp_fixed_wen_stmt.{u} ↔ lfp_fixed_becoming_stmt.{u} :=
  ⟨fun h S F hM z => dand_to_iff (h S F hM z),
   fun h S F hM z => iff_to_dand (h S F hM z)⟩

def lfp_box_not_gfp_diamond_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (z : S),
    DaoliKernelExport.Lfp.{u} S (DaoliKernelExport.Box.{u} S R) z →
    DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.Diamond.{u} S R) z → DFalse

def lfp_box_not_gfp_diamond_becoming_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (z : S),
    Becoming.Kernel.Modal.Lfp (Becoming.Kernel.Modal.Box R) z →
    ¬ Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.Diamond R) z

theorem lfp_box_not_gfp_diamond_wen_witness : lfp_box_not_gfp_diamond_wen_stmt.{u} :=
  @DaoliKernelExport.lfp_box_not_gfp_diamond.{u}
theorem lfp_box_not_gfp_diamond_becoming_witness : lfp_box_not_gfp_diamond_becoming_stmt.{u} :=
  fun S R z hL => @Becoming.Kernel.Modal.lfp_box_not_gfp_diamond.{u} S R z hL
theorem lfp_box_not_gfp_diamond_equiv :
    lfp_box_not_gfp_diamond_wen_stmt.{u} ↔ lfp_box_not_gfp_diamond_becoming_stmt.{u} := by
  have gBridge : ∀ (S : Type u) (R : S → S → Prop) (z : S),
      DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.Diamond.{u} S R) z ↔
      Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.Diamond R) z := by
    intro S R z
    exact Iff.trans (gfp_iff _ z) (gfp_congr (fun K y => diamond_iff R K y) z)
  constructor
  · intro h S R z hL hG
    exact DFalse.rec (fun _ => False) (h S R z hL ((gBridge S R z).mpr hG))
  · intro h S R z hL hG
    exact False.elim (h S R z hL ((gBridge S R z).mp hG))

def relClosure_refl_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : S → S → Prop) (z : S), DaoliKernelExport.relClosure.{u} S Q z z

def relClosure_refl_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : S → S → Prop) (z : S), Becoming.Kernel.Modal.relClosure Q z z

theorem relClosure_refl_wen_witness : relClosure_refl_wen_stmt.{u} := @DaoliKernelExport.relClosure_refl.{u}
theorem relClosure_refl_becoming_witness : relClosure_refl_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.relClosure_refl.{u}
theorem relClosure_refl_equiv : relClosure_refl_wen_stmt.{u} ↔ relClosure_refl_becoming_stmt.{u} := Iff.rfl

def relClosure_step_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : S → S → Prop) (a b : S), Q a b → DaoliKernelExport.relClosure.{u} S Q a b

def relClosure_step_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : S → S → Prop) (a b : S), Q a b → Becoming.Kernel.Modal.relClosure Q a b

theorem relClosure_step_wen_witness : relClosure_step_wen_stmt.{u} := @DaoliKernelExport.relClosure_step.{u}
theorem relClosure_step_becoming_witness : relClosure_step_becoming_stmt.{u} :=
  fun S Q a b h => @Becoming.Kernel.Modal.relClosure_step.{u} S Q a b h
theorem relClosure_step_equiv : relClosure_step_wen_stmt.{u} ↔ relClosure_step_becoming_stmt.{u} := Iff.rfl

def relClosure_trans_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : S → S → Prop) (a b c : S),
    DaoliKernelExport.relClosure.{u} S Q a b →
    DaoliKernelExport.relClosure.{u} S Q b c →
    DaoliKernelExport.relClosure.{u} S Q a c

def relClosure_trans_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : S → S → Prop) (a b c : S),
    Becoming.Kernel.Modal.relClosure Q a b →
    Becoming.Kernel.Modal.relClosure Q b c →
    Becoming.Kernel.Modal.relClosure Q a c

theorem relClosure_trans_wen_witness : relClosure_trans_wen_stmt.{u} :=
  @DaoliKernelExport.relClosure_trans.{u}
theorem relClosure_trans_becoming_witness : relClosure_trans_becoming_stmt.{u} :=
  fun S Q a b c h1 h2 => @Becoming.Kernel.Modal.relClosure_trans.{u} S Q a b c h1 h2
theorem relClosure_trans_equiv :
    relClosure_trans_wen_stmt.{u} ↔ relClosure_trans_becoming_stmt.{u} := Iff.rfl

def lfp_box_nonrecurrent_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (g : DNat → S) (T : DNat),
    DaoliKernelExport.Lfp.{u} S (DaoliKernelExport.Box.{u} S R) (g T) →
    (∀ N, DaoliKernelExport.Le T N →
      (DaoliKernelExport.Exists.{1} DNat
        (fun t => DAnd (DaoliKernelExport.Le N t) (R (g N) (g (DNat.succ t)))) → DFalse) → DFalse) →
    DFalse

def lfp_box_nonrecurrent_becoming_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (g : Nat → S) (T : Nat),
    Becoming.Kernel.Modal.Lfp (Becoming.Kernel.Modal.Box R) (g T) →
    ¬ ∀ N, T ≤ N → ¬¬ ∃ t, N ≤ t ∧ R (g N) (g (t + 1))

theorem lfp_box_nonrecurrent_wen_witness : lfp_box_nonrecurrent_wen_stmt.{u} :=
  @DaoliKernelExport.lfp_box_nonrecurrent.{u}
theorem lfp_box_nonrecurrent_becoming_witness : lfp_box_nonrecurrent_becoming_stmt.{u} :=
  fun S R g T hL => @Becoming.Kernel.Modal.lfp_box_nonrecurrent.{u} S R g T hL
theorem lfp_box_nonrecurrent_equiv :
    lfp_box_nonrecurrent_wen_stmt.{u} ↔ lfp_box_nonrecurrent_becoming_stmt.{u} := by
  constructor
  · intro h S R g T hL hRec
    have hT : natOfDn (dnOfNat T) = T := natOfDn_dnOfNat T
    have hL' : DaoliKernelExport.Lfp.{u} S (DaoliKernelExport.Box.{u} S R) (g (natOfDn (dnOfNat T))) := by
      rw [hT]; exact hL
    have raw := h S R (fun dn => g (natOfDn dn)) (dnOfNat T) hL' fun N hTN hNo => by
      have hNatLe : T ≤ natOfDn N := by
        have l := natLe_of_dnatLe hTN
        rw [hT] at l
        exact l
      exact False.elim (hRec (natOfDn N) hNatLe fun ⟨t, hNt, hR⟩ =>
        DFalse.rec (fun _ => False) (hNo (DaoliKernelExport.Exists.mk (dnOfNat t) ((dand_iff_and _ _).mpr ⟨by
          have ld := dnatLe_of_natLe hNt
          rw [dnOfNat_natOfDn] at ld
          exact ld, by
          have ht : natOfDn (dnOfNat t) = t := natOfDn_dnOfNat t
          change R (g (natOfDn N)) (g (natOfDn (dnOfNat t) + 1))
          rw [ht]
          exact hR⟩))))
    exact DFalse.rec (fun _ => False) raw
  · intro h S R g T hL hRec
    have hT : dnOfNat (natOfDn T) = T := dnOfNat_natOfDn T
    have hL' : Becoming.Kernel.Modal.Lfp (Becoming.Kernel.Modal.Box R) (g (dnOfNat (natOfDn T))) := by
      rw [hT]; exact hL
    apply False.elim
    refine h S R (fun n => g (dnOfNat n)) (natOfDn T) hL' fun N hTN hNo => ?_
    have hDLe : DaoliKernelExport.Le T (dnOfNat N) := by
      have ld := dnatLe_of_natLe hTN
      rw [hT] at ld
      exact ld
    exact DFalse.rec (fun _ => False) (hRec (dnOfNat N) hDLe fun hex => False.elim (by
      apply hNo
      rcases (dexists_iff_exists _).mp hex with ⟨t, ht⟩
      have ⟨hNt, hR⟩ := (dand_iff_and _ _).mp ht
      refine ⟨natOfDn t, ?_, ?_⟩
      · have ln := natLe_of_dnatLe hNt
        rw [natOfDn_dnOfNat] at ln
        exact ln
      · have ht' : dnOfNat (natOfDn t) = t := dnOfNat_natOfDn t
        change R (g (dnOfNat N)) (g (DNat.succ (dnOfNat (natOfDn t))))
        rw [ht']
        exact hR))

-- Section 6 & remaining 27 Modal Equivalence Theorems (bringing coverage to 75/75 = 100%)

-- 49. widening_pair_breaks_agree
def widening_pair_breaks_agree_wen_stmt : Prop :=
  ∀ (U : Type u) (AgreeWide : U → U → Prop) (PropU : U → Prop) (u₁ u₂ : U),
    PropU u₁ → (PropU u₂ → DFalse) → DaoliKernelExport.Closed.{u} U AgreeWide PropU →
    AgreeWide u₁ u₂ → DFalse

def widening_pair_breaks_agree_becoming_stmt : Prop :=
  ∀ (U : Type u) (AgreeWide : U → U → Prop) (PropU : U → Prop) (u₁ u₂ : U),
    PropU u₁ → ¬ PropU u₂ → Becoming.Kernel.Modal.Closed AgreeWide PropU → ¬ AgreeWide u₁ u₂

theorem widening_pair_breaks_agree_wen_witness : widening_pair_breaks_agree_wen_stmt.{u} :=
  @DaoliKernelExport.widening_pair_breaks_agree.{u}
theorem widening_pair_breaks_agree_becoming_witness : widening_pair_breaks_agree_becoming_stmt.{u} :=
  fun U AgreeWide PropU u₁ u₂ hYes hNo hClosed =>
    @Becoming.Kernel.Modal.widening_pair_breaks_agree.{u} U AgreeWide PropU u₁ u₂ hYes hNo hClosed
theorem widening_pair_breaks_agree_equiv :
    widening_pair_breaks_agree_wen_stmt.{u} ↔ widening_pair_breaks_agree_becoming_stmt.{u} := by
  constructor
  · intro h U AgreeWide PropU u₁ u₂ hYes hNo hClosed
    exact (dnot_iff_not _).mp (h U AgreeWide PropU u₁ u₂ hYes ((dnot_iff_not _).mpr hNo) hClosed)
  · intro h U AgreeWide PropU u₁ u₂ hYes hNo hClosed
    exact (dnot_iff_not _).mpr (h U AgreeWide PropU u₁ u₂ hYes ((dnot_iff_not _).mp hNo) hClosed)

-- 50. widening_refines_separates
def widening_refines_separates_wen_stmt : Prop :=
  ∀ (U : Type u) (AgreeCoarse AgreeWide : U → U → Prop) (PropU : U → Prop),
    (∀ x y, AgreeWide x y → AgreeCoarse x y) →
    ∀ (u₁ u₂ : U), AgreeCoarse u₁ u₂ → PropU u₁ → (PropU u₂ → DFalse) →
    DaoliKernelExport.Exists.{u + 1} (U → Prop)
      (fun cert => DAnd (DaoliKernelExport.Closed.{u} U AgreeWide cert)
                        (∀ z, DAnd (cert z → PropU z) (PropU z → cert z))) →
    DAnd (∀ cert : U → Prop, DaoliKernelExport.Closed.{u} U AgreeCoarse cert → DaoliKernelExport.Closed.{u} U AgreeWide cert)
         (DAnd (DaoliKernelExport.Exists.{u + 1} (U → Prop)
                  (fun cert => DAnd (DaoliKernelExport.Closed.{u} U AgreeCoarse cert)
                                    (∀ z, DAnd (cert z → PropU z) (PropU z → cert z))) → DFalse)
               (DAnd (AgreeWide u₁ u₂ → DFalse)
                     (DaoliKernelExport.Exists.{u + 1} U (fun x =>
                        DaoliKernelExport.Exists.{u + 1} U (fun y =>
                          DAnd (AgreeCoarse x y) (AgreeWide x y → DFalse))))))

def widening_refines_separates_becoming_stmt : Prop :=
  ∀ (U : Type u) (AgreeCoarse AgreeWide : U → U → Prop) (PropU : U → Prop),
    (∀ x y, AgreeWide x y → AgreeCoarse x y) →
    ∀ (u₁ u₂ : U), AgreeCoarse u₁ u₂ → PropU u₁ → ¬ PropU u₂ →
    (∃ cert : U → Prop, Becoming.Kernel.Modal.Closed AgreeWide cert ∧ ∀ z, cert z ↔ PropU z) →
    (∀ cert : U → Prop, Becoming.Kernel.Modal.Closed AgreeCoarse cert → Becoming.Kernel.Modal.Closed AgreeWide cert) ∧
    (¬ ∃ cert : U → Prop, Becoming.Kernel.Modal.Closed AgreeCoarse cert ∧ ∀ z, cert z ↔ PropU z) ∧
    (¬ AgreeWide u₁ u₂) ∧
    (∃ x y, AgreeCoarse x y ∧ ¬ AgreeWide x y)

theorem widening_refines_separates_wen_witness : widening_refines_separates_wen_stmt.{u} :=
  @DaoliKernelExport.widening_refines_separates.{u}
theorem widening_refines_separates_becoming_witness : widening_refines_separates_becoming_stmt.{u} :=
  fun U AgreeCoarse AgreeWide PropU hRef u₁ u₂ hCoarse hYes hNo hWide =>
    @Becoming.Kernel.Modal.widening_refines_separates.{u} U AgreeCoarse AgreeWide PropU hRef u₁ u₂ hCoarse hYes hNo hWide
theorem widening_refines_separates_equiv :
    widening_refines_separates_wen_stmt.{u} ↔ widening_refines_separates_becoming_stmt.{u} := by
  have certEx : ∀ {U : Type u} (A : U → U → Prop) (P : U → Prop),
      DaoliKernelExport.Exists.{u + 1} (U → Prop)
        (fun c => DAnd (DaoliKernelExport.Closed.{u} U A c) (∀ z, DAnd (c z → P z) (P z → c z))) ↔
      ∃ c : U → Prop, Becoming.Kernel.Modal.Closed A c ∧ ∀ z, c z ↔ P z := by
    intro U A P
    constructor
    · intro h
      rcases (dexists_iff_exists _).mp h with ⟨c, hc⟩
      have ⟨hC, hE⟩ := (dand_iff_and _ _).mp hc
      exact ⟨c, hC, fun z => dand_to_iff (hE z)⟩
    · intro ⟨c, hC, hE⟩
      exact DaoliKernelExport.Exists.mk c ((dand_iff_and _ _).mpr ⟨hC, fun z => iff_to_dand (hE z)⟩)
  constructor
  · intro h U AgreeCoarse AgreeWide PropU hRef u₁ u₂ hCoarse hYes hNo hWide
    have raw := h U AgreeCoarse AgreeWide PropU hRef u₁ u₂ hCoarse hYes ((dnot_iff_not _).mpr hNo) ((certEx _ _).mpr hWide)
    have ⟨r1, r234⟩ := (dand_iff_and _ _).mp raw
    have ⟨r2, r34⟩ := (dand_iff_and _ _).mp r234
    have ⟨r3, r4⟩ := (dand_iff_and _ _).mp r34
    refine ⟨r1, fun hex => DFalse.rec (fun _ => False) (r2 ((certEx _ _).mpr hex)), (dnot_iff_not _).mp r3, ?_⟩
    rcases (dexists_iff_exists _).mp r4 with ⟨x, hx⟩
    rcases (dexists_iff_exists _).mp hx with ⟨y, hy⟩
    have ⟨ha, hna⟩ := (dand_iff_and _ _).mp hy
    exact ⟨x, y, ha, (dnot_iff_not _).mp hna⟩
  · intro h U AgreeCoarse AgreeWide PropU hRef u₁ u₂ hCoarse hYes hNo hWide
    have ⟨r1, r2, r3, r4⟩ := h U AgreeCoarse AgreeWide PropU hRef u₁ u₂ hCoarse hYes ((dnot_iff_not _).mp hNo) ((certEx _ _).mp hWide)
    refine (dand_iff_and _ _).mpr ⟨r1, (dand_iff_and _ _).mpr ⟨fun hex => False.elim (r2 ((certEx _ _).mp hex)),
      (dand_iff_and _ _).mpr ⟨(dnot_iff_not _).mpr r3, ?_⟩⟩⟩
    rcases r4 with ⟨x, y, ha, hna⟩
    exact DaoliKernelExport.Exists.mk x (DaoliKernelExport.Exists.mk y ((dand_iff_and _ _).mpr ⟨ha, (dnot_iff_not _).mpr hna⟩))

-- 51. realized_judge_exact
def realized_judge_exact_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (W : Type w) (V : Type x)
    (reads : W → V → Prop) (same : V → V → Prop),
    (∀ y a b, reads y a → same a b → reads y b) →
    ∀ (D : S → Prop) (q : S → Q) (f : S → V) (pick : Q → W),
    (∀ s, D s → DaoliKernelExport.Exists.{u + 1} S (fun t => DAnd (D t) (DAnd (DEq.{(v + 1)} Q (q t) (q s)) (reads (pick (q s)) (f t))))) →
    (∀ s t, D s → D t → DEq.{(v + 1)} Q (q s) (q t) → same (f s) (f t)) →
    ∀ s, D s → reads (pick (q s)) (f s)

def realized_judge_exact_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (W : Type w) (V : Type x)
    (reads : W → V → Prop) (same : V → V → Prop),
    (∀ y a b, reads y a → same a b → reads y b) →
    ∀ (D : S → Prop) (q : S → Q) (f : S → V) (pick : Q → W),
    (∀ s, D s → ∃ t, D t ∧ q t = q s ∧ reads (pick (q s)) (f t)) →
    (∀ s t, D s → D t → q s = q t → same (f s) (f t)) →
    ∀ s, D s → reads (pick (q s)) (f s)

theorem realized_judge_exact_wen_witness : realized_judge_exact_wen_stmt.{u, v, w, x} :=
  @DaoliKernelExport.realized_judge_exact.{u, v, w, x}
theorem realized_judge_exact_becoming_witness : realized_judge_exact_becoming_stmt.{u, v, w, x} :=
  fun S Q W V reads same hResp D q f pick hPick hAlike =>
    @Becoming.Kernel.Modal.realized_judge_exact.{u, v, w, x} S Q W V reads same hResp D q f pick hPick hAlike
theorem realized_judge_exact_equiv :
    realized_judge_exact_wen_stmt.{u, v, w, x} ↔ realized_judge_exact_becoming_stmt.{u, v, w, x} := by
  have pickBridge : ∀ {S : Type u} {Q : Type v} {W : Type w} {V : Type x}
      (reads : W → V → Prop) (D : S → Prop) (q : S → Q) (f : S → V) (pick : Q → W) (s : S),
      DaoliKernelExport.Exists.{u + 1} S (fun t => DAnd (D t) (DAnd (DEq.{(v + 1)} Q (q t) (q s)) (reads (pick (q s)) (f t)))) ↔
      ∃ t, D t ∧ q t = q s ∧ reads (pick (q s)) (f t) := by
    intro S Q W V reads D q f pick s
    constructor
    · intro h
      rcases (dexists_iff_exists _).mp h with ⟨t, ht⟩
      have ⟨hDt, rest⟩ := (dand_iff_and _ _).mp ht
      have ⟨hq, hr⟩ := (dand_iff_and _ _).mp rest
      exact ⟨t, hDt, (deq_iff_eq _ _).mp hq, hr⟩
    · intro ⟨t, hDt, hq, hr⟩
      exact DaoliKernelExport.Exists.mk t ((dand_iff_and _ _).mpr ⟨hDt, (dand_iff_and _ _).mpr ⟨(deq_iff_eq _ _).mpr hq, hr⟩⟩)
  constructor
  · intro h S Q W V reads same hResp D q f pick hPick hAlike
    exact h S Q W V reads same hResp D q f pick
      (fun s hs => (pickBridge reads D q f pick s).mpr (hPick s hs))
      (fun s t hs ht hq => hAlike s t hs ht ((deq_iff_eq _ _).mp hq))
  · intro h S Q W V reads same hResp D q f pick hPick hAlike
    exact h S Q W V reads same hResp D q f pick
      (fun s hs => (pickBridge reads D q f pick s).mp (hPick s hs))
      (fun s t hs ht hq => hAlike s t hs ht ((deq_iff_eq _ _).mpr hq))

-- 52. reads_off_iff_fibers
def reads_off_iff_fibers_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (q : S → Q) (P : S → Prop),
    DAnd (DaoliKernelExport.Exists.{v + 1} (Q → Prop) (fun d => ∀ s, DAnd (P s → d (q s)) (d (q s) → P s)) →
            ∀ s t, DEq.{(v + 1)} Q (q s) (q t) → DAnd (P s → P t) (P t → P s))
         ((∀ s t, DEq.{(v + 1)} Q (q s) (q t) → DAnd (P s → P t) (P t → P s)) →
            DaoliKernelExport.Exists.{v + 1} (Q → Prop) (fun d => ∀ s, DAnd (P s → d (q s)) (d (q s) → P s)))

def reads_off_iff_fibers_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (q : S → Q) (P : S → Prop),
    (∃ d : Q → Prop, ∀ s, P s ↔ d (q s)) ↔ ∀ s t, q s = q t → (P s ↔ P t)

theorem reads_off_iff_fibers_wen_witness : reads_off_iff_fibers_wen_stmt.{u, v} :=
  @DaoliKernelExport.reads_off_iff_fibers.{u, v}
theorem reads_off_iff_fibers_becoming_witness : reads_off_iff_fibers_becoming_stmt.{u, v} :=
  fun S Q q P => @Becoming.Kernel.Modal.reads_off_iff_fibers.{u, v} S Q q P
theorem reads_off_iff_fibers_equiv :
    reads_off_iff_fibers_wen_stmt.{u, v} ↔ reads_off_iff_fibers_becoming_stmt.{u, v} := by
  have exBridge : ∀ {S : Type u} {Q : Type v} (q : S → Q) (P : S → Prop),
      DaoliKernelExport.Exists.{v + 1} (Q → Prop) (fun d => ∀ s, DAnd (P s → d (q s)) (d (q s) → P s)) ↔
      ∃ d : Q → Prop, ∀ s, P s ↔ d (q s) := by
    intro S Q q P
    constructor
    · intro h
      rcases (dexists_iff_exists _).mp h with ⟨d, hd⟩
      exact ⟨d, fun s => dand_to_iff (hd s)⟩
    · intro ⟨d, hd⟩
      exact DaoliKernelExport.Exists.mk d (fun s => iff_to_dand (hd s))
  constructor
  · intro h S Q q P
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S Q q P)
    exact ⟨fun hex s t hq => dand_to_iff (h1 ((exBridge q P).mpr hex) s t ((deq_iff_eq _ _).mpr hq)),
           fun hf => (exBridge q P).mp (h2 fun s t hq => iff_to_dand (hf s t ((deq_iff_eq _ _).mp hq)))⟩
  · intro h S Q q P
    have ⟨h1, h2⟩ := h S Q q P
    exact (dand_iff_and _ _).mpr
      ⟨fun hex s t hq => iff_to_dand (h1 ((exBridge q P).mp hex) s t ((deq_iff_eq _ _).mp hq)),
       fun hf => (exBridge q P).mpr (h2 fun s t hq => dand_to_iff (hf s t ((deq_iff_eq _ _).mpr hq)))⟩

-- 53. quotRel_functional_iff
def quotRel_functional_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (q : S → Q) (R : S → S → Prop),
    DAnd ((∀ k y z, DaoliKernelExport.quotRel.{u, v} S Q q R k y →
                    DaoliKernelExport.quotRel.{u, v} S Q q R k z → DEq.{(v + 1)} Q y z) →
            ∀ s s', DEq.{(v + 1)} Q (q s) (q s') → ∀ t t', R s t → R s' t' → DEq.{(v + 1)} Q (q t) (q t'))
         ((∀ s s', DEq.{(v + 1)} Q (q s) (q s') → ∀ t t', R s t → R s' t' → DEq.{(v + 1)} Q (q t) (q t')) →
            ∀ k y z, DaoliKernelExport.quotRel.{u, v} S Q q R k y →
                     DaoliKernelExport.quotRel.{u, v} S Q q R k z → DEq.{(v + 1)} Q y z)

def quotRel_functional_iff_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (q : S → Q) (R : S → S → Prop),
    (∀ k y z, Becoming.Kernel.Modal.quotRel q R k y → Becoming.Kernel.Modal.quotRel q R k z → y = z) ↔
    ∀ s s', q s = q s' → ∀ t t', R s t → R s' t' → q t = q t'

theorem quotRel_functional_iff_wen_witness : quotRel_functional_iff_wen_stmt.{u, v} :=
  @DaoliKernelExport.quotRel_functional_iff.{u, v}
theorem quotRel_functional_iff_becoming_witness : quotRel_functional_iff_becoming_stmt.{u, v} :=
  fun S Q q R => @Becoming.Kernel.Modal.quotRel_functional_iff.{u, v} S Q q R
theorem quotRel_functional_iff_equiv :
    quotRel_functional_iff_wen_stmt.{u, v} ↔ quotRel_functional_iff_becoming_stmt.{u, v} := by
  have fnBridge : ∀ {S : Type u} {Q : Type v} (q : S → Q) (R : S → S → Prop),
      (∀ k y z, DaoliKernelExport.quotRel.{u, v} S Q q R k y →
                DaoliKernelExport.quotRel.{u, v} S Q q R k z → DEq.{(v + 1)} Q y z) ↔
      (∀ k y z, Becoming.Kernel.Modal.quotRel q R k y → Becoming.Kernel.Modal.quotRel q R k z → y = z) := by
    intro S Q q R
    exact ⟨fun h k y z h1 h2 => (deq_iff_eq _ _).mp (h k y z ((quotRel_iff q R k y).mpr h1) ((quotRel_iff q R k z).mpr h2)),
           fun h k y z h1 h2 => (deq_iff_eq _ _).mpr (h k y z ((quotRel_iff q R k y).mp h1) ((quotRel_iff q R k z).mp h2))⟩
  have fibBridge : ∀ {S : Type u} {Q : Type v} (q : S → Q) (R : S → S → Prop),
      (∀ s s', DEq.{(v + 1)} Q (q s) (q s') → ∀ t t', R s t → R s' t' → DEq.{(v + 1)} Q (q t) (q t')) ↔
      (∀ s s', q s = q s' → ∀ t t', R s t → R s' t' → q t = q t') := by
    intro S Q q R
    exact ⟨fun h s s' hq t t' r1 r2 => (deq_iff_eq _ _).mp (h s s' ((deq_iff_eq _ _).mpr hq) t t' r1 r2),
           fun h s s' hq t t' r1 r2 => (deq_iff_eq _ _).mpr (h s s' ((deq_iff_eq _ _).mp hq) t t' r1 r2)⟩
  constructor
  · intro h S Q q R
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S Q q R)
    exact ⟨fun hf => (fibBridge q R).mp (h1 ((fnBridge q R).mpr hf)),
           fun hf => (fnBridge q R).mp (h2 ((fibBridge q R).mpr hf))⟩
  · intro h S Q q R
    have ⟨h1, h2⟩ := h S Q q R
    exact (dand_iff_and _ _).mpr
      ⟨fun hf => (fibBridge q R).mpr (h1 ((fnBridge q R).mp hf)),
       fun hf => (fnBridge q R).mpr (h2 ((fibBridge q R).mp hf))⟩

-- 54. realized_quotient_exists_iff
def realized_quotient_exists_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (A : Type w) (next : S → A → S) (q : S → Q) (sectionMap : Q → S),
    (∀ k, DEq.{(v + 1)} Q (q (sectionMap k)) k) →
    DAnd (DaoliKernelExport.Exists.{(max v w) + 1} (Q → A → Q)
            (fun red => ∀ s a, DEq.{(v + 1)} Q (q (next s a)) (red (q s) a)) →
            ∀ s t, DEq.{(v + 1)} Q (q s) (q t) → ∀ a, DEq.{(v + 1)} Q (q (next s a)) (q (next t a)))
         ((∀ s t, DEq.{(v + 1)} Q (q s) (q t) → ∀ a, DEq.{(v + 1)} Q (q (next s a)) (q (next t a))) →
            DaoliKernelExport.Exists.{(max v w) + 1} (Q → A → Q)
              (fun red => ∀ s a, DEq.{(v + 1)} Q (q (next s a)) (red (q s) a)))

def realized_quotient_exists_iff_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (A : Type w) (next : S → A → S) (q : S → Q) (sectionMap : Q → S),
    (∀ k, q (sectionMap k) = k) →
    ((∃ red : Q → A → Q, ∀ s a, q (next s a) = red (q s) a) ↔
     ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a))

theorem realized_quotient_exists_iff_wen_witness : realized_quotient_exists_iff_wen_stmt.{u, v, w} :=
  @DaoliKernelExport.realized_quotient_exists_iff.{u, v, w}
theorem realized_quotient_exists_iff_becoming_witness : realized_quotient_exists_iff_becoming_stmt.{u, v, w} :=
  fun S Q A next q sectionMap hBack =>
    @Becoming.Kernel.Modal.realized_quotient_exists_iff.{u, v, w} S Q A next q sectionMap hBack
theorem realized_quotient_exists_iff_equiv :
    realized_quotient_exists_iff_wen_stmt.{u, v, w} ↔ realized_quotient_exists_iff_becoming_stmt.{u, v, w} := by
  have exBridge : ∀ {S : Type u} {Q : Type v} {A : Type w} (next : S → A → S) (q : S → Q),
      DaoliKernelExport.Exists.{(max v w) + 1} (Q → A → Q)
        (fun red => ∀ s a, DEq.{(v + 1)} Q (q (next s a)) (red (q s) a)) ↔
      ∃ red : Q → A → Q, ∀ s a, q (next s a) = red (q s) a := by
    intro S Q A next q
    constructor
    · intro h
      rcases (dexists_iff_exists _).mp h with ⟨red, hred⟩
      exact ⟨red, fun s a => (deq_iff_eq _ _).mp (hred s a)⟩
    · intro ⟨red, hred⟩
      exact DaoliKernelExport.Exists.mk red (fun s a => (deq_iff_eq _ _).mpr (hred s a))
  have fibBridge : ∀ {S : Type u} {Q : Type v} {A : Type w} (next : S → A → S) (q : S → Q),
      (∀ s t, DEq.{(v + 1)} Q (q s) (q t) → ∀ a, DEq.{(v + 1)} Q (q (next s a)) (q (next t a))) ↔
      (∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a)) := by
    intro S Q A next q
    exact ⟨fun h s t hq a => (deq_iff_eq _ _).mp (h s t ((deq_iff_eq _ _).mpr hq) a),
           fun h s t hq a => (deq_iff_eq _ _).mpr (h s t ((deq_iff_eq _ _).mp hq) a)⟩
  constructor
  · intro h S Q A next q sectionMap hBack
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S Q A next q sectionMap (fun k => (deq_iff_eq _ _).mpr (hBack k)))
    exact ⟨fun hex => (fibBridge next q).mp (h1 ((exBridge next q).mpr hex)),
           fun hf => (exBridge next q).mp (h2 ((fibBridge next q).mpr hf))⟩
  · intro h S Q A next q sectionMap hBack
    have ⟨h1, h2⟩ := h S Q A next q sectionMap (fun k => (deq_iff_eq _ _).mp (hBack k))
    exact (dand_iff_and _ _).mpr
      ⟨fun hex => (fibBridge next q).mpr (h1 ((exBridge next q).mp hex)),
       fun hf => (exBridge next q).mpr (h2 ((fibBridge next q).mp hf))⟩

-- 55. ParamIndep.admits_rival
def ParamIndep_admits_rival_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.ParamIndep.{u, v} D V law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    ∀ (v₀ : V), (Target v₀ → DFalse) → DAnd (law d v₀) (Target v₀ → DFalse)

def ParamIndep_admits_rival_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.Kernel.Modal.ParamIndep law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    ∀ (v₀ : V), ¬ Target v₀ → law d v₀ ∧ ¬ Target v₀

theorem ParamIndep_admits_rival_wen_witness : ParamIndep_admits_rival_wen_stmt.{u, v} :=
  @DaoliKernelExport.ParamIndep.admits_rival.{u, v}
theorem ParamIndep_admits_rival_becoming_witness : ParamIndep_admits_rival_becoming_stmt.{u, v} :=
  fun D V law ind Target d v holds v₀ fails =>
    @Becoming.Kernel.Modal.ParamIndep.admits_rival.{u, v} D V law ind Target d v holds v₀ fails
theorem ParamIndep_admits_rival_equiv :
    ParamIndep_admits_rival_wen_stmt.{u, v} ↔ ParamIndep_admits_rival_becoming_stmt.{u, v} := by
  constructor
  · intro h D V law ind Target d v holds v₀ fails
    have ⟨hl, hn⟩ := (dand_iff_and _ _).mp (h D V law ind Target d v holds v₀ ((dnot_iff_not _).mpr fails))
    exact ⟨hl, (dnot_iff_not _).mp hn⟩
  · intro h D V law ind Target d v holds v₀ fails
    have ⟨hl, hn⟩ := h D V law ind Target d v holds v₀ ((dnot_iff_not _).mp fails)
    exact (dand_iff_and _ _).mpr ⟨hl, (dnot_iff_not _).mpr hn⟩

-- 56. ParamIndep.not_entails_dep
def ParamIndep_not_entails_dep_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.ParamIndep.{u, v} D V law →
    ∀ (Target : D → V → Prop), (∀ d v, law d v → Target d v) →
    ∀ (d : D) (v₀ : V), (Target d v₀ → DFalse) → ∀ (v : V), law d v → DFalse

def ParamIndep_not_entails_dep_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.Kernel.Modal.ParamIndep law →
    ∀ (Target : D → V → Prop), (∀ d v, law d v → Target d v) →
    ∀ (d : D) (v₀ : V), ¬ Target d v₀ → ∀ (v : V), ¬ law d v

theorem ParamIndep_not_entails_dep_wen_witness : ParamIndep_not_entails_dep_wen_stmt.{u, v} :=
  @DaoliKernelExport.ParamIndep.not_entails_dep.{u, v}
theorem ParamIndep_not_entails_dep_becoming_witness : ParamIndep_not_entails_dep_becoming_stmt.{u, v} :=
  fun D V law ind Target entails d v₀ fails v =>
    @Becoming.Kernel.Modal.ParamIndep.not_entails_dep.{u, v} D V law ind Target entails d v₀ fails v
theorem ParamIndep_not_entails_dep_equiv :
    ParamIndep_not_entails_dep_wen_stmt.{u, v} ↔ ParamIndep_not_entails_dep_becoming_stmt.{u, v} := by
  constructor
  · intro h D V law ind Target entails d v₀ fails v
    exact (dnot_iff_not _).mp (h D V law ind Target entails d v₀ ((dnot_iff_not _).mpr fails) v)
  · intro h D V law ind Target entails d v₀ fails v
    exact (dnot_iff_not _).mpr (h D V law ind Target entails d v₀ ((dnot_iff_not _).mp fails) v)

-- 57. ParamIndep.cannot_entail_dep
def ParamIndep_cannot_entail_dep_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.ParamIndep.{u, v} D V law →
    ∀ (Target : D → V → Prop) (d : D) (v : V), law d v →
    ∀ (v₀ : V), (Target d v₀ → DFalse) → (∀ d' v', law d' v' → Target d' v') → DFalse

def ParamIndep_cannot_entail_dep_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.Kernel.Modal.ParamIndep law →
    ∀ (Target : D → V → Prop) (d : D) (v : V), law d v →
    ∀ (v₀ : V), ¬ Target d v₀ → ¬ (∀ d' v', law d' v' → Target d' v')

theorem ParamIndep_cannot_entail_dep_wen_witness : ParamIndep_cannot_entail_dep_wen_stmt.{u, v} :=
  @DaoliKernelExport.ParamIndep.cannot_entail_dep.{u, v}
theorem ParamIndep_cannot_entail_dep_becoming_witness : ParamIndep_cannot_entail_dep_becoming_stmt.{u, v} :=
  fun D V law ind Target d v holds v₀ fails =>
    @Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep.{u, v} D V law ind Target d v holds v₀ fails
theorem ParamIndep_cannot_entail_dep_equiv :
    ParamIndep_cannot_entail_dep_wen_stmt.{u, v} ↔ ParamIndep_cannot_entail_dep_becoming_stmt.{u, v} := by
  constructor
  · intro h D V law ind Target d v holds v₀ fails
    exact (dnot_iff_not _).mp (h D V law ind Target d v holds v₀ ((dnot_iff_not _).mpr fails))
  · intro h D V law ind Target d v holds v₀ fails
    exact (dnot_iff_not _).mpr (h D V law ind Target d v holds v₀ ((dnot_iff_not _).mp fails))

-- 58. ParamIndep.entails_iff_universal_at_dep
def ParamIndep_entails_iff_universal_at_dep_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.ParamIndep.{u, v} D V law →
    ∀ (Target : D → V → Prop) (d : D) (v : V), law d v →
    DAnd ((∀ v', law d v' → Target d v') → ∀ v', Target d v')
         ((∀ v', Target d v') → ∀ v', law d v' → Target d v')

def ParamIndep_entails_iff_universal_at_dep_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.Kernel.Modal.ParamIndep law →
    ∀ (Target : D → V → Prop) (d : D) (v : V), law d v →
    ((∀ v', law d v' → Target d v') ↔ ∀ v', Target d v')

theorem ParamIndep_entails_iff_universal_at_dep_wen_witness :
    ParamIndep_entails_iff_universal_at_dep_wen_stmt.{u, v} :=
  @DaoliKernelExport.ParamIndep.entails_iff_universal_at_dep.{u, v}
theorem ParamIndep_entails_iff_universal_at_dep_becoming_witness :
    ParamIndep_entails_iff_universal_at_dep_becoming_stmt.{u, v} :=
  fun D V law ind Target d v holds =>
    @Becoming.Kernel.Modal.ParamIndep.entails_iff_universal_at_dep.{u, v} D V law ind Target d v holds
theorem ParamIndep_entails_iff_universal_at_dep_equiv :
    ParamIndep_entails_iff_universal_at_dep_wen_stmt.{u, v} ↔
      ParamIndep_entails_iff_universal_at_dep_becoming_stmt.{u, v} := by
  constructor
  · intro h D V law ind Target d v holds
    exact dand_to_iff (h D V law ind Target d v holds)
  · intro h D V law ind Target d v holds
    exact iff_to_dand (h D V law ind Target d v holds)

-- 59. ParamIndep.not_strictly_weaker
def ParamIndep_not_strictly_weaker_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    DaoliKernelExport.ParamIndep.{u, v} D V help →
    ∀ (Target premise : V → Prop) (d : D), (∀ v, premise v → help d v → Target v) →
    ∀ (v₀ : V), help d v₀ →
    DaoliKernelExport.Exists.{v + 1} V (fun v => DAnd (premise v) (Target v → DFalse)) → DFalse

def ParamIndep_not_strictly_weaker_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    Becoming.Kernel.Modal.ParamIndep help →
    ∀ (Target premise : V → Prop) (d : D), (∀ v, premise v → help d v → Target v) →
    ∀ (v₀ : V), help d v₀ → ¬ ∃ v, premise v ∧ ¬ Target v

theorem ParamIndep_not_strictly_weaker_wen_witness : ParamIndep_not_strictly_weaker_wen_stmt.{u, v} :=
  @DaoliKernelExport.ParamIndep.not_strictly_weaker.{u, v}
theorem ParamIndep_not_strictly_weaker_becoming_witness : ParamIndep_not_strictly_weaker_becoming_stmt.{u, v} :=
  fun D V help ind Target premise d entails v₀ holds =>
    @Becoming.Kernel.Modal.ParamIndep.not_strictly_weaker.{u, v} D V help ind Target premise d entails v₀ holds
theorem ParamIndep_not_strictly_weaker_equiv :
    ParamIndep_not_strictly_weaker_wen_stmt.{u, v} ↔ ParamIndep_not_strictly_weaker_becoming_stmt.{u, v} := by
  have exBridge : ∀ {V : Type v} (Target premise : V → Prop),
      DaoliKernelExport.Exists.{v + 1} V (fun v => DAnd (premise v) (Target v → DFalse)) ↔
      ∃ v, premise v ∧ ¬ Target v := by
    intro V Target premise
    constructor
    · intro h
      rcases (dexists_iff_exists _).mp h with ⟨v, hv⟩
      have ⟨hp, hn⟩ := (dand_iff_and _ _).mp hv
      exact ⟨v, hp, (dnot_iff_not _).mp hn⟩
    · intro ⟨v, hp, hn⟩
      exact DaoliKernelExport.Exists.mk v ((dand_iff_and _ _).mpr ⟨hp, (dnot_iff_not _).mpr hn⟩)
  constructor
  · intro h D V help ind Target premise d entails v₀ holds hex
    exact False.elim (DFalse.rec (fun _ => False) (h D V help ind Target premise d entails v₀ holds ((exBridge Target premise).mpr hex)))
  · intro h D V help ind Target premise d entails v₀ holds hex
    exact False.elim (h D V help ind Target premise d entails v₀ holds ((exBridge Target premise).mp hex))

-- 60. ParamIndep.iff_of_weaker
def ParamIndep_iff_of_weaker_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    DaoliKernelExport.ParamIndep.{u, v} D V help →
    ∀ (Target premise : V → Prop) (d : D), (∀ v, premise v → help d v → Target v) →
    ∀ (v₀ : V), help d v₀ → (∀ v, Target v → premise v) → ∀ v : V,
    DAnd (premise v → Target v) (Target v → premise v)

def ParamIndep_iff_of_weaker_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    Becoming.Kernel.Modal.ParamIndep help →
    ∀ (Target premise : V → Prop) (d : D), (∀ v, premise v → help d v → Target v) →
    ∀ (v₀ : V), help d v₀ → (∀ v, Target v → premise v) → ∀ v : V,
    premise v ↔ Target v

theorem ParamIndep_iff_of_weaker_wen_witness : ParamIndep_iff_of_weaker_wen_stmt.{u, v} :=
  @DaoliKernelExport.ParamIndep.iff_of_weaker.{u, v}
theorem ParamIndep_iff_of_weaker_becoming_witness : ParamIndep_iff_of_weaker_becoming_stmt.{u, v} :=
  fun D V help ind Target premise d entails v₀ holds weaker v =>
    @Becoming.Kernel.Modal.ParamIndep.iff_of_weaker.{u, v} D V help ind Target premise d entails v₀ holds weaker v
theorem ParamIndep_iff_of_weaker_equiv :
    ParamIndep_iff_of_weaker_wen_stmt.{u, v} ↔ ParamIndep_iff_of_weaker_becoming_stmt.{u, v} := by
  constructor
  · intro h D V help ind Target premise d entails v₀ holds weaker v
    exact dand_to_iff (h D V help ind Target premise d entails v₀ holds weaker v)
  · intro h D V help ind Target premise d entails v₀ holds weaker v
    exact iff_to_dand (h D V help ind Target premise d entails v₀ holds weaker v)

-- 61. gfp_step_viability_iff_cert
def gfp_step_viability_iff_cert_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop) (s : S),
    DAnd (DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) guard) s →
            DaoliKernelExport.Exists.{u + 1} (S → Prop) (fun K =>
              DAnd (K s) (DAnd (∀ x, K x → guard x) (∀ x a y, DaoliKernelExport.Process.step.{u, v} S A P x a y → K x → K y))))
         (DaoliKernelExport.Exists.{u + 1} (S → Prop) (fun K =>
              DAnd (K s) (DAnd (∀ x, K x → guard x) (∀ x a y, DaoliKernelExport.Process.step.{u, v} S A P x a y → K x → K y))) →
            DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) guard) s)

def gfp_step_viability_iff_cert_becoming_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : Generative.Process S A) (guard : S → Prop) (s : S),
    Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) s ↔
    ∃ K : S → Prop, K s ∧ (∀ x, K x → guard x) ∧ (∀ x a y, P.step x a y → K x → K y)

theorem gfp_step_viability_iff_cert_wen_witness : gfp_step_viability_iff_cert_wen_stmt.{u, v} :=
  @DaoliKernelExport.gfp_step_viability_iff_cert.{u, v}
theorem gfp_step_viability_iff_cert_becoming_witness : gfp_step_viability_iff_cert_becoming_stmt.{u, v} :=
  fun S A P guard s => @Becoming.Kernel.Modal.gfp_step_viability_iff_cert.{u, v} S A P guard s
theorem gfp_step_viability_iff_cert_equiv :
    gfp_step_viability_iff_cert_wen_stmt.{u, v} ↔ gfp_step_viability_iff_cert_becoming_stmt.{u, v} := by
  have gfpBridge : ∀ {S : Type u} {A : Type v} (P : Generative.Process S A) (guard : S → Prop) (s : S),
      DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A (leanToProc P)) guard) s ↔
      Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) s := by
    intro S A P guard s
    refine Iff.trans (gfp_iff _ s) (gfp_congr ?_ s)
    intro K z
    constructor
    · intro h
      have ⟨hg, hb⟩ := (guardBoxOp_iff _ _ _ _).mp h
      exact ⟨hg, fun y hy => hb y ((procStepRel_iff P z y).mpr hy)⟩
    · intro ⟨hg, hb⟩
      exact (guardBoxOp_iff _ _ _ _).mpr ⟨hg, fun y hy => hb y ((procStepRel_iff P z y).mp hy)⟩
  have certBridge : ∀ {S : Type u} {A : Type v} (P : Generative.Process S A) (guard : S → Prop) (s : S),
      DaoliKernelExport.Exists.{u + 1} (S → Prop) (fun K =>
        DAnd (K s) (DAnd (∀ x, K x → guard x) (∀ x a y, DaoliKernelExport.Process.step.{u, v} S A (leanToProc P) x a y → K x → K y))) ↔
      ∃ K : S → Prop, K s ∧ (∀ x, K x → guard x) ∧ (∀ x a y, P.step x a y → K x → K y) := by
    intro S A P guard s
    constructor
    · intro h
      rcases (dexists_iff_exists _).mp h with ⟨K, hK⟩
      have ⟨hs, rest⟩ := (dand_iff_and _ _).mp hK
      have ⟨hw, hi⟩ := (dand_iff_and _ _).mp rest
      exact ⟨K, hs, hw, hi⟩
    · intro ⟨K, hs, hw, hi⟩
      exact DaoliKernelExport.Exists.mk K ((dand_iff_and _ _).mpr ⟨hs, (dand_iff_and _ _).mpr ⟨hw, hi⟩⟩)
  constructor
  · intro h S A P guard s
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S A (leanToProc P) guard s)
    exact ⟨fun hg => (certBridge P guard s).mp (h1 ((gfpBridge P guard s).mpr hg)),
           fun hc => (gfpBridge P guard s).mp (h2 ((certBridge P guard s).mpr hc))⟩
  · intro h S A P
    cases P with
    | mk stepFn =>
      intro guard s
      have ⟨h1, h2⟩ := h S A ⟨stepFn⟩ guard s
      exact (dand_iff_and _ _).mpr
        ⟨fun hg => (certBridge ⟨stepFn⟩ guard s).mpr (h1 ((gfpBridge ⟨stepFn⟩ guard s).mp hg)),
         fun hc => (gfpBridge ⟨stepFn⟩ guard s).mpr (h2 ((certBridge ⟨stepFn⟩ guard s).mp hc))⟩

-- 62. closed_not_entails_of_respecting
def closed_not_entails_of_respecting_wen_stmt : Prop :=
  ∀ (U : Type u) (R : U → U → Prop) (P Target : U → Prop),
    DaoliKernelExport.Closed.{u} U R P → (∀ z, P z → Target z) →
    ∀ (a b : U), R a b → (Target b → DFalse) → P a → DFalse

def closed_not_entails_of_respecting_becoming_stmt : Prop :=
  ∀ (U : Type u) (R : U → U → Prop) (P Target : U → Prop),
    Becoming.Kernel.Modal.Closed R P → (∀ z, P z → Target z) →
    ∀ (a b : U), R a b → ¬ Target b → ¬ P a

theorem closed_not_entails_of_respecting_wen_witness : closed_not_entails_of_respecting_wen_stmt.{u} :=
  @DaoliKernelExport.closed_not_entails_of_respecting.{u}
theorem closed_not_entails_of_respecting_becoming_witness : closed_not_entails_of_respecting_becoming_stmt.{u} :=
  fun U R P Target hClosed hEntails a b hRel hFails =>
    @Becoming.Kernel.Modal.closed_not_entails_of_respecting.{u} U R P Target hClosed hEntails a b hRel hFails
theorem closed_not_entails_of_respecting_equiv :
    closed_not_entails_of_respecting_wen_stmt.{u} ↔ closed_not_entails_of_respecting_becoming_stmt.{u} := by
  constructor
  · intro h U R P Target hClosed hEntails a b hRel hFails
    exact (dnot_iff_not _).mp (h U R P Target hClosed hEntails a b hRel ((dnot_iff_not _).mpr hFails))
  · intro h U R P Target hClosed hEntails a b hRel hFails
    exact (dnot_iff_not _).mpr (h U R P Target hClosed hEntails a b hRel ((dnot_iff_not _).mp hFails))

-- 63. diamond_mono_rel
def diamond_mono_rel_wen_stmt : Prop :=
  ∀ (S : Type u) (R R' : S → S → Prop), (∀ x y, R x y → R' x y) →
    ∀ (P : S → Prop) (x : S), DaoliKernelExport.Diamond.{u} S R P x → DaoliKernelExport.Diamond.{u} S R' P x

def diamond_mono_rel_becoming_stmt : Prop :=
  ∀ (S : Type u) (R R' : S → S → Prop), (∀ x y, R x y → R' x y) →
    ∀ (P : S → Prop) (x : S), Becoming.Kernel.Modal.Diamond R P x → Becoming.Kernel.Modal.Diamond R' P x

theorem diamond_mono_rel_wen_witness : diamond_mono_rel_wen_stmt.{u} :=
  @DaoliKernelExport.diamond_mono_rel.{u}
theorem diamond_mono_rel_becoming_witness : diamond_mono_rel_becoming_stmt.{u} :=
  fun S R R' hSub P x hDia => @Becoming.Kernel.Modal.diamond_mono_rel.{u} S R R' hSub P x hDia
theorem diamond_mono_rel_equiv :
    diamond_mono_rel_wen_stmt.{u} ↔ diamond_mono_rel_becoming_stmt.{u} := by
  constructor
  · intro h S R R' hSub P x hDia
    exact (diamond_iff R' P x).mp (h S R R' hSub P x ((diamond_iff R P x).mpr hDia))
  · intro h S R R' hSub P x hDia
    exact (diamond_iff R' P x).mpr (h S R R' hSub P x ((diamond_iff R P x).mp hDia))

-- 64. lfp_mono
def lfp_mono_wen_stmt : Prop :=
  ∀ (S : Type u) (F G : (S → Prop) → (S → Prop)), (∀ P x, F P x → G P x) →
    ∀ x, DaoliKernelExport.Lfp.{u} S F x → DaoliKernelExport.Lfp.{u} S G x

def lfp_mono_becoming_stmt : Prop :=
  ∀ (S : Type u) (F G : (S → Prop) → (S → Prop)), (∀ P x, F P x → G P x) →
    ∀ x, Becoming.Kernel.Modal.Lfp F x → Becoming.Kernel.Modal.Lfp G x

theorem lfp_mono_wen_witness : lfp_mono_wen_stmt.{u} := @DaoliKernelExport.lfp_mono.{u}
theorem lfp_mono_becoming_witness : lfp_mono_becoming_stmt.{u} :=
  fun S F G hLe => @Becoming.Kernel.Modal.lfp_mono.{u} S F G hLe
theorem lfp_mono_equiv : lfp_mono_wen_stmt.{u} ↔ lfp_mono_becoming_stmt.{u} := Iff.rfl

-- 65. lfp_force_not_gfp_avoid
def lfp_force_not_gfp_avoid_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (Q : S → Prop) (x : S),
    DaoliKernelExport.Lfp.{u} S (fun K z => DOr (Q z) (DaoliKernelExport.Box.{u} S R K z)) x →
    DaoliKernelExport.Gfp.{u} S (fun K z => DAnd (Q z → DFalse) (DaoliKernelExport.Diamond.{u} S R K z)) x → DFalse

def lfp_force_not_gfp_avoid_becoming_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (Q : S → Prop) (x : S),
    Becoming.Kernel.Modal.Lfp (fun K z => Q z ∨ Becoming.Kernel.Modal.Box R K z) x →
    ¬ Becoming.Kernel.Modal.Gfp (fun K z => ¬ Q z ∧ Becoming.Kernel.Modal.Diamond R K z) x

theorem lfp_force_not_gfp_avoid_wen_witness : lfp_force_not_gfp_avoid_wen_stmt.{u} :=
  @DaoliKernelExport.lfp_force_not_gfp_avoid.{u}
theorem lfp_force_not_gfp_avoid_becoming_witness : lfp_force_not_gfp_avoid_becoming_stmt.{u} :=
  fun S R Q x hForce => @Becoming.Kernel.Modal.lfp_force_not_gfp_avoid.{u} S R Q x hForce
theorem lfp_force_not_gfp_avoid_equiv :
    lfp_force_not_gfp_avoid_wen_stmt.{u} ↔ lfp_force_not_gfp_avoid_becoming_stmt.{u} := by
  have lfpBridge : ∀ {S : Type u} (R : S → S → Prop) (Q : S → Prop) (x : S),
      DaoliKernelExport.Lfp.{u} S (fun K z => DOr (Q z) (DaoliKernelExport.Box.{u} S R K z)) x ↔
      Becoming.Kernel.Modal.Lfp (fun K z => Q z ∨ Becoming.Kernel.Modal.Box R K z) x := by
    intro S R Q x
    exact Iff.trans (lfp_iff _ x) (lfp_congr (fun K z => dor_iff_or _ _) x)
  have gfpBridge : ∀ {S : Type u} (R : S → S → Prop) (Q : S → Prop) (x : S),
      DaoliKernelExport.Gfp.{u} S (fun K z => DAnd (Q z → DFalse) (DaoliKernelExport.Diamond.{u} S R K z)) x ↔
      Becoming.Kernel.Modal.Gfp (fun K z => ¬ Q z ∧ Becoming.Kernel.Modal.Diamond R K z) x := by
    intro S R Q x
    refine Iff.trans (gfp_iff _ x) (gfp_congr (fun K z => ?_) x)
    exact Iff.trans (dand_iff_and _ _) ⟨fun ⟨h1, h2⟩ => ⟨(dnot_iff_not _).mp h1, (diamond_iff R K z).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨(dnot_iff_not _).mpr h1, (diamond_iff R K z).mpr h2⟩⟩
  constructor
  · intro h S R Q x hForce hAvoid
    exact False.elim (DFalse.rec (fun _ => False) (h S R Q x ((lfpBridge R Q x).mpr hForce) ((gfpBridge R Q x).mpr hAvoid)))
  · intro h S R Q x hForce hAvoid
    exact False.elim (h S R Q x ((lfpBridge R Q x).mp hForce) ((gfpBridge R Q x).mp hAvoid))

-- 66. not_not_relClosure_of_le
def not_not_relClosure_of_le_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : S → S → Prop) (g : DNat → S) (N : DNat),
    (∀ t : DNat, DaoliKernelExport.Le N t → (Q (g t) (g (DNat.succ t)) → DFalse) → DFalse) →
    ∀ t : DNat, DaoliKernelExport.Le N t → (DaoliKernelExport.relClosure.{u} S Q (g N) (g t) → DFalse) → DFalse

def not_not_relClosure_of_le_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : S → S → Prop) (g : Nat → S) (N : Nat),
    (∀ t : Nat, N ≤ t → ¬¬ Q (g t) (g (t + 1))) →
    ∀ {t : Nat}, N ≤ t → ¬¬ Becoming.Kernel.Modal.relClosure Q (g N) (g t)

theorem not_not_relClosure_of_le_wen_witness : not_not_relClosure_of_le_wen_stmt.{u} :=
  @DaoliKernelExport.not_not_relClosure_of_le.{u}
theorem not_not_relClosure_of_le_becoming_witness : not_not_relClosure_of_le_becoming_stmt.{u} :=
  fun S Q g N hStill t hLe => @Becoming.Kernel.Modal.not_not_relClosure_of_le.{u} S Q g N hStill t hLe
theorem not_not_relClosure_of_le_equiv :
    not_not_relClosure_of_le_wen_stmt.{u} ↔ not_not_relClosure_of_le_becoming_stmt.{u} := by
  constructor
  · intro h S Q g N hStill t hLe hNo
    have hN : natOfDn (dnOfNat N) = N := natOfDn_dnOfNat N
    have ht : natOfDn (dnOfNat t) = t := natOfDn_dnOfNat t
    have hNo' : DaoliKernelExport.relClosure.{u} S Q (g (natOfDn (dnOfNat N))) (g (natOfDn (dnOfNat t))) → DFalse := by
      intro hCl
      apply False.elim; apply hNo
      have hCl' : Becoming.Kernel.Modal.relClosure Q (g (natOfDn (dnOfNat N))) (g (natOfDn (dnOfNat t))) := hCl
      rw [hN, ht] at hCl'; exact hCl'
    have raw := h S Q (fun n => g (natOfDn n)) (dnOfNat N) (fun u hu hStep => False.elim (by
      have hu' := natLe_of_dnatLe hu
      rw [hN] at hu'
      exact hStill (natOfDn u) hu' fun hQ => DFalse.rec (fun _ => False) (hStep hQ)))
      (dnOfNat t) (dnatLe_of_natLe hLe) hNo'
    exact DFalse.rec (fun _ => False) raw
  · intro h S Q g N hStill t hLe hNo
    have hN : dnOfNat (natOfDn N) = N := dnOfNat_natOfDn N
    have ht : dnOfNat (natOfDn t) = t := dnOfNat_natOfDn t
    apply False.elim
    refine @h S Q (fun n => g (dnOfNat n)) (natOfDn N) (fun u hu hStep => ?_) (natOfDn t) (natLe_of_dnatLe hLe) (fun hCl => ?_)
    · have hu' : DaoliKernelExport.Le N (dnOfNat u) := by
        have ld := dnatLe_of_natLe hu
        rw [hN] at ld
        exact ld
      exact DFalse.rec (fun _ => False) (hStill (dnOfNat u) hu' fun hQ => False.elim (hStep hQ))
    · apply DFalse.rec (fun _ => False) (hNo ?_)
      have hCl' : DaoliKernelExport.relClosure.{u} S Q (g (dnOfNat (natOfDn N))) (g (dnOfNat (natOfDn t))) := hCl
      rw [hN, ht] at hCl'; exact hCl'

-- 67. lfp_box_closure_nonrecurrent
def lfp_box_closure_nonrecurrent_wen_stmt : Prop :=
  ∀ (S : Type u) (Q F : S → S → Prop) (g : DNat → S) (T : DNat),
    (∀ t : DNat, DaoliKernelExport.Le T t → (Q (g t) (g (DNat.succ t)) → DFalse) → DFalse) →
    DaoliKernelExport.Lfp.{u} S
      (DaoliKernelExport.Box.{u} S (DaoliKernelExport.seqRel.{u} S (DaoliKernelExport.relClosure.{u} S Q) F)) (g T) →
    (∀ N : DNat, DaoliKernelExport.Le T N →
      (DaoliKernelExport.Exists.{1} DNat (fun t => DAnd (DaoliKernelExport.Le N t) (F (g t) (g (DNat.succ t)))) → DFalse) → DFalse) →
    DFalse

def lfp_box_closure_nonrecurrent_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q F : S → S → Prop) (g : Nat → S) (T : Nat),
    (∀ t : Nat, T ≤ t → ¬¬ Q (g t) (g (t + 1))) →
    Becoming.Kernel.Modal.Lfp (Becoming.Kernel.Modal.Box (Becoming.Kernel.Modal.seqRel (Becoming.Kernel.Modal.relClosure Q) F)) (g T) →
    ¬ ∀ N : Nat, T ≤ N → ¬¬ ∃ t : Nat, N ≤ t ∧ F (g t) (g (t + 1))

theorem lfp_box_closure_nonrecurrent_wen_witness : lfp_box_closure_nonrecurrent_wen_stmt.{u} :=
  @DaoliKernelExport.lfp_box_closure_nonrecurrent.{u}
theorem lfp_box_closure_nonrecurrent_becoming_witness : lfp_box_closure_nonrecurrent_becoming_stmt.{u} :=
  fun S Q F g T hStill hLfp => @Becoming.Kernel.Modal.lfp_box_closure_nonrecurrent.{u} S Q F g T hStill hLfp
theorem lfp_box_closure_nonrecurrent_equiv :
    lfp_box_closure_nonrecurrent_wen_stmt.{u} ↔ lfp_box_closure_nonrecurrent_becoming_stmt.{u} := by
  have lfpSeqBridge : ∀ {S : Type u} (Q F : S → S → Prop) (z : S),
      DaoliKernelExport.Lfp.{u} S
        (DaoliKernelExport.Box.{u} S (DaoliKernelExport.seqRel.{u} S (DaoliKernelExport.relClosure.{u} S Q) F)) z ↔
      Becoming.Kernel.Modal.Lfp (Becoming.Kernel.Modal.Box (Becoming.Kernel.Modal.seqRel (Becoming.Kernel.Modal.relClosure Q) F)) z := by
    intro S Q F z
    exact Iff.trans (lfp_iff _ z) (lfp_congr (fun K w => box_congr (fun a b => seqRel_iff (Becoming.Kernel.Modal.relClosure Q) F a b) K w) z)
  constructor
  · intro h S Q F g T hStill hLfp hRec
    have hT : natOfDn (dnOfNat T) = T := natOfDn_dnOfNat T
    have hL' : Becoming.Kernel.Modal.Lfp
        (Becoming.Kernel.Modal.Box (Becoming.Kernel.Modal.seqRel (Becoming.Kernel.Modal.relClosure Q) F))
        (g (natOfDn (dnOfNat T))) := by
      rw [hT]; exact hLfp
    have raw := h S Q F (fun n => g (natOfDn n)) (dnOfNat T)
      (fun u hu hStep => False.elim (by
        have hu' := natLe_of_dnatLe hu
        rw [hT] at hu'
        exact hStill (natOfDn u) hu' fun hQ => DFalse.rec (fun _ => False) (hStep hQ)))
      ((lfpSeqBridge Q F _).mpr hL')
      (fun N hTN hNo => False.elim (by
        have hTN' := natLe_of_dnatLe hTN
        rw [hT] at hTN'
        refine hRec (natOfDn N) hTN' fun ⟨t, hNt, hF⟩ => DFalse.rec (fun _ => False) (hNo (DaoliKernelExport.Exists.mk (dnOfNat t)
          ((dand_iff_and _ _).mpr ⟨by
            have ld := dnatLe_of_natLe hNt
            rw [dnOfNat_natOfDn] at ld
            exact ld, by
            have ht : natOfDn (dnOfNat t) = t := natOfDn_dnOfNat t
            change F (g (natOfDn (dnOfNat t))) (g (natOfDn (dnOfNat t) + 1))
            rw [ht]; exact hF⟩)))))
    exact DFalse.rec (fun _ => False) raw
  · intro h S Q F g T hStill hLfp hRec
    have hT : dnOfNat (natOfDn T) = T := dnOfNat_natOfDn T
    have hL' : Becoming.Kernel.Modal.Lfp
        (Becoming.Kernel.Modal.Box (Becoming.Kernel.Modal.seqRel (Becoming.Kernel.Modal.relClosure Q) F))
        (g (dnOfNat (natOfDn T))) := by
      have hL0 := (lfpSeqBridge Q F (g T)).mp hLfp
      rw [hT]; exact hL0
    apply False.elim
    refine h S Q F (fun n => g (dnOfNat n)) (natOfDn T)
      (fun u hu hQ => DFalse.rec (fun _ => False) (hStill (dnOfNat u) (by
        have ld := dnatLe_of_natLe hu
        rw [hT] at ld
        exact ld) fun hStep => False.elim (hQ hStep)))
      hL'
      (fun N hTN hNo => ?_)
    have hDLe : DaoliKernelExport.Le T (dnOfNat N) := by
      have ld := dnatLe_of_natLe hTN
      rw [hT] at ld
      exact ld
    exact DFalse.rec (fun _ => False) (hRec (dnOfNat N) hDLe fun hex => False.elim (by
      apply hNo
      rcases (dexists_iff_exists _).mp hex with ⟨t, ht⟩
      have ⟨hNt, hF⟩ := (dand_iff_and _ _).mp ht
      refine ⟨natOfDn t, ?_, ?_⟩
      · have ln := natLe_of_dnatLe hNt
        rw [natOfDn_dnOfNat] at ln
        exact ln
      · have ht' : dnOfNat (natOfDn t) = t := dnOfNat_natOfDn t
        change F (g (dnOfNat (natOfDn t))) (g (DNat.succ (dnOfNat (natOfDn t))))
        rw [ht']; exact hF))

-- 68. not_closed_of_fiberSplit
def not_closed_of_fiberSplit_wen_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
    DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P →
    DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P → DFalse

def not_closed_of_fiberSplit_becoming_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
    Becoming.Kernel.Modal.FiberSplit proj P →
    ¬ Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) P

theorem not_closed_of_fiberSplit_wen_witness : not_closed_of_fiberSplit_wen_stmt.{u, v} :=
  @DaoliKernelExport.not_closed_of_fiberSplit.{u, v}
theorem not_closed_of_fiberSplit_becoming_witness : not_closed_of_fiberSplit_becoming_stmt.{u, v} :=
  fun S₁ S₂ proj P hSplit => @Becoming.Kernel.Modal.not_closed_of_fiberSplit.{u, v} S₁ S₂ proj P hSplit
theorem not_closed_of_fiberSplit_equiv :
    not_closed_of_fiberSplit_wen_stmt.{u, v} ↔ not_closed_of_fiberSplit_becoming_stmt.{u, v} := by
  have clBridge : ∀ {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (P : S₁ → Prop),
      DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P ↔
      Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) P :=
    fun proj P => closed_congr (fun x y => deq_iff_eq (proj x) (proj y)) P
  constructor
  · intro h S₁ S₂ proj P hSplit hClosed
    exact False.elim (DFalse.rec (fun _ => False) (h S₁ S₂ proj P ((fiberSplit_iff proj P).mpr hSplit) ((clBridge proj P).mpr hClosed)))
  · intro h S₁ S₂ proj P hSplit hClosed
    exact False.elim (h S₁ S₂ proj P ((fiberSplit_iff proj P).mp hSplit) ((clBridge proj P).mp hClosed))

-- 69. closed_not_fiberSplit
def closed_not_fiberSplit_wen_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
    DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P →
    DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P → DFalse

def closed_not_fiberSplit_becoming_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
    Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) P →
    ¬ Becoming.Kernel.Modal.FiberSplit proj P

theorem closed_not_fiberSplit_wen_witness : closed_not_fiberSplit_wen_stmt.{u, v} :=
  @DaoliKernelExport.closed_not_fiberSplit.{u, v}
theorem closed_not_fiberSplit_becoming_witness : closed_not_fiberSplit_becoming_stmt.{u, v} :=
  fun S₁ S₂ proj P hClosed => @Becoming.Kernel.Modal.closed_not_fiberSplit.{u, v} S₁ S₂ proj P hClosed
theorem closed_not_fiberSplit_equiv :
    closed_not_fiberSplit_wen_stmt.{u, v} ↔ closed_not_fiberSplit_becoming_stmt.{u, v} := by
  have clBridge : ∀ {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (P : S₁ → Prop),
      DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P ↔
      Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) P :=
    fun proj P => closed_congr (fun x y => deq_iff_eq (proj x) (proj y)) P
  constructor
  · intro h S₁ S₂ proj P hClosed hSplit
    exact False.elim (DFalse.rec (fun _ => False) (h S₁ S₂ proj P ((clBridge proj P).mpr hClosed) ((fiberSplit_iff proj P).mpr hSplit)))
  · intro h S₁ S₂ proj P hClosed hSplit
    exact False.elim (h S₁ S₂ proj P ((clBridge proj P).mp hClosed) ((fiberSplit_iff proj P).mp hSplit))

-- 70. closed_iff_not_fiberSplit
def closed_iff_not_fiberSplit_wen_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
    (∀ s, Dec (P s)) →
    DAnd (DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P →
            DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P → DFalse)
         ((DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P → DFalse) →
            DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P)

def closed_iff_not_fiberSplit_becoming_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop) [∀ s, Decidable (P s)],
    Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) P ↔
    ¬ Becoming.Kernel.Modal.FiberSplit proj P

theorem closed_iff_not_fiberSplit_wen_witness : closed_iff_not_fiberSplit_wen_stmt.{u, v} :=
  @DaoliKernelExport.closed_iff_not_fiberSplit.{u, v}
theorem closed_iff_not_fiberSplit_becoming_witness : closed_iff_not_fiberSplit_becoming_stmt.{u, v} :=
  fun S₁ S₂ proj P decP => @Becoming.Kernel.Modal.closed_iff_not_fiberSplit.{u, v} S₁ S₂ proj P decP
theorem closed_iff_not_fiberSplit_equiv :
    closed_iff_not_fiberSplit_wen_stmt.{u, v} ↔ closed_iff_not_fiberSplit_becoming_stmt.{u, v} := by
  have clBridge : ∀ {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (P : S₁ → Prop),
      DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P ↔
      Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) P :=
    fun proj P => closed_congr (fun x y => deq_iff_eq (proj x) (proj y)) P
  have nfBridge : ∀ {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (P : S₁ → Prop),
      (DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P → DFalse) ↔ ¬ Becoming.Kernel.Modal.FiberSplit proj P :=
    fun proj P => ⟨fun h hs => DFalse.rec (fun _ => False) (h ((fiberSplit_iff proj P).mpr hs)),
      fun h hs => False.elim (h ((fiberSplit_iff proj P).mp hs))⟩
  constructor
  · intro h S₁ S₂ proj P decP
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S₁ S₂ proj P (fun s => decOfDecidable (decP s)))
    exact ⟨fun hc => (nfBridge proj P).mp (h1 ((clBridge proj P).mpr hc)),
           fun hn => (clBridge proj P).mp (h2 ((nfBridge proj P).mpr hn))⟩
  · intro h S₁ S₂ proj P decP
    have ⟨h1, h2⟩ := @h S₁ S₂ proj P (fun s => decidableOfDec (decP s))
    exact (dand_iff_and _ _).mpr
      ⟨fun hc => (nfBridge proj P).mpr (h1 ((clBridge proj P).mp hc)),
       fun hn => (clBridge proj P).mpr (h2 ((nfBridge proj P).mp hn))⟩

-- 71. not_closed_iff_not_not_fiberSplit
def not_closed_iff_not_not_fiberSplit_wen_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
    (∀ s, Dec (P s)) →
    DAnd ((DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P → DFalse) →
            (DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P → DFalse) → DFalse)
         (((DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P → DFalse) → DFalse) →
            DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P → DFalse)

def not_closed_iff_not_not_fiberSplit_becoming_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop) [∀ s, Decidable (P s)],
    ¬ Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) P ↔
    ¬¬ Becoming.Kernel.Modal.FiberSplit proj P

theorem not_closed_iff_not_not_fiberSplit_wen_witness : not_closed_iff_not_not_fiberSplit_wen_stmt.{u, v} :=
  @DaoliKernelExport.not_closed_iff_not_not_fiberSplit.{u, v}
theorem not_closed_iff_not_not_fiberSplit_becoming_witness : not_closed_iff_not_not_fiberSplit_becoming_stmt.{u, v} :=
  fun S₁ S₂ proj P decP => @Becoming.Kernel.Modal.not_closed_iff_not_not_fiberSplit.{u, v} S₁ S₂ proj P decP
theorem not_closed_iff_not_not_fiberSplit_equiv :
    not_closed_iff_not_not_fiberSplit_wen_stmt.{u, v} ↔ not_closed_iff_not_not_fiberSplit_becoming_stmt.{u, v} := by
  have ncBridge : ∀ {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (P : S₁ → Prop),
      (DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P → DFalse) ↔
      ¬ Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) P := by
    intro S₁ S₂ proj P
    have clB := closed_congr (fun x y => deq_iff_eq (proj x) (proj y)) P
    exact ⟨fun h hc => DFalse.rec (fun _ => False) (h (clB.mpr hc)), fun h hc => False.elim (h (clB.mp hc))⟩
  have nnfBridge : ∀ {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (P : S₁ → Prop),
      ((DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P → DFalse) → DFalse) ↔
      ¬¬ Becoming.Kernel.Modal.FiberSplit proj P := by
    intro S₁ S₂ proj P
    have nfB : (DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P → DFalse) ↔ ¬ Becoming.Kernel.Modal.FiberSplit proj P :=
      ⟨fun h hs => DFalse.rec (fun _ => False) (h ((fiberSplit_iff proj P).mpr hs)),
       fun h hs => False.elim (h ((fiberSplit_iff proj P).mp hs))⟩
    exact ⟨fun h hn => DFalse.rec (fun _ => False) (h (nfB.mpr hn)), fun h hn => False.elim (h (nfB.mp hn))⟩
  constructor
  · intro h S₁ S₂ proj P decP
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S₁ S₂ proj P (fun s => decOfDecidable (decP s)))
    exact ⟨fun hnc => (nnfBridge proj P).mp (h1 ((ncBridge proj P).mpr hnc)),
           fun hnn => (ncBridge proj P).mp (h2 ((nnfBridge proj P).mpr hnn))⟩
  · intro h S₁ S₂ proj P decP
    have ⟨h1, h2⟩ := @h S₁ S₂ proj P (fun s => decidableOfDec (decP s))
    exact (dand_iff_and _ _).mpr
      ⟨fun hnc => (nnfBridge proj P).mpr (h1 ((ncBridge proj P).mp hnc)),
       fun hnn => (ncBridge proj P).mpr (h2 ((nnfBridge proj P).mp hnn))⟩

-- 72. fiberSplit_iff_not_closed
def fiberSplit_iff_not_closed_wen_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
    (∀ s, Dec (P s)) → (∀ a b : S₂, Dec (DEq.{(v + 1)} S₂ a b)) →
    ∀ (all : DaoliKernelExport.List.{u} S₁), (∀ s, DaoliKernelExport.Mem.{u} S₁ s all) →
    DAnd (DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P →
            DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P → DFalse)
         ((DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P → DFalse) →
            DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P)

def fiberSplit_iff_not_closed_becoming_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop)
    [∀ s, Decidable (P s)] [DecidableEq S₂] {all : _root_.List S₁}, (∀ s, s ∈ all) →
    (Becoming.Kernel.Modal.FiberSplit proj P ↔
     ¬ Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) P)

theorem fiberSplit_iff_not_closed_wen_witness : fiberSplit_iff_not_closed_wen_stmt.{u, v} :=
  @DaoliKernelExport.fiberSplit_iff_not_closed.{u, v}
theorem fiberSplit_iff_not_closed_becoming_witness : fiberSplit_iff_not_closed_becoming_stmt.{u, v} :=
  fun S₁ S₂ proj P decP decEq all hAll =>
    @Becoming.Kernel.Modal.fiberSplit_iff_not_closed.{u, v} S₁ S₂ proj P decP decEq all hAll
theorem fiberSplit_iff_not_closed_equiv :
    fiberSplit_iff_not_closed_wen_stmt.{u, v} ↔ fiberSplit_iff_not_closed_becoming_stmt.{u, v} := by
  have ncBridge : ∀ {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (P : S₁ → Prop),
      (DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P → DFalse) ↔
      ¬ Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) P := by
    intro S₁ S₂ proj P
    have clB := closed_congr (fun x y => deq_iff_eq (proj x) (proj y)) P
    exact ⟨fun h hc => DFalse.rec (fun _ => False) (h (clB.mpr hc)), fun h hc => False.elim (h (clB.mp hc))⟩
  constructor
  · intro h S₁ S₂ proj P decP decEq all hAll
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp
      (h S₁ S₂ proj P (fun s => decOfDecidable (decP s)) (decDeqOfDecEq decEq) (leanToList all)
        (fun s => (mem_iff_leanToList s all).mpr (hAll s)))
    exact ⟨fun hs => (ncBridge proj P).mp (h1 ((fiberSplit_iff proj P).mpr hs)),
           fun hnc => (fiberSplit_iff proj P).mp (h2 ((ncBridge proj P).mpr hnc))⟩
  · intro h S₁ S₂ proj P decP decEq all hAll
    have ⟨h1, h2⟩ := @h S₁ S₂ proj P (fun s => decidableOfDec (decP s)) (decEqOfDecDeq decEq) (listToLean all)
      (fun s => (mem_iff_listToLean s all).mp (hAll s))
    exact (dand_iff_and _ _).mpr
      ⟨fun hs => (ncBridge proj P).mpr (h1 ((fiberSplit_iff proj P).mp hs)),
       fun hnc => (fiberSplit_iff proj P).mpr (h2 ((ncBridge proj P).mp hnc))⟩

-- 73. fiberSplit_map_coarsen
def fiberSplit_map_coarsen_wen_stmt : Prop :=
  ∀ (S₁ : Type u) (Q₁ : Type v) (Q₂ : Type w) (q₁ : S₁ → Q₁) (q₂ : S₁ → Q₂) (P : S₁ → Prop),
    (∀ s t, DEq.{(v + 1)} Q₁ (q₁ s) (q₁ t) → DEq.{(w + 1)} Q₂ (q₂ s) (q₂ t)) →
    DaoliKernelExport.FiberSplit.{u, v} S₁ Q₁ q₁ P → DaoliKernelExport.FiberSplit.{u, w} S₁ Q₂ q₂ P

def fiberSplit_map_coarsen_becoming_stmt : Prop :=
  ∀ (S₁ : Type u) (Q₁ : Type v) (Q₂ : Type w) (q₁ : S₁ → Q₁) (q₂ : S₁ → Q₂) (P : S₁ → Prop),
    (∀ s t, q₁ s = q₁ t → q₂ s = q₂ t) →
    Becoming.Kernel.Modal.FiberSplit q₁ P → Becoming.Kernel.Modal.FiberSplit q₂ P

theorem fiberSplit_map_coarsen_wen_witness : fiberSplit_map_coarsen_wen_stmt.{u, v, w} :=
  @DaoliKernelExport.fiberSplit_map_coarsen.{u, v, w}
theorem fiberSplit_map_coarsen_becoming_witness : fiberSplit_map_coarsen_becoming_stmt.{u, v, w} :=
  fun S₁ Q₁ Q₂ q₁ q₂ P hFactor hSplit =>
    @Becoming.Kernel.Modal.fiberSplit_map_coarsen.{u, v, w} S₁ Q₁ Q₂ q₁ q₂ P hFactor hSplit
theorem fiberSplit_map_coarsen_equiv :
    fiberSplit_map_coarsen_wen_stmt.{u, v, w} ↔ fiberSplit_map_coarsen_becoming_stmt.{u, v, w} := by
  constructor
  · intro h S₁ Q₁ Q₂ q₁ q₂ P hFactor hSplit
    exact (fiberSplit_iff q₂ P).mp (h S₁ Q₁ Q₂ q₁ q₂ P
      (fun s t hq => (deq_iff_eq _ _).mpr (hFactor s t ((deq_iff_eq _ _).mp hq)))
      ((fiberSplit_iff q₁ P).mpr hSplit))
  · intro h S₁ Q₁ Q₂ q₁ q₂ P hFactor hSplit
    exact (fiberSplit_iff q₂ P).mpr (h S₁ Q₁ Q₂ q₁ q₂ P
      (fun s t hq => (deq_iff_eq _ _).mp (hFactor s t ((deq_iff_eq _ _).mpr hq)))
      ((fiberSplit_iff q₁ P).mp hSplit))

-- 74. fiberSplit_refutes_reads_off
def fiberSplit_refutes_reads_off_wen_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
    DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P →
    DaoliKernelExport.Exists.{v + 1} (S₂ → Prop) (fun d => ∀ s, DAnd (P s → d (proj s)) (d (proj s) → P s)) → DFalse

def fiberSplit_refutes_reads_off_becoming_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
    Becoming.Kernel.Modal.FiberSplit proj P → ¬ ∃ d : S₂ → Prop, ∀ s, P s ↔ d (proj s)

theorem fiberSplit_refutes_reads_off_wen_witness : fiberSplit_refutes_reads_off_wen_stmt.{u, v} :=
  @DaoliKernelExport.fiberSplit_refutes_reads_off.{u, v}
theorem fiberSplit_refutes_reads_off_becoming_witness : fiberSplit_refutes_reads_off_becoming_stmt.{u, v} :=
  fun S₁ S₂ proj P hSplit => @Becoming.Kernel.Modal.fiberSplit_refutes_reads_off.{u, v} S₁ S₂ proj P hSplit
theorem fiberSplit_refutes_reads_off_equiv :
    fiberSplit_refutes_reads_off_wen_stmt.{u, v} ↔ fiberSplit_refutes_reads_off_becoming_stmt.{u, v} := by
  have exBridge : ∀ {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (P : S₁ → Prop),
      DaoliKernelExport.Exists.{v + 1} (S₂ → Prop) (fun d => ∀ s, DAnd (P s → d (proj s)) (d (proj s) → P s)) ↔
      ∃ d : S₂ → Prop, ∀ s, P s ↔ d (proj s) := by
    intro S₁ S₂ proj P
    constructor
    · intro h
      rcases (dexists_iff_exists _).mp h with ⟨d, hd⟩
      exact ⟨d, fun s => dand_to_iff (hd s)⟩
    · intro ⟨d, hd⟩
      exact DaoliKernelExport.Exists.mk d (fun s => iff_to_dand (hd s))
  constructor
  · intro h S₁ S₂ proj P hSplit hRead
    exact False.elim (DFalse.rec (fun _ => False) (h S₁ S₂ proj P ((fiberSplit_iff proj P).mpr hSplit) ((exBridge proj P).mpr hRead)))
  · intro h S₁ S₂ proj P hSplit hRead
    exact False.elim (h S₁ S₂ proj P ((fiberSplit_iff proj P).mp hSplit) ((exBridge proj P).mp hRead))

-- 75. fiberSplit_refutes_closed_cert
def fiberSplit_refutes_closed_cert_wen_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
    DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P →
    ∀ (cert : S₁ → Prop),
    DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) cert →
    DAnd (∀ s, P s → cert s) (∀ s, cert s → P s) → DFalse

def fiberSplit_refutes_closed_cert_becoming_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
    Becoming.Kernel.Modal.FiberSplit proj P →
    ∀ (cert : S₁ → Prop),
    Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) cert →
    ¬ ((∀ s, P s → cert s) ∧ (∀ s, cert s → P s))

theorem fiberSplit_refutes_closed_cert_wen_witness : fiberSplit_refutes_closed_cert_wen_stmt.{u, v} :=
  @DaoliKernelExport.fiberSplit_refutes_closed_cert.{u, v}
theorem fiberSplit_refutes_closed_cert_becoming_witness : fiberSplit_refutes_closed_cert_becoming_stmt.{u, v} :=
  fun S₁ S₂ proj P hSplit cert hClosed =>
    @Becoming.Kernel.Modal.fiberSplit_refutes_closed_cert.{u, v} S₁ S₂ proj P hSplit cert hClosed
theorem fiberSplit_refutes_closed_cert_equiv :
    fiberSplit_refutes_closed_cert_wen_stmt.{u, v} ↔ fiberSplit_refutes_closed_cert_becoming_stmt.{u, v} := by
  have clBridge : ∀ {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (cert : S₁ → Prop),
      DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) cert ↔
      Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) cert :=
    fun proj cert => closed_congr (fun x y => deq_iff_eq (proj x) (proj y)) cert
  constructor
  · intro h S₁ S₂ proj P hSplit cert hClosed hAg
    exact False.elim (DFalse.rec (fun _ => False) (h S₁ S₂ proj P ((fiberSplit_iff proj P).mpr hSplit) cert ((clBridge proj cert).mpr hClosed) ((dand_iff_and _ _).mpr hAg)))
  · intro h S₁ S₂ proj P hSplit cert hClosed hAg
    exact False.elim (h S₁ S₂ proj P ((fiberSplit_iff proj P).mp hSplit) cert ((clBridge proj cert).mp hClosed) ((dand_iff_and _ _).mp hAg))

-- Axiom audit across all 75 structural ↔ equivalences and witnesses
#print axioms box_mono_equiv
#print axioms box_antitone_rel_equiv
#print axioms closed_iff_respects_equiv
#print axioms closed_antitone_rel_equiv
#print axioms closed_iff_process_invariant_equiv
#print axioms respecting_reads_alike_equiv
#print axioms Closed_not_entails_equiv
#print axioms Closed_cannot_entail_equiv
#print axioms factorizing_cert_iff_closed_equiv
#print axioms agree_refutes_closed_cert_equiv
#print axioms widening_preserves_closed_equiv
#print axioms widening_pair_breaks_agree_equiv
#print axioms widening_refines_separates_equiv
#print axioms merged_reads_alike_equiv
#print axioms judge_alike_on_equiv
#print axioms merged_refutes_judge_equiv
#print axioms realized_judge_exact_equiv
#print axioms fiberDecode_exact_iff_equiv
#print axioms reads_off_iff_fibers_equiv
#print axioms quotRel_functional_iff_equiv
#print axioms exactSummary_iff_fibers_equiv
#print axioms exactSummary_iff_closed_fibers_equiv
#print axioms realized_quotient_exists_iff_equiv
#print axioms paramIndep_iff_closed_equiv
#print axioms paramIndep_of_dynamics_equiv
#print axioms ParamIndep_admits_rival_equiv
#print axioms ParamIndep_not_entails_equiv
#print axioms ParamIndep_not_entails_dep_equiv
#print axioms ParamIndep_cannot_entail_equiv
#print axioms ParamIndep_cannot_entail_dep_equiv
#print axioms ParamIndep_entails_iff_universal_equiv
#print axioms ParamIndep_entails_iff_universal_at_dep_equiv
#print axioms ParamIndep_implies_target_equiv
#print axioms ParamIndep_not_strictly_weaker_equiv
#print axioms ParamIndep_iff_of_weaker_equiv
#print axioms gfp_greatest_equiv
#print axioms gfp_postfixed_equiv
#print axioms gfp_prefixed_equiv
#print axioms gfp_fixed_equiv
#print axioms gfp_mono_equiv
#print axioms guardBoxOp_mono_equiv
#print axioms postFixed_guardBoxOp_iff_equiv
#print axioms soundFor_iff_postFixed_equiv
#print axioms SoundFor_within_best_equiv
#print axioms best_soundFor_equiv
#print axioms SoundFor_refuses_blurred_equiv
#print axioms postFixed_trace_preserved_equiv
#print axioms gfp_step_viability_equiv
#print axioms gfp_step_viability_iff_cert_equiv
#print axioms closed_iff_postFixed_equiv
#print axioms closed_not_entails_of_respecting_equiv
#print axioms diamond_mono_equiv
#print axioms diamond_mono_rel_equiv
#print axioms box_not_diamond_not_equiv
#print axioms lfp_least_equiv
#print axioms lfp_prefixed_equiv
#print axioms lfp_postfixed_equiv
#print axioms lfp_fixed_equiv
#print axioms lfp_mono_equiv
#print axioms lfp_box_not_gfp_diamond_equiv
#print axioms lfp_force_not_gfp_avoid_equiv
#print axioms relClosure_refl_equiv
#print axioms relClosure_step_equiv
#print axioms relClosure_trans_equiv
#print axioms not_not_relClosure_of_le_equiv
#print axioms lfp_box_nonrecurrent_equiv
#print axioms lfp_box_closure_nonrecurrent_equiv
#print axioms not_closed_of_fiberSplit_equiv
#print axioms closed_not_fiberSplit_equiv
#print axioms closed_iff_not_fiberSplit_equiv
#print axioms not_closed_iff_not_not_fiberSplit_equiv
#print axioms fiberSplit_iff_not_closed_equiv
#print axioms fiberSplit_map_coarsen_equiv
#print axioms fiberSplit_refutes_reads_off_equiv
#print axioms fiberSplit_refutes_closed_cert_equiv
#print axioms gfp_step_viability_wen_witness
#print axioms gfp_step_viability_becoming_witness
#print axioms lfp_box_nonrecurrent_wen_witness
#print axioms lfp_box_nonrecurrent_becoming_witness
#print axioms fiberSplit_iff_not_closed_wen_witness
#print axioms fiberSplit_iff_not_closed_becoming_witness

end WenEquivalence.Modal
