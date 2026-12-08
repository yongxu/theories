import Becoming.Kernel.Modal
import Becoming.Kernel.PredicateIteration
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched
import Becoming.Kernel.FiniteCounting
import WenCoreExport.P2PersistenceExport

set_option autoImplicit false

namespace WenCoreEquiv.P2Persistence

open DaoliKernelExport

universe u v w z q v₁ w₁ z₁ v₂ w₂ z₂

/-!
Pure `Init`-only (axiom-free, hole-free, zero `propext`/`funext`/`simp`) equivalence bridge
between `Becoming.Kernel.{Modal,PredicateIteration,DissipativeOpen,Enriched,FiniteCounting}`
and `WenCoreExport/P2PersistenceExport.lean` (`二存耗.wen`, all 27 Pillar 2 mother theorems).
-/

-- ============================================================================
-- 1. Core Data, Modal, Iteration, Dissipative, Enriched & CutAt Bridges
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

theorem pred_eq_pred (n : DNat) : natOfDn (p2_pred n) = Nat.pred (natOfDn n) := by
  cases n <;> rfl

theorem sub_eq_sub (a b : DNat) : natOfDn (p2_sub a b) = natOfDn a - natOfDn b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change natOfDn (p2_pred (p2_sub a b)) = natOfDn a - (natOfDn b + 1)
    rw [pred_eq_pred, ih]
    rfl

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

theorem dlt_iff_lt_dn (a b : DNat) : Lt a b ↔ natOfDn a < natOfDn b :=
  dle_iff_le_dn (DNat.succ a) b

theorem dlt_iff_lt (a b : Nat) : Lt (dnOfNat a) (dnOfNat b) ↔ a < b :=
  dle_iff_le (a + 1) b

theorem deq_iff_eq {α : Sort _} (a b : α) : DEq α a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by cases h; exact DEq.refl⟩

theorem dfalse_iff_false : DFalse ↔ False :=
  ⟨fun h => (nomatch h), fun h => False.elim h⟩

theorem dtrue_iff_true : DTrue ↔ True :=
  ⟨fun _ => True.intro, fun _ => DTrue.intro⟩

theorem dnot_iff_not (A : Prop) : (A → DFalse) ↔ ¬ A :=
  ⟨fun h a => DFalse.rec (fun _ => False) (h a), fun h a => False.elim (h a)⟩

theorem dand_iff_and (P Q : Prop) : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => by cases h with | conj hp hq => exact ⟨hp, hq⟩,
   fun ⟨hp, hq⟩ => DAnd.conj hp hq⟩

theorem dexists_iff_exists {α : Sort _} (P : α → Prop) :
    DaoliKernelExport.Exists α P ↔ _root_.Exists P :=
  ⟨fun h => by cases h with | mk x hx => exact ⟨x, hx⟩,
   fun ⟨x, hx⟩ => DaoliKernelExport.Exists.mk x hx⟩

def unitToLean : DaoliKernelExport.Unit → _root_.Unit
  | DaoliKernelExport.Unit.star => ()

def unitOfLean : _root_.Unit → DaoliKernelExport.Unit
  | () => DaoliKernelExport.Unit.star

noncomputable def prodToLean {A : Type u} {B : Type v} (p : DaoliKernelExport.Prod.{u, v} A B) : A × B :=
  (DaoliKernelExport.Prod.fst.{u, v} A B p, DaoliKernelExport.Prod.snd.{u, v} A B p)

noncomputable def leanToProd {A : Type u} {B : Type v} (p : A × B) : DaoliKernelExport.Prod.{u, v} A B :=
  DaoliKernelExport.Prod.mk p.1 p.2

noncomputable def listToLean {A : Type u} : DaoliKernelExport.List.{u} A → _root_.List A
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons hd tl => hd :: listToLean tl

noncomputable def leanToList {A : Type u} : _root_.List A → DaoliKernelExport.List.{u} A
  | [] => DaoliKernelExport.List.nil
  | hd :: tl => DaoliKernelExport.List.cons hd (leanToList tl)

noncomputable def listMapToLean {A : Type u} {B : Type v} (f : A → B) :
    DaoliKernelExport.List.{u} A → _root_.List B
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons hd tl => f hd :: listMapToLean f tl

noncomputable def listMapOfLean {A : Type u} {B : Type v} (f : A → B) :
    _root_.List A → DaoliKernelExport.List.{v} B
  | [] => DaoliKernelExport.List.nil
  | hd :: tl => DaoliKernelExport.List.cons (f hd) (listMapOfLean f tl)

theorem length_leanToList {A : Type u} :
    ∀ xs : _root_.List A, natOfDn (length.{u} A (leanToList xs)) = xs.length
  | [] => rfl
  | _ :: tl => congrArg Nat.succ (length_leanToList tl)

theorem length_leanToList_dn {A : Type u} (xs : _root_.List A) :
    length.{u} A (leanToList xs) = dnOfNat xs.length :=
  natOfDn_inj ((length_leanToList xs).trans (nat_roundtrip xs.length).symm)

theorem length_listToLean {A : Type u} :
    ∀ xs : DaoliKernelExport.List.{u} A, natOfDn (length.{u} A xs) = (listToLean xs).length
  | DaoliKernelExport.List.nil => rfl
  | DaoliKernelExport.List.cons _ tl => congrArg Nat.succ (length_listToLean tl)

theorem mem_leanToList_iff {A : Type u} (x : A) :
    ∀ xs : _root_.List A, Mem.{u} A x (leanToList xs) ↔ x ∈ xs
  | [] => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | hd :: tl =>
    ⟨fun h => match h with
      | Mem.head _ => .head _
      | Mem.tail _ _ h' => .tail _ ((mem_leanToList_iff x tl).mp h'),
     fun h => match h with
      | .head _ => Mem.head _
      | .tail _ h' => Mem.tail _ _ ((mem_leanToList_iff x tl).mpr h')⟩

theorem mem_listToLean_iff {A : Type u} (x : A) :
    ∀ xs : DaoliKernelExport.List.{u} A, Mem.{u} A x xs ↔ x ∈ listToLean xs
  | DaoliKernelExport.List.nil => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | DaoliKernelExport.List.cons hd tl =>
    ⟨fun h => match h with
      | Mem.head _ => .head _
      | Mem.tail _ _ h' => .tail _ ((mem_listToLean_iff x tl).mp h'),
     fun h => match h with
      | .head _ => Mem.head _
      | .tail _ h' => Mem.tail _ _ ((mem_listToLean_iff x tl).mpr h')⟩

noncomputable def procToLean {S : Type u} {A : Type v}
    (P : DaoliKernelExport.Process.{u, v} S A) : Generative.Process S A :=
  ⟨fun s a t => Process.step.{u, v} S A P s a t⟩

noncomputable def leanToProc {S : Type u} {A : Type v}
    (P : Generative.Process S A) : DaoliKernelExport.Process.{u, v} S A :=
  DaoliKernelExport.Process.mk P.step

theorem trace_toLean {S : Type u} {A : Type v} (P : Generative.Process S A)
    {s t : S} {as : DaoliKernelExport.List.{v} A}
    (h : DaoliKernelExport.Trace.{u, v} S A (leanToProc P) s as t) :
    Generative.Trace P s (listToLean as) t := by
  induction h with
  | nil s0 => exact .nil s0
  | cons _ _ _ _ _ hSt _ ih => exact .cons hSt ih

theorem trace_ofLean {S : Type u} {A : Type v} (P : Generative.Process S A)
    {s t : S} {as : _root_.List A} (h : Generative.Trace P s as t) :
    DaoliKernelExport.Trace.{u, v} S A (leanToProc P) s (leanToList as) t := by
  induction h with
  | nil s0 => exact DaoliKernelExport.Trace.nil s0
  | cons hSt _ ih => exact DaoliKernelExport.Trace.cons _ _ _ _ _ hSt ih

theorem stepRel_iff {S : Type u} {A : Type v} (P : Generative.Process S A) (s t : S) :
    StepRel.{u, v} S A (leanToProc P) s t ↔ Becoming.Kernel.Modal.procStepRel P s t :=
  ⟨fun h => let ⟨a, ha⟩ := (dexists_iff_exists _).mp h; ⟨a, ha⟩,
   fun ⟨a, ha⟩ => DaoliKernelExport.Exists.mk a ha⟩

theorem gfp_iff {S : Type u} (F : (S → Prop) → S → Prop) (x : S) :
    Gfp.{u} S F x ↔ Becoming.Kernel.Modal.Gfp F x :=
  ⟨fun h => let ⟨K, hK⟩ := (dexists_iff_exists _).mp h; let ⟨hP, hKx⟩ := (dand_iff_and _ _).mp hK; ⟨K, hP, hKx⟩,
   fun ⟨K, hP, hKx⟩ => DaoliKernelExport.Exists.mk K ((dand_iff_and _ _).mpr ⟨hP, hKx⟩)⟩

theorem gfp_guardBox_iff {S : Type u} {A : Type v} (P : Generative.Process S A)
    (guard : S → Prop) (s : S) :
    Gfp.{u} S (guardBoxOp.{u} S (StepRel.{u, v} S A (leanToProc P)) guard) s ↔
      Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) s := by
  constructor
  · intro h
    have ⟨K, hK⟩ := (dexists_iff_exists _).mp h
    have ⟨hPF, hKs⟩ := (dand_iff_and _ _).mp hK
    refine ⟨K, ?_, hKs⟩
    intro x hx
    have hStep := (dand_iff_and _ _).mp (hPF x hx)
    exact ⟨hStep.1, fun y hy => hStep.2 y ((stepRel_iff P x y).mpr hy)⟩
  · intro ⟨K, hPF, hKs⟩
    refine DaoliKernelExport.Exists.mk K ((dand_iff_and _ _).mpr ⟨?_, hKs⟩)
    intro x hx
    exact (dand_iff_and _ _).mpr ⟨(hPF x hx).1, fun y hy => (hPF x hx).2 y ((stepRel_iff P x y).mp hy)⟩

theorem postFixed_guardBox_iff {S : Type u} {A : Type v} (P : Generative.Process S A)
    (guard K : S → Prop) :
    PostFixed.{u} S (guardBoxOp.{u} S (StepRel.{u, v} S A (leanToProc P)) guard) K ↔
      Becoming.Kernel.Modal.PostFixed (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) K :=
  ⟨fun h x hx => let hS := (dand_iff_and _ _).mp (h x hx); ⟨hS.1, fun y hy => hS.2 y ((stepRel_iff P x y).mpr hy)⟩,
   fun h x hx => (dand_iff_and _ _).mpr ⟨(h x hx).1, fun y hy => (h x hx).2 y ((stepRel_iff P x y).mp hy)⟩⟩

theorem relClosure_iff {S : Type u} (Q : S → S → Prop) (x y : S) :
    relClosure.{u} S Q x y ↔ Becoming.Kernel.Modal.relClosure Q x y :=
  ⟨fun h P hC hx => h P hC hx, fun h P hC hx => h P hC hx⟩

theorem seqRel_iff {S : Type u} (Q F : S → S → Prop) (x z : S) :
    seqRel.{u} S (relClosure.{u} S Q) F x z ↔
      Becoming.Kernel.Modal.seqRel (Becoming.Kernel.Modal.relClosure Q) F x z :=
  ⟨fun h => let ⟨y, hy⟩ := (dexists_iff_exists _).mp h; let ⟨h1, h2⟩ := (dand_iff_and _ _).mp hy
     ⟨y, (relClosure_iff Q x y).mp h1, h2⟩,
   fun ⟨y, h1, h2⟩ => DaoliKernelExport.Exists.mk y ((dand_iff_and _ _).mpr ⟨(relClosure_iff Q x y).mpr h1, h2⟩)⟩

theorem box_seqRel_iff {S : Type u} (Q F : S → S → Prop) (K : S → Prop) (x : S) :
    Box.{u} S (seqRel.{u} S (relClosure.{u} S Q) F) K x ↔
      Becoming.Kernel.Modal.Box (Becoming.Kernel.Modal.seqRel (Becoming.Kernel.Modal.relClosure Q) F) K x :=
  ⟨fun h y hy => h y ((seqRel_iff Q F x y).mpr hy),
   fun h y hy => h y ((seqRel_iff Q F x y).mp hy)⟩

def monoToWen {S : Type u} {F : (S → Prop) → S → Prop}
    (hM : Becoming.Iteration.MonotoneStep F) : MonotoneStep.{u} S F :=
  fun _ _ hSub x hx => hM hSub x hx

def monoToLean {S : Type u} {F : (S → Prop) → S → Prop}
    (hM : MonotoneStep.{u} S F) : Becoming.Iteration.MonotoneStep F :=
  fun {_ _} hSub x hx => hM _ _ hSub x hx

theorem iter_dn_iff {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop}
    (hMono : MonotoneStep.{u} S Φ) : ∀ (n : Nat) (y : S),
    iter.{u} S Φ V₀ (dnOfNat n) y ↔ Becoming.Iteration.iter Φ V₀ n y
  | 0, _ => Iff.rfl
  | n + 1, y =>
    ⟨fun h => hMono _ _ (fun t => (iter_dn_iff hMono n t).mp) y h,
     fun h => hMono _ _ (fun t => (iter_dn_iff hMono n t).mpr) y h⟩

theorem iter_nat_iff {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop}
    (hMono : MonotoneStep.{u} S Φ) (n : DNat) (y : S) :
    iter.{u} S Φ V₀ n y ↔ Becoming.Iteration.iter Φ V₀ (natOfDn n) y := by
  have h := @iter_dn_iff.{u} S Φ V₀ hMono (natOfDn n) y
  rw [dnat_roundtrip] at h
  exact h

theorem commutes_iff {S : Type u} {Ψ : (S → Prop) → S → Prop} {G₁ G₂ : Prop}
    (hMono : MonotoneStep.{u} S Ψ) (hG : G₁ ↔ G₂) :
    CommutesWithImplication.{u} S Ψ G₁ ↔ Becoming.Iteration.CommutesWithImplication Ψ G₂ :=
  ⟨fun h W z hStep hNot =>
     hG.mp (h W z (hMono (fun t => (W t → G₂) → G₂) (fun t => (W t → G₁) → G₁)
       (fun _ f hw => hG.mpr (f (fun w => hG.mp (hw w)))) z hStep)
       fun hw => hG.mpr (hNot hw)),
   fun h W z hStep hNot =>
     hG.mpr (h W z (hMono (fun t => (W t → G₁) → G₁) (fun t => (W t → G₂) → G₂)
       (fun _ f hw => hG.mp (f (fun w => hG.mpr (hw w)))) z hStep)
       fun hw => hG.mp (hNot hw))⟩

theorem givesStep_iff {S : Type u} {Ψ : (S → Prop) → S → Prop} {G₁ G₂ : Prop}
    {X₁ X₂ : S → Prop} (hMono : MonotoneStep.{u} S Ψ) (hG : G₁ ↔ G₂)
    (hX : ∀ t, X₁ t ↔ X₂ t) (z : S) :
    givesStep.{u} S Ψ G₁ X₁ z ↔ Becoming.Iteration.givesStep Ψ G₂ X₂ z :=
  ⟨fun h k => hG.mp (h (hMono (fun t => X₂ t → G₂) (fun t => X₁ t → G₁)
      (fun t f hx => hG.mpr (f ((hX t).mp hx))) z k)),
   fun h k => hG.mpr (h (hMono (fun t => X₁ t → G₁) (fun t => X₂ t → G₂)
      (fun t f hx => hG.mp (f ((hX t).mpr hx))) z k))⟩

def mkScale {V : Type u} (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (hr : ∀ a, le0 a a) (ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d)) :
    Becoming.Kernel.DissipativeOpen.OrderedScale V where
  zero := z0
  add := ad
  le := le0
  le_refl := hr
  le_trans := fun h1 h2 => ht _ _ _ h1 h2
  zero_add := fun a => (deq_iff_eq _ _).mp (hza a)
  add_zero := fun a => (deq_iff_eq _ _).mp (haz a)
  add_le_add := fun h1 h2 => ha _ _ _ _ h1 h2

def mkDiss {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V)
    {X : Type v} {U : Type w} {Y : Type z}
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → V) (ir orr : U → Y → V)
    (hd : IsDissipative.{u, v, w, z} V M.add M.le X U Y st ot sg ir orr) :
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y where
  step := st
  out := ot
  storage := sg
  inRate := ir
  outRate := orr
  dissipative := hd

theorem scaleSum_steps_dn {V : Type u} (z0 : V) (ad : V → V → V) (f : Nat → V)
    (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) (hz : M.zero = z0) (ha : M.add = ad) :
    ∀ (n S : Nat),
      scaleSum.{u, 0} V z0 ad DNat (p2_steps (dnOfNat S) (dnOfNat n)) (fun k => f (natOfDn k)) =
        M.sum (Becoming.steps S n) f
  | 0, _ => hz.symm
  | n + 1, S => by
    change ad (f (natOfDn (dnOfNat S)))
        (scaleSum.{u, 0} V z0 ad DNat (p2_steps (dnOfNat (S + 1)) (dnOfNat n)) (fun k => f (natOfDn k))) =
      M.add (f S) (M.sum (Becoming.steps (S + 1) n) f)
    rw [nat_roundtrip, ha]
    exact congrArg (ad (f S)) (scaleSum_steps_dn z0 ad f M hz ha n (S + 1))

theorem scaleSum_steps_nat {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V)
    (f : DNat → V) : ∀ (n S : Nat),
    scaleSum.{u, 0} V M.zero M.add DNat (p2_steps (dnOfNat S) (dnOfNat n)) f =
      M.sum (Becoming.steps S n) (fun k => f (dnOfNat k))
  | 0, _ => rfl
  | n + 1, S => congrArg (M.add (f (dnOfNat S))) (scaleSum_steps_nat M f n (S + 1))

theorem scaleSum_leanToList {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V)
    {ι : Type q} (f : ι → V) : ∀ (xs : _root_.List ι),
    scaleSum.{u, q} V M.zero M.add ι (leanToList xs) f = M.sum xs f
  | [] => rfl
  | j :: tl => congrArg (M.add (f j)) (scaleSum_leanToList M f tl)

theorem scaleSum_listToLean {V : Type u} (z0 : V) (ad : V → V → V)
    (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) (hz : M.zero = z0) (ha : M.add = ad)
    {ι : Type q} (f : ι → V) : ∀ (xs : DaoliKernelExport.List.{q} ι),
    scaleSum.{u, q} V z0 ad ι xs f = M.sum (listToLean xs) f
  | DaoliKernelExport.List.nil => hz.symm
  | DaoliKernelExport.List.cons j tl => by
    change ad (f j) (scaleSum.{u, q} V z0 ad ι tl f) = M.add (f j) (M.sum (listToLean tl) f)
    rw [ha]
    exact congrArg (ad (f j)) (scaleSum_listToLean z0 ad M hz ha f tl)

theorem detProc_gfp_iff {S : Type v} (st : S → S) (vb : S → Prop) (s : S) :
    Gfp.{v} S (guardBoxOp.{v} S
        (StepRel.{v, 0} S DaoliKernelExport.Unit
          (DaoliKernelExport.Process.mk (fun u0 _ t => DEq.{v + 1} S t (st u0)))) vb) s ↔
      Becoming.Kernel.Modal.Gfp
        (Becoming.Kernel.Modal.guardBoxOp
          (Becoming.Kernel.Modal.procStepRel (A := _root_.Unit) ⟨fun u0 _ t => t = st u0⟩) vb) s := by
  constructor
  · intro h
    have ⟨K, hK⟩ := (dexists_iff_exists _).mp h
    have ⟨hPF, hKs⟩ := (dand_iff_and _ _).mp hK
    refine ⟨K, ?_, hKs⟩
    intro x hx
    have hS := (dand_iff_and _ _).mp (hPF x hx)
    refine ⟨hS.1, fun y ⟨_, hEq⟩ => hS.2 y (DaoliKernelExport.Exists.mk DaoliKernelExport.Unit.star ((deq_iff_eq _ _).mpr hEq))⟩
  · intro ⟨K, hPF, hKs⟩
    refine DaoliKernelExport.Exists.mk K ((dand_iff_and _ _).mpr ⟨?_, hKs⟩)
    intro x hx
    refine (dand_iff_and _ _).mpr ⟨(hPF x hx).1, fun y hy => ?_⟩
    have ⟨_, hEq⟩ := (dexists_iff_exists _).mp hy
    exact (hPF x hx).2 y ⟨(), (deq_iff_eq _ _).mp hEq⟩

theorem antitoneNat_dn_iff (Rec : Nat → Prop) :
    AntitoneNat (fun t => Rec (natOfDn t)) ↔ Becoming.Kernel.FiniteCounting.AntitoneNat Rec :=
  ⟨fun h m n hLe hRec => by
     have h0 := h (dnOfNat m) (dnOfNat n) (dnatLe_of_natLe hLe) (by dsimp only; rw [nat_roundtrip]; exact hRec)
     dsimp only at h0
     rw [nat_roundtrip] at h0
     exact h0,
   fun h m n hLe hRec => h (natLe_of_dnatLe hLe) hRec⟩

theorem antitoneNat_nat_iff (Rec : DNat → Prop) :
    AntitoneNat Rec ↔ Becoming.Kernel.FiniteCounting.AntitoneNat (fun t => Rec (dnOfNat t)) :=
  ⟨fun h m n hLe hRec => h (dnOfNat m) (dnOfNat n) (dnatLe_of_natLe hLe) hRec,
   fun h m n hLe hRec => by
     have h0 := h (natLe_of_dnatLe hLe) (by dsimp only; rw [dnat_roundtrip]; exact hRec)
     dsimp only at h0
     rw [dnat_roundtrip] at h0
     exact h0⟩

theorem cutAt_dn_iff (Rec : Nat → Prop) (N : Nat) :
    CutAt (fun t => Rec (natOfDn t)) (dnOfNat N) ↔ Becoming.Kernel.FiniteCounting.CutAt Rec N :=
  ⟨fun h =>
     let ⟨hNot, hLt⟩ := (dand_iff_and _ _).mp h
     ⟨fun hR => (dfalse_iff_false).mp (hNot (by change Rec (natOfDn (dnOfNat N)); rw [nat_roundtrip]; exact hR)),
      fun n hn => by
        have h0 := hLt (dnOfNat n) ((dlt_iff_lt n N).mpr hn)
        dsimp only at h0
        rw [nat_roundtrip] at h0
        exact h0⟩,
   fun ⟨hNot, hLt⟩ =>
     (dand_iff_and _ _).mpr
       ⟨fun hR => (dfalse_iff_false).mpr (hNot (by change Rec (natOfDn (dnOfNat N)) at hR; rw [nat_roundtrip] at hR; exact hR)),
        fun n hn => hLt (natOfDn n) (by have h0 := (dlt_iff_lt_dn _ _).mp hn; change natOfDn n < natOfDn (dnOfNat N) at h0; rw [nat_roundtrip] at h0; exact h0)⟩⟩

theorem cutAt_nat_iff (Rec : DNat → Prop) (N : DNat) :
    CutAt Rec N ↔ Becoming.Kernel.FiniteCounting.CutAt (fun t => Rec (dnOfNat t)) (natOfDn N) :=
  ⟨fun h =>
     let ⟨hNot, hLt⟩ := (dand_iff_and _ _).mp h
     ⟨fun hR => (dfalse_iff_false).mp (hNot (by change Rec (dnOfNat (natOfDn N)) at hR; rw [dnat_roundtrip] at hR; exact hR)),
      fun n hn => hLt (dnOfNat n) (by apply (dlt_iff_lt_dn _ _).mpr; change natOfDn (dnOfNat n) < natOfDn N; rw [nat_roundtrip]; exact hn)⟩,
   fun ⟨hNot, hLt⟩ =>
     (dand_iff_and _ _).mpr
       ⟨fun hR => (dfalse_iff_false).mpr (hNot (by change Rec (dnOfNat (natOfDn N)); rw [dnat_roundtrip]; exact hR)),
        fun n hn => by
          have h0 := hLt (natOfDn n) ((dlt_iff_lt_dn _ _).mp hn)
          change Rec (dnOfNat (natOfDn n)) at h0
          rw [dnat_roundtrip] at h0
          exact h0⟩⟩

-- ============================================================================
-- 2. Section 1: Modal Gfp / Lfp Mother Theorems (13 theorems)
-- ============================================================================

-- (1) gfp_greatest
def gfp_greatest_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → S → Prop) (K : S → Prop),
    PostFixed.{u} S F K → ∀ x, K x → Gfp.{u} S F x

def gfp_greatest_becoming_stmt : Prop :=
  ∀ {S : Type u} {F : (S → Prop) → S → Prop} {K : S → Prop},
    Becoming.Kernel.Modal.PostFixed F K → ∀ x, K x → Becoming.Kernel.Modal.Gfp F x

theorem gfp_greatest_wen_witness : gfp_greatest_wen_stmt.{u} :=
  @DaoliKernelExport.gfp_greatest.{u}

theorem gfp_greatest_becoming_witness : gfp_greatest_becoming_stmt.{u} :=
  fun {_ _ _} hPF x hx => Becoming.Kernel.Modal.gfp_greatest hPF x hx

theorem gfp_greatest_equiv : gfp_greatest_wen_stmt.{u} ↔ gfp_greatest_becoming_stmt.{u} :=
  ⟨fun hWen S F K hPF x hx => (gfp_iff F x).mp (hWen S F K hPF x hx),
   fun hBec _S F _K hPF x hx => (gfp_iff F x).mpr (hBec hPF x hx)⟩

-- (2) gfp_postfixed
def gfp_postfixed_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → S → Prop), MonotoneOp.{u} S F → PostFixed.{u} S F (Gfp.{u} S F)

def gfp_postfixed_becoming_stmt : Prop :=
  ∀ {S : Type u} {F : (S → Prop) → S → Prop},
    Becoming.Kernel.Modal.MonotoneOp F → Becoming.Kernel.Modal.PostFixed F (Becoming.Kernel.Modal.Gfp F)

theorem gfp_postfixed_wen_witness : gfp_postfixed_wen_stmt.{u} :=
  @DaoliKernelExport.gfp_postfixed.{u}

theorem gfp_postfixed_becoming_witness : gfp_postfixed_becoming_stmt.{u} :=
  fun {_ _} hM => Becoming.Kernel.Modal.gfp_postfixed hM

theorem gfp_postfixed_equiv : gfp_postfixed_wen_stmt.{u} ↔ gfp_postfixed_becoming_stmt.{u} :=
  ⟨fun hWen S F hM x hx => hM _ _ (fun y hy => (gfp_iff F y).mp hy) x (hWen S F hM x ((gfp_iff F x).mpr hx)),
   fun hBec _S F hM x hx => hM _ _ (fun y hy => (gfp_iff F y).mpr hy) x (hBec hM x ((gfp_iff F x).mp hx))⟩

-- (3) gfp_prefixed
def gfp_prefixed_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → S → Prop), MonotoneOp.{u} S F → ∀ x, F (Gfp.{u} S F) x → Gfp.{u} S F x

def gfp_prefixed_becoming_stmt : Prop :=
  ∀ {S : Type u} {F : (S → Prop) → S → Prop},
    Becoming.Kernel.Modal.MonotoneOp F → ∀ x, F (Becoming.Kernel.Modal.Gfp F) x → Becoming.Kernel.Modal.Gfp F x

theorem gfp_prefixed_wen_witness : gfp_prefixed_wen_stmt.{u} :=
  @DaoliKernelExport.gfp_prefixed.{u}

theorem gfp_prefixed_becoming_witness : gfp_prefixed_becoming_stmt.{u} :=
  fun {_ _} hM x hx => Becoming.Kernel.Modal.gfp_prefixed hM x hx

theorem gfp_prefixed_equiv : gfp_prefixed_wen_stmt.{u} ↔ gfp_prefixed_becoming_stmt.{u} :=
  ⟨fun hWen S F hM x hx => (gfp_iff F x).mp (hWen S F hM x (hM _ _ (fun y hy => (gfp_iff F y).mpr hy) x hx)),
   fun hBec _S F hM x hx => (gfp_iff F x).mpr (hBec hM x (hM _ _ (fun y hy => (gfp_iff F y).mp hy) x hx))⟩

-- (4) gfp_fixed
def gfp_fixed_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → S → Prop), MonotoneOp.{u} S F →
    ∀ x, DAnd (Gfp.{u} S F x → F (Gfp.{u} S F) x) (F (Gfp.{u} S F) x → Gfp.{u} S F x)

def gfp_fixed_becoming_stmt : Prop :=
  ∀ {S : Type u} {F : (S → Prop) → S → Prop},
    Becoming.Kernel.Modal.MonotoneOp F → ∀ x, Becoming.Kernel.Modal.Gfp F x ↔ F (Becoming.Kernel.Modal.Gfp F) x

theorem gfp_fixed_wen_witness : gfp_fixed_wen_stmt.{u} :=
  @DaoliKernelExport.gfp_fixed.{u}

theorem gfp_fixed_becoming_witness : gfp_fixed_becoming_stmt.{u} :=
  fun {_ _} hM x => Becoming.Kernel.Modal.gfp_fixed hM x

theorem gfp_fixed_equiv : gfp_fixed_wen_stmt.{u} ↔ gfp_fixed_becoming_stmt.{u} :=
  ⟨fun hWen S F hM x =>
    let hRaw := (dand_iff_and _ _).mp (hWen S F hM x)
    ⟨fun h => hM _ _ (fun y hy => (gfp_iff F y).mp hy) x (hRaw.1 ((gfp_iff F x).mpr h)),
     fun h => (gfp_iff F x).mp (hRaw.2 (hM _ _ (fun y hy => (gfp_iff F y).mpr hy) x h))⟩,
   fun hBec _S F hM x =>
    let hRaw := hBec hM x
    (dand_iff_and _ _).mpr
      ⟨fun h => hM _ _ (fun y hy => (gfp_iff F y).mpr hy) x (hRaw.mp ((gfp_iff F x).mp h)),
       fun h => (gfp_iff F x).mpr (hRaw.mpr (hM _ _ (fun y hy => (gfp_iff F y).mp hy) x h))⟩⟩

-- (5) guardBoxOp_mono
def guardBoxOp_mono_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (guard : S → Prop), MonotoneOp.{u} S (guardBoxOp.{u} S R guard)

def guardBoxOp_mono_becoming_stmt : Prop :=
  ∀ {S : Type u} (R : S → S → Prop) (guard : S → Prop),
    Becoming.Kernel.Modal.MonotoneOp (Becoming.Kernel.Modal.guardBoxOp R guard)

theorem guardBoxOp_mono_wen_witness : guardBoxOp_mono_wen_stmt.{u} :=
  @DaoliKernelExport.guardBoxOp_mono.{u}

theorem guardBoxOp_mono_becoming_witness : guardBoxOp_mono_becoming_stmt.{u} :=
  fun {_} R guard => Becoming.Kernel.Modal.guardBoxOp_mono R guard

theorem guardBoxOp_mono_equiv : guardBoxOp_mono_wen_stmt.{u} ↔ guardBoxOp_mono_becoming_stmt.{u} :=
  ⟨fun hWen S R guard P Q hSub x hx =>
    let h0 := (dand_iff_and _ _).mp (hWen S R guard P Q hSub x ((dand_iff_and _ _).mpr hx))
    ⟨h0.1, h0.2⟩,
   fun hBec _ R guard P Q hSub x hx =>
    let h0 := hBec R guard P Q hSub x ⟨((dand_iff_and _ _).mp hx).1, ((dand_iff_and _ _).mp hx).2⟩
    (dand_iff_and _ _).mpr ⟨h0.1, h0.2⟩⟩

-- (6) postFixed_trace_preserved
def postFixed_trace_preserved_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard K : S → Prop),
    PostFixed.{u} S (guardBoxOp.{u} S (StepRel.{u, v} S A P) guard) K →
    ∀ (s t : S) (as : DaoliKernelExport.List.{v} A), Trace.{u, v} S A P s as t → K s → K t

def postFixed_trace_preserved_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard K : S → Prop},
    Becoming.Kernel.Modal.PostFixed (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) K →
    ∀ {s t : S} {as : _root_.List A}, Generative.Trace P s as t → K s → K t

theorem postFixed_trace_preserved_wen_witness : postFixed_trace_preserved_wen_stmt.{u, v} :=
  fun S A P guard K hPF s t as hTr hs =>
    DaoliKernelExport.postFixed_trace_preserved.{u, v} S A P guard K hPF s t as hTr hs

theorem postFixed_trace_preserved_becoming_witness : postFixed_trace_preserved_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} hPF {_ _ _} hTr hs => Becoming.Kernel.Modal.postFixed_trace_preserved hPF hTr hs

theorem postFixed_trace_preserved_equiv :
    postFixed_trace_preserved_wen_stmt.{u, v} ↔ postFixed_trace_preserved_becoming_stmt.{u, v} :=
  ⟨fun hWen S A P guard K hPF s t as hTr hs =>
    hWen S A (leanToProc P) guard K ((postFixed_guardBox_iff P guard K).mpr hPF) s t (leanToList as) (trace_ofLean P hTr) hs,
   fun hBec _S _A P guard K hPF _s _t _as hTr hs =>
    hBec ((postFixed_guardBox_iff (procToLean P) guard K).mp hPF) (trace_toLean (procToLean P) hTr) hs⟩

-- (7) gfp_trace_invariant
def gfp_trace_invariant_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop) (x : S),
    Gfp.{u} S (guardBoxOp.{u} S (StepRel.{u, v} S A P) guard) x →
    ∀ (x' : S) (us : DaoliKernelExport.List.{v} A), Trace.{u, v} S A P x us x' → guard x'

def gfp_trace_invariant_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard : S → Prop} {s : S},
    Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) s →
    ∀ {t : S} {as : _root_.List A}, Generative.Trace P s as t → guard t

theorem gfp_trace_invariant_wen_witness : gfp_trace_invariant_wen_stmt.{u, v} :=
  @DaoliKernelExport.gfp_trace_invariant.{u, v}

theorem gfp_trace_invariant_becoming_witness : gfp_trace_invariant_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} hG {_ _} hTr => (Becoming.Kernel.Modal.gfp_step_viability _ _ _).mp hG _ ⟨_, hTr⟩

theorem gfp_trace_invariant_equiv :
    gfp_trace_invariant_wen_stmt.{u, v} ↔ gfp_trace_invariant_becoming_stmt.{u, v} :=
  ⟨fun hWen S A P guard s hG t as hTr =>
    hWen S A (leanToProc P) guard s ((gfp_guardBox_iff P guard s).mpr hG) t (leanToList as) (trace_ofLean P hTr),
   fun hBec _S _A P guard x hG _x' _us hTr =>
    hBec ((gfp_guardBox_iff (procToLean P) guard x).mp hG) (trace_toLean (procToLean P) hTr)⟩

-- (8) gfp_step_viability
def gfp_step_viability_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop) (s : S),
    DAnd (Gfp.{u} S (guardBoxOp.{u} S (StepRel.{u, v} S A P) guard) s →
            ∀ t, DaoliKernelExport.Exists.{v + 1} (DaoliKernelExport.List.{v} A) (fun as => Trace.{u, v} S A P s as t) → guard t)
         ((∀ t, DaoliKernelExport.Exists.{v + 1} (DaoliKernelExport.List.{v} A) (fun as => Trace.{u, v} S A P s as t) → guard t) →
            Gfp.{u} S (guardBoxOp.{u} S (StepRel.{u, v} S A P) guard) s)

def gfp_step_viability_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} (P : Generative.Process S A) (guard : S → Prop) (s : S),
    Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) s ↔
      ∀ t, (∃ as, Generative.Trace P s as t) → guard t

theorem gfp_step_viability_wen_witness : gfp_step_viability_wen_stmt.{u, v} :=
  @DaoliKernelExport.gfp_step_viability.{u, v}

theorem gfp_step_viability_becoming_witness : gfp_step_viability_becoming_stmt.{u, v} :=
  fun {_ _} P guard s => Becoming.Kernel.Modal.gfp_step_viability P guard s

theorem gfp_step_viability_equiv :
    gfp_step_viability_wen_stmt.{u, v} ↔ gfp_step_viability_becoming_stmt.{u, v} :=
  ⟨fun hWen S A P guard s =>
    let hRaw := (dand_iff_and _ _).mp (hWen S A (leanToProc P) guard s)
    ⟨fun hG t ⟨as, hTr⟩ => hRaw.1 ((gfp_guardBox_iff P guard s).mpr hG) t (DaoliKernelExport.Exists.mk (leanToList as) (trace_ofLean P hTr)),
     fun hAll => (gfp_guardBox_iff P guard s).mp (hRaw.2 fun t hR =>
       let ⟨as, hTr⟩ := (dexists_iff_exists _).mp hR
       hAll t ⟨listToLean as, trace_toLean P hTr⟩)⟩,
   fun hBec _S _A P guard s =>
    let hRaw := hBec (procToLean P) guard s
    (dand_iff_and _ _).mpr
      ⟨fun hG t hR =>
         let ⟨as, hTr⟩ := (dexists_iff_exists _).mp hR
         hRaw.mp ((gfp_guardBox_iff (procToLean P) guard s).mp hG) t ⟨listToLean as, trace_toLean (procToLean P) hTr⟩,
       fun hAll => (gfp_guardBox_iff (procToLean P) guard s).mpr (hRaw.mpr fun t ⟨as, hTr⟩ =>
         hAll t (DaoliKernelExport.Exists.mk (leanToList as) (trace_ofLean (procToLean P) hTr)))⟩⟩

-- (9) lfp_least
def lfp_least_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → S → Prop) (K : S → Prop),
    PreFixed.{u} S F K → ∀ x, Lfp.{u} S F x → K x

def lfp_least_becoming_stmt : Prop :=
  ∀ {S : Type u} {F : (S → Prop) → S → Prop} {K : S → Prop},
    Becoming.Kernel.Modal.PreFixed F K → ∀ x, Becoming.Kernel.Modal.Lfp F x → K x

theorem lfp_least_wen_witness : lfp_least_wen_stmt.{u} :=
  @DaoliKernelExport.lfp_least.{u}

theorem lfp_least_becoming_witness : lfp_least_becoming_stmt.{u} :=
  fun {_ _ _} hP x hx => Becoming.Kernel.Modal.lfp_least hP x hx

theorem lfp_least_equiv : lfp_least_wen_stmt.{u} ↔ lfp_least_becoming_stmt.{u} :=
  ⟨fun hWen S F K hP x hx => hWen S F K hP x hx,
   fun hBec _S _F _K hP x hx => hBec hP x hx⟩

-- (10) lfp_prefixed
def lfp_prefixed_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → S → Prop), MonotoneOp.{u} S F → PreFixed.{u} S F (Lfp.{u} S F)

def lfp_prefixed_becoming_stmt : Prop :=
  ∀ {S : Type u} {F : (S → Prop) → S → Prop},
    Becoming.Kernel.Modal.MonotoneOp F → Becoming.Kernel.Modal.PreFixed F (Becoming.Kernel.Modal.Lfp F)

theorem lfp_prefixed_wen_witness : lfp_prefixed_wen_stmt.{u} :=
  @DaoliKernelExport.lfp_prefixed.{u}

theorem lfp_prefixed_becoming_witness : lfp_prefixed_becoming_stmt.{u} :=
  fun {_ _} hM => Becoming.Kernel.Modal.lfp_prefixed hM

theorem lfp_prefixed_equiv : lfp_prefixed_wen_stmt.{u} ↔ lfp_prefixed_becoming_stmt.{u} :=
  ⟨fun hWen S F hM x hx => hWen S F hM x hx,
   fun hBec _S _F hM x hx => hBec hM x hx⟩

-- (11) lfp_postfixed
def lfp_postfixed_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → S → Prop), MonotoneOp.{u} S F → ∀ x, Lfp.{u} S F x → F (Lfp.{u} S F) x

def lfp_postfixed_becoming_stmt : Prop :=
  ∀ {S : Type u} {F : (S → Prop) → S → Prop},
    Becoming.Kernel.Modal.MonotoneOp F → ∀ x, Becoming.Kernel.Modal.Lfp F x → F (Becoming.Kernel.Modal.Lfp F) x

theorem lfp_postfixed_wen_witness : lfp_postfixed_wen_stmt.{u} :=
  @DaoliKernelExport.lfp_postfixed.{u}

theorem lfp_postfixed_becoming_witness : lfp_postfixed_becoming_stmt.{u} :=
  fun {_ _} hM x hx => Becoming.Kernel.Modal.lfp_postfixed hM x hx

theorem lfp_postfixed_equiv : lfp_postfixed_wen_stmt.{u} ↔ lfp_postfixed_becoming_stmt.{u} :=
  ⟨fun hWen S F hM x hx => hWen S F hM x hx,
   fun hBec _S _F hM x hx => hBec hM x hx⟩

-- (12) lfp_fixed
def lfp_fixed_wen_stmt : Prop :=
  ∀ (S : Type u) (F : (S → Prop) → S → Prop), MonotoneOp.{u} S F →
    ∀ x, DAnd (Lfp.{u} S F x → F (Lfp.{u} S F) x) (F (Lfp.{u} S F) x → Lfp.{u} S F x)

def lfp_fixed_becoming_stmt : Prop :=
  ∀ {S : Type u} {F : (S → Prop) → S → Prop},
    Becoming.Kernel.Modal.MonotoneOp F → ∀ x, Becoming.Kernel.Modal.Lfp F x ↔ F (Becoming.Kernel.Modal.Lfp F) x

theorem lfp_fixed_wen_witness : lfp_fixed_wen_stmt.{u} :=
  @DaoliKernelExport.lfp_fixed.{u}

theorem lfp_fixed_becoming_witness : lfp_fixed_becoming_stmt.{u} :=
  fun {_ _} hM x => Becoming.Kernel.Modal.lfp_fixed hM x

theorem lfp_fixed_equiv : lfp_fixed_wen_stmt.{u} ↔ lfp_fixed_becoming_stmt.{u} :=
  ⟨fun hWen S F hM x => let h := (dand_iff_and _ _).mp (hWen S F hM x); ⟨h.1, h.2⟩,
   fun hBec _S _F hM x => let h := hBec hM x; (dand_iff_and _ _).mpr ⟨h.mp, h.mpr⟩⟩

-- (13) lfp_box_closure_nonrecurrent
def lfp_box_closure_nonrecurrent_wen_stmt : Prop :=
  ∀ (S : Type u) (Q F : S → S → Prop) (g : DNat → S) (T : DNat),
    (∀ t, Le T t → (Q (g t) (g (DNat.succ t)) → DFalse) → DFalse) →
    Lfp.{u} S (Box.{u} S (seqRel.{u} S (relClosure.{u} S Q) F)) (g T) →
    ((∀ N, Le T N → (DaoliKernelExport.Exists.{1} DNat (fun t => DAnd (Le N t) (F (g t) (g (DNat.succ t)))) → DFalse) → DFalse) → DFalse)

def lfp_box_closure_nonrecurrent_becoming_stmt : Prop :=
  ∀ {S : Type u} {Q F : S → S → Prop} {g : Nat → S} {T : Nat},
    (∀ t, T ≤ t → ¬¬ Q (g t) (g (t + 1))) →
    Becoming.Kernel.Modal.Lfp (Becoming.Kernel.Modal.Box (Becoming.Kernel.Modal.seqRel (Becoming.Kernel.Modal.relClosure Q) F)) (g T) →
    ¬ ∀ N, T ≤ N → ¬¬ ∃ t, N ≤ t ∧ F (g t) (g (t + 1))

theorem lfp_box_closure_nonrecurrent_wen_witness : lfp_box_closure_nonrecurrent_wen_stmt.{u} :=
  @DaoliKernelExport.lfp_box_closure_nonrecurrent.{u}

theorem lfp_box_closure_nonrecurrent_becoming_witness :
    lfp_box_closure_nonrecurrent_becoming_stmt.{u} :=
  fun {_ _ _ _ _} hS hL => Becoming.Kernel.Modal.lfp_box_closure_nonrecurrent hS hL

theorem lfp_box_closure_nonrecurrent_equiv :
    lfp_box_closure_nonrecurrent_wen_stmt.{u} ↔ lfp_box_closure_nonrecurrent_becoming_stmt.{u} := by
  constructor
  · intro hWen S Q F g T hS hL hRec
    have hS' : ∀ t, Le (dnOfNat T) t → (Q (g (natOfDn t)) (g (natOfDn (DNat.succ t))) → DFalse) → DFalse :=
      fun t ht hn => (dfalse_iff_false).mpr ((hS (natOfDn t) (by have h0 := natLe_of_dnatLe ht; rw [nat_roundtrip] at h0; exact h0))
        fun hq => (dfalse_iff_false).mp (hn hq))
    have hL' : Lfp.{u} S (Box.{u} S (seqRel.{u} S (relClosure.{u} S Q) F)) (g T) := by
      intro K hPre
      exact hL K fun x hx => hPre x ((box_seqRel_iff Q F K x).mpr hx)
    have hL'' : Lfp.{u} S (Box.{u} S (seqRel.{u} S (relClosure.{u} S Q) F)) (g (natOfDn (dnOfNat T))) := by
      rw [nat_roundtrip]; exact hL'
    refine (dfalse_iff_false).mp (hWen S Q F (fun k => g (natOfDn k)) (dnOfNat T) hS' hL'' fun N hTN hNo => ?_)
    refine (dfalse_iff_false).mpr (hRec (natOfDn N) (by have h0 := natLe_of_dnatLe hTN; rw [nat_roundtrip] at h0; exact h0) fun ⟨t, hNt, hF⟩ => ?_)
    exact (dfalse_iff_false).mp (hNo (DaoliKernelExport.Exists.mk (dnOfNat t)
      ((dand_iff_and _ _).mpr ⟨by apply (dle_iff_le_dn _ _).mpr; rw [nat_roundtrip]; exact hNt,
        by change F (g (natOfDn (dnOfNat t))) (g (natOfDn (dnOfNat t) + 1))
           rw [nat_roundtrip]; exact hF⟩)))
  · intro hBec S Q F g T hS hL hRec
    have hS' : ∀ t, natOfDn T ≤ t → ¬¬ Q (g (dnOfNat t)) (g (dnOfNat (t + 1))) :=
      fun t ht hn => (dfalse_iff_false).mp (hS (dnOfNat t) (by apply (dle_iff_le_dn _ _).mpr; rw [nat_roundtrip]; exact ht)
        fun hq => (dfalse_iff_false).mpr (hn hq))
    have hL' : Becoming.Kernel.Modal.Lfp
        (Becoming.Kernel.Modal.Box (Becoming.Kernel.Modal.seqRel (Becoming.Kernel.Modal.relClosure Q) F))
        (g T) := by
      intro K hPre
      exact hL K fun x hx => hPre x ((box_seqRel_iff Q F K x).mp hx)
    have hL'' : Becoming.Kernel.Modal.Lfp
        (Becoming.Kernel.Modal.Box (Becoming.Kernel.Modal.seqRel (Becoming.Kernel.Modal.relClosure Q) F))
        (g (dnOfNat (natOfDn T))) := by
      rw [dnat_roundtrip]; exact hL'
    refine (dfalse_iff_false).mpr (@hBec S Q F (fun k => g (dnOfNat k)) (natOfDn T) hS' hL'' fun N hTN hNo => ?_)
    refine (dfalse_iff_false).mp (hRec (dnOfNat N) (by apply (dle_iff_le_dn _ _).mpr; rw [nat_roundtrip]; exact hTN) fun hEx => ?_)
    have ⟨t, ht⟩ := (dexists_iff_exists _).mp hEx
    have ⟨hNt, hF⟩ := (dand_iff_and _ _).mp ht
    exact (dfalse_iff_false).mpr (hNo ⟨natOfDn t, by have h0 := natLe_of_dnatLe hNt; rw [nat_roundtrip] at h0; exact h0,
      by change F (g (dnOfNat (natOfDn t))) (g (dnOfNat (natOfDn (DNat.succ t))))
         rw [dnat_roundtrip, dnat_roundtrip]; exact hF⟩)

-- ============================================================================
-- 3. Section 2: Bounded Iteration Mother Theorems (2 theorems)
-- ============================================================================

-- (14) iter_iff_gfp_of_bounded
def iter_iff_gfp_of_bounded_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → (∀ y, Φ V₀ y → V₀ y) →
    (∀ K : S → Prop, (∀ y, K y → Φ K y) → ∀ y, K y → V₀ y) →
    ∀ all : DaoliKernelExport.List.{u} S, (∀ x, V₀ x → Mem.{u} S x all) → ∀ y,
      DAnd (iter.{u} S Φ V₀ (length.{u} S all) y → Gfp.{u} S Φ y)
           (Gfp.{u} S Φ y → iter.{u} S Φ V₀ (length.{u} S all) y)

def iter_iff_gfp_of_bounded_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → (∀ y, Φ V₀ y → V₀ y) →
    (∀ K : S → Prop, (∀ y, K y → Φ K y) → ∀ y, K y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) → ∀ y,
      Becoming.Iteration.iter Φ V₀ all.length y ↔ Becoming.Kernel.Modal.Gfp Φ y

theorem iter_iff_gfp_of_bounded_wen_witness : iter_iff_gfp_of_bounded_wen_stmt.{u} :=
  @DaoliKernelExport.iter_iff_gfp_of_bounded.{u}

theorem iter_iff_gfp_of_bounded_becoming_witness : iter_iff_gfp_of_bounded_becoming_stmt.{u} :=
  fun {_ _ _} hM hS hB {_} w y => Becoming.Iteration.iter_iff_gfp_of_bounded hM hS hB w y

theorem iter_iff_gfp_of_bounded_equiv :
    iter_iff_gfp_of_bounded_wen_stmt.{u} ↔ iter_iff_gfp_of_bounded_becoming_stmt.{u} :=
  ⟨fun hWen S Φ V₀ hM0 hS hB all w y =>
    let hM := monoToWen hM0
    let hRaw := (dand_iff_and _ _).mp
      (hWen S Φ V₀ hM hS hB (leanToList all) (fun x hx => (mem_leanToList_iff x all).mpr (w x hx)) y)
    ⟨fun hi => (gfp_iff Φ y).mp (hRaw.1 (by rw [length_leanToList_dn]; exact (iter_dn_iff hM all.length y).mpr hi)),
     fun hg => (iter_dn_iff hM all.length y).mp (by
       have h0 := hRaw.2 ((gfp_iff Φ y).mpr hg)
       rw [length_leanToList_dn] at h0
       exact h0)⟩,
   fun hBec S Φ V₀ hM hS hB all w y =>
    let hRaw := hBec (monoToLean hM) hS hB (fun x hx => (mem_listToLean_iff x all).mp (w x hx)) y
    (dand_iff_and _ _).mpr
      ⟨fun hi => (gfp_iff Φ y).mpr (hRaw.mp (by rw [← length_listToLean]; exact (iter_nat_iff hM (length.{u} S all) y).mp hi)),
       fun hg => (iter_nat_iff hM (length.{u} S all) y).mpr (by
         rw [← length_listToLean] at hRaw
         exact hRaw.mpr ((gfp_iff Φ y).mp hg))⟩⟩

-- (15) iter_within_pred_length
def iter_within_pred_length_wen_stmt : Prop :=
  ∀ (S : Type u) (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop),
    MonotoneStep.{u} S Ψ → (∀ y, W₀ y → Ψ W₀ y) →
    ∀ (all : DaoliKernelExport.List.{u} S) (y : S) (n : DNat),
      (∀ x, Mem.{u} S x all) →
      DEq.{1} DNat (length.{u} S all) (DNat.succ n) →
      CommutesWithImplication.{u} S Ψ (iter.{u} S Ψ W₀ n y) →
      (∀ z, DAnd ((W₀ z → iter.{u} S Ψ W₀ n y) → givesStep.{u} S Ψ (iter.{u} S Ψ W₀ n y) (fun _ => DTrue) z)
                 (givesStep.{u} S Ψ (iter.{u} S Ψ W₀ n y) (fun _ => DTrue) z → (W₀ z → iter.{u} S Ψ W₀ n y))) →
      ∀ m, iter.{u} S Ψ W₀ m y → iter.{u} S Ψ W₀ n y

def iter_within_pred_length_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Ψ → (∀ y, W₀ y → Ψ W₀ y) →
    ∀ {all : _root_.List S} {y : S} {n : Nat},
      (∀ x, x ∈ all) → all.length = n + 1 →
      Becoming.Iteration.CommutesWithImplication Ψ (Becoming.Iteration.iter Ψ W₀ n y) →
      (∀ z, (W₀ z → Becoming.Iteration.iter Ψ W₀ n y) ↔
        Becoming.Iteration.givesStep Ψ (Becoming.Iteration.iter Ψ W₀ n y) (fun _ => True) z) →
      ∀ m, Becoming.Iteration.iter Ψ W₀ m y → Becoming.Iteration.iter Ψ W₀ n y

theorem iter_within_pred_length_wen_witness : iter_within_pred_length_wen_stmt.{u} :=
  @DaoliKernelExport.iter_within_pred_length.{u}

theorem iter_within_pred_length_becoming_witness : iter_within_pred_length_becoming_stmt.{u} :=
  fun {_ _ _} hM hS {_ _ _} hE hL hC hF m h =>
    Becoming.Iteration.iter_within_pred_length hM hS hE hL hC hF m h

theorem iter_within_pred_length_equiv :
    iter_within_pred_length_wen_stmt.{u} ↔ iter_within_pred_length_becoming_stmt.{u} := by
  constructor
  · intro hWen S Ψ W₀ hM0 hS all y n hE hL hC hF m h
    let hM := monoToWen hM0
    have hIff := @iter_dn_iff.{u} S Ψ W₀ hM n y
    have hL' : DEq.{1} DNat (length.{u} S (leanToList all)) (DNat.succ (dnOfNat n)) :=
      (deq_iff_eq _ _).mpr (natOfDn_inj ((length_leanToList all).trans (hL.trans (congrArg Nat.succ (nat_roundtrip n).symm))))
    have hGiv : ∀ z, givesStep.{u} S Ψ (iter.{u} S Ψ W₀ (dnOfNat n) y) (fun _ => DTrue) z ↔
        Becoming.Iteration.givesStep Ψ (Becoming.Iteration.iter Ψ W₀ n y) (fun _ => True) z :=
      fun z => givesStep_iff hM hIff (fun _ => dtrue_iff_true) z
    have hF' : ∀ z, DAnd ((W₀ z → iter.{u} S Ψ W₀ (dnOfNat n) y) →
        givesStep.{u} S Ψ (iter.{u} S Ψ W₀ (dnOfNat n) y) (fun _ => DTrue) z)
        (givesStep.{u} S Ψ (iter.{u} S Ψ W₀ (dnOfNat n) y) (fun _ => DTrue) z →
        (W₀ z → iter.{u} S Ψ W₀ (dnOfNat n) y)) := fun z =>
      (dand_iff_and _ _).mpr
        ⟨fun hw => (hGiv z).mpr ((hF z).mp fun hw0 => hIff.mp (hw hw0)),
         fun hg hw0 => hIff.mpr ((hF z).mpr ((hGiv z).mp hg) hw0)⟩
    exact hIff.mp (hWen S Ψ W₀ hM hS (leanToList all) y (dnOfNat n)
      (fun x => (mem_leanToList_iff x all).mpr (hE x)) hL'
      ((commutes_iff hM hIff).mpr hC) hF' (dnOfNat m) ((iter_dn_iff hM m y).mpr h))
  · intro hBec S Ψ W₀ hM hS all y n hE hL hC hF m h
    have hIff := @iter_nat_iff.{u} S Ψ W₀ hM n y
    have hL' : (listToLean all).length = natOfDn n + 1 := by
      rw [← length_listToLean]; exact congrArg natOfDn ((deq_iff_eq _ _).mp hL)
    have hGiv : ∀ z, givesStep.{u} S Ψ (iter.{u} S Ψ W₀ n y) (fun _ => DTrue) z ↔
        Becoming.Iteration.givesStep Ψ (Becoming.Iteration.iter Ψ W₀ (natOfDn n) y) (fun _ => True) z :=
      fun z => givesStep_iff hM hIff (fun _ => dtrue_iff_true) z
    have hF' : ∀ z, (W₀ z → Becoming.Iteration.iter Ψ W₀ (natOfDn n) y) ↔
        Becoming.Iteration.givesStep Ψ (Becoming.Iteration.iter Ψ W₀ (natOfDn n) y) (fun _ => True) z := by
      intro z
      have fz := (dand_iff_and _ _).mp (hF z)
      exact ⟨fun hw => (hGiv z).mp (fz.1 fun hw0 => hIff.mpr (hw hw0)),
             fun hg hw0 => hIff.mp (fz.2 ((hGiv z).mpr hg) hw0)⟩
    exact hIff.mpr (hBec (monoToLean hM) hS (fun x => (mem_listToLean_iff x all).mp (hE x)) hL'
      ((commutes_iff hM hIff).mp hC) hF' (natOfDn m) ((iter_nat_iff hM m y).mp h))

-- ============================================================================
-- 4. Section 3: OrderedScale & DissipativeOpen Mother Theorems (7 theorems)
-- ============================================================================

-- (16) OrderedScale.interchange_iff_comm_assoc
def OrderedScale_interchange_iff_comm_assoc_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a),
    DAnd (Interchange.{u} V ad →
            DAnd (∀ a b, DEq.{u + 1} V (ad a b) (ad b a))
                 (∀ a b c, DEq.{u + 1} V (ad (ad a b) c) (ad a (ad b c))))
         (DAnd (∀ a b, DEq.{u + 1} V (ad a b) (ad b a))
               (∀ a b c, DEq.{u + 1} V (ad (ad a b) c) (ad a (ad b c))) →
            Interchange.{u} V ad)

def OrderedScale_interchange_iff_comm_assoc_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M ↔
      (∀ a b : V, M.add a b = M.add b a) ∧
      (∀ a b c : V, M.add (M.add a b) c = M.add a (M.add b c))

theorem OrderedScale_interchange_iff_comm_assoc_wen_witness :
    OrderedScale_interchange_iff_comm_assoc_wen_stmt.{u} :=
  @DaoliKernelExport.OrderedScale.interchange_iff_comm_assoc.{u}

theorem OrderedScale_interchange_iff_comm_assoc_becoming_witness :
    OrderedScale_interchange_iff_comm_assoc_becoming_stmt.{u} :=
  fun {_} M => Becoming.Kernel.DissipativeOpen.OrderedScale.interchange_iff_comm_assoc M

theorem OrderedScale_interchange_iff_comm_assoc_equiv :
    OrderedScale_interchange_iff_comm_assoc_wen_stmt.{u} ↔
      OrderedScale_interchange_iff_comm_assoc_becoming_stmt.{u} := by
  constructor
  · intro hWen V M
    have hRaw := (dand_iff_and _ _).mp
      (hWen V M.zero M.add (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
        (fun a => (deq_iff_eq _ _).mpr (M.add_zero a)))
    constructor
    · intro hI
      have hCA := (dand_iff_and _ _).mp (hRaw.1 fun a b c d => (deq_iff_eq _ _).mpr (hI a b c d))
      exact ⟨fun a b => (deq_iff_eq _ _).mp (hCA.1 a b), fun a b c => (deq_iff_eq _ _).mp (hCA.2 a b c)⟩
    · intro ⟨hC, hA⟩ a b c d
      exact (deq_iff_eq _ _).mp (hRaw.2 ((dand_iff_and _ _).mpr
        ⟨fun x y => (deq_iff_eq _ _).mpr (hC x y), fun x y z => (deq_iff_eq _ _).mpr (hA x y z)⟩) a b c d)
  · intro hBec V z0 ad hza haz
    let M := mkScale z0 ad (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) hza haz (fun _ _ _ _ _ _ => trivial)
    have hRaw := hBec M
    refine (dand_iff_and _ _).mpr ⟨fun hI => ?_, fun hCA a b c d => ?_⟩
    · have ⟨hC, hA⟩ := hRaw.mp fun a b c d => (deq_iff_eq _ _).mp (hI a b c d)
      exact (dand_iff_and _ _).mpr ⟨fun a b => (deq_iff_eq _ _).mpr (hC a b), fun a b c => (deq_iff_eq _ _).mpr (hA a b c)⟩
    · have h0 := (dand_iff_and _ _).mp hCA
      exact (deq_iff_eq _ _).mpr (hRaw.mpr ⟨fun x y => (deq_iff_eq _ _).mp (h0.1 x y), fun x y z => (deq_iff_eq _ _).mp (h0.2 x y z)⟩ a b c d)

-- (17) storage_step_le (DiscreteDissipative.storage_step_le)
def storage_step_le_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hCancel : RightCancellative.{u} V ad le0)
    (X : Type v) (U : Type w) (Y : Type z)
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → V) (ir orr : U → Y → V),
    IsDissipative.{u, v, w, z} V ad le0 X U Y st ot sg ir orr →
    ∀ (Allowed : X → U → Prop),
      (∀ x u, Allowed x u → le0 (ir u (ot x u)) (orr u (ot x u))) →
      ∀ (x x' : X) (u : U),
        Process.step.{v, w} X U (dd_proc.{v, w} X U st Allowed) x u x' → le0 (sg x') (sg x)

def storage_step_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
    {Allowed : X → U → Prop},
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    (∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))) →
    ∀ {x x' : X} {u : U}, (D.toProcess Allowed).step x u x' → M.le (D.storage x') (D.storage x)

theorem storage_step_le_wen_witness : storage_step_le_wen_stmt.{u, v, w, z} :=
  @DaoliKernelExport.storage_step_le.{u, v, w, z}

theorem storage_step_le_becoming_witness : storage_step_le_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D {_} hC hN {_ _ _} hS =>
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_step_le D hC hN hS

theorem storage_step_le_equiv :
    storage_step_le_wen_stmt.{u, v, w, z} ↔ storage_step_le_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen V M X U Y D Allowed hC hN x x' u hS =>
    hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2) (fun _ _ _ h => hC h)
      X U Y D.step D.out D.storage D.inRate D.outRate D.dissipative Allowed hN x x' u
      ((dand_iff_and _ _).mpr hS),
   fun hBec _V z0 ad le0 hr ht hza haz ha hC _X _U _Y st ot sg ir orr hD _Allowed hN _x _x' _u hS =>
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let D := mkDiss M st ot sg ir orr hD
    hBec D (fun {a b c} h => hC a b c h) hN ((dand_iff_and _ _).mp hS)⟩

-- (18) DiscreteDissipative.storage_trace_le
def DiscreteDissipative_storage_trace_le_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hCancel : RightCancellative.{u} V ad le0)
    (X : Type v) (U : Type w) (Y : Type z)
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → V) (ir orr : U → Y → V),
    IsDissipative.{u, v, w, z} V ad le0 X U Y st ot sg ir orr →
    ∀ (Allowed : X → U → Prop),
      (∀ x u, Allowed x u → le0 (ir u (ot x u)) (orr u (ot x u))) →
      ∀ (x x' : X) (us : DaoliKernelExport.List.{w} U),
        Trace.{v, w} X U (dd_proc.{v, w} X U st Allowed) x us x' → le0 (sg x') (sg x)

def DiscreteDissipative_storage_trace_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
    {Allowed : X → U → Prop},
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    (∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))) →
    ∀ {x x' : X} {us : _root_.List U},
      Generative.Trace (D.toProcess Allowed) x us x' → M.le (D.storage x') (D.storage x)

theorem DiscreteDissipative_storage_trace_le_wen_witness :
    DiscreteDissipative_storage_trace_le_wen_stmt.{u, v, w, z} :=
  @DaoliKernelExport.DiscreteDissipative.storage_trace_le.{u, v, w, z}

theorem DiscreteDissipative_storage_trace_le_becoming_witness :
    DiscreteDissipative_storage_trace_le_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D {_} hC hN {_ _ _} hTr =>
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le D hC hN hTr

theorem DiscreteDissipative_storage_trace_le_equiv :
    DiscreteDissipative_storage_trace_le_wen_stmt.{u, v, w, z} ↔
      DiscreteDissipative_storage_trace_le_becoming_stmt.{u, v, w, z} := by
  constructor
  · intro hWen V M X U Y D Allowed hC hN x x' us hTr
    have hP : ∀ s a t, (D.toProcess Allowed).step s a t →
        Process.step.{v, w} X U (dd_proc.{v, w} X U D.step Allowed) s a t :=
      fun _ _ _ h => (dand_iff_and _ _).mpr h
    have hTrW : Trace.{v, w} X U (dd_proc.{v, w} X U D.step Allowed) x (leanToList us) x' := by
      clear hWen
      induction hTr with
      | nil s0 => exact Trace.nil s0
      | cons hSt _ ih => exact Trace.cons _ _ _ _ _ (hP _ _ _ hSt) ih
    exact hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2) (fun _ _ _ h => hC h)
      X U Y D.step D.out D.storage D.inRate D.outRate D.dissipative Allowed hN x x' (leanToList us) hTrW
  · intro hBec V z0 ad le0 hr ht hza haz ha hC X U Y st ot sg ir orr hD Allowed hN x x' us hTr
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let D := mkDiss M st ot sg ir orr hD
    have hTrL : Generative.Trace (D.toProcess Allowed) x (listToLean us) x' := by
      clear hBec
      induction hTr with
      | nil s0 => exact .nil s0
      | cons _ _ _ _ _ hSt _ ih => exact .cons ((dand_iff_and _ _).mp hSt) ih
    exact hBec D (fun {a b c} h => hC a b c h) hN hTrL

-- (19) DiscreteDissipative.stretch_paired_le
def DiscreteDissipative_stretch_paired_le_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hI : Interchange.{u} V ad)
    (X : Type v) (U : Type w) (Y : Type z)
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → V) (ir orr : U → Y → V),
    IsDissipative.{u, v, w, z} V ad le0 X U Y st ot sg ir orr →
    ∀ (x : DNat → X) (u0 : DNat → U),
      (∀ t, st (x t) (u0 t) (x (DNat.succ t))) →
      ∀ n S : DNat,
        le0 (ad (sg (x (dadd S n))) (scaleSum.{u, 0} V z0 ad DNat (p2_steps S n) (fun t => orr (u0 t) (ot (x t) (u0 t)))))
            (ad (sg (x S)) (scaleSum.{u, 0} V z0 ad DNat (p2_steps S n) (fun t => ir (u0 t) (ot (x t) (u0 t)))))

def DiscreteDissipative_stretch_paired_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V},
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {X : Type v} {U : Type w} {Y : Type z}
      (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
      (x : Nat → X) (u0 : Nat → U),
      (∀ t, D.step (x t) (u0 t) (x (t + 1))) →
      ∀ n S : Nat,
        M.le (M.add (D.storage (x (S + n))) (M.sum (Becoming.steps S n) (fun t => D.outRate (u0 t) (D.out (x t) (u0 t)))))
             (M.add (D.storage (x S)) (M.sum (Becoming.steps S n) (fun t => D.inRate (u0 t) (D.out (x t) (u0 t)))))

theorem DiscreteDissipative_stretch_paired_le_wen_witness :
    DiscreteDissipative_stretch_paired_le_wen_stmt.{u, v, w, z} :=
  @DaoliKernelExport.DiscreteDissipative.stretch_paired_le.{u, v, w, z}

theorem DiscreteDissipative_stretch_paired_le_becoming_witness :
    DiscreteDissipative_stretch_paired_le_becoming_stmt.{u, v, w, z} :=
  fun {_ _} hI {_ _ _} D x u0 hRun n S =>
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative.stretch_paired_le hI D x u0 hRun n S

theorem DiscreteDissipative_stretch_paired_le_equiv :
    DiscreteDissipative_stretch_paired_le_wen_stmt.{u, v, w, z} ↔
      DiscreteDissipative_stretch_paired_le_becoming_stmt.{u, v, w, z} := by
  constructor
  · intro hWen V M hI X U Y D x u0 hRun n S
    have h0 := hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
      (fun a b c d => (deq_iff_eq _ _).mpr (hI a b c d))
      X U Y D.step D.out D.storage D.inRate D.outRate D.dissipative
      (fun t => x (natOfDn t)) (fun t => u0 (natOfDn t))
      (fun t => hRun (natOfDn t)) (dnOfNat n) (dnOfNat S)
    rw [dadd_eq_add, nat_roundtrip, nat_roundtrip] at h0
    rw [scaleSum_steps_dn M.zero M.add (fun t => D.outRate (u0 t) (D.out (x t) (u0 t))) M rfl rfl n S,
        scaleSum_steps_dn M.zero M.add (fun t => D.inRate (u0 t) (D.out (x t) (u0 t))) M rfl rfl n S] at h0
    exact h0
  · intro hBec V z0 ad le0 hr ht hza haz ha hI X U Y st ot sg ir orr hD x u0 hRun n S
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let D := mkDiss M st ot sg ir orr hD
    have h0 := hBec (fun a b c d => (deq_iff_eq _ _).mp (hI a b c d)) D
      (fun t => x (dnOfNat t)) (fun t => u0 (dnOfNat t))
      (fun t => hRun (dnOfNat t)) (natOfDn n) (natOfDn S)
    have hSumOut := scaleSum_steps_nat M (fun t => orr (u0 t) (ot (x t) (u0 t))) (natOfDn n) (natOfDn S)
    have hSumIn := scaleSum_steps_nat M (fun t => ir (u0 t) (ot (x t) (u0 t))) (natOfDn n) (natOfDn S)
    rw [dnat_roundtrip, dnat_roundtrip] at hSumOut hSumIn
    dsimp only [D, mkDiss] at h0
    rw [← hSumOut, ← hSumIn] at h0
    change le0 (ad (sg (x (dnOfNat (natOfDn S + natOfDn n)))) _) (ad (sg (x (dnOfNat (natOfDn S)))) _) at h0
    have hSumIdx : dnOfNat (natOfDn S + natOfDn n) = dadd S n :=
      natOfDn_inj ((nat_roundtrip _).trans (dadd_eq_add S n).symm)
    rw [hSumIdx, dnat_roundtrip] at h0
    exact h0

-- (20) neutral_pair_invariant
def neutral_pair_invariant_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hCancel : RightCancellative.{u} V ad le0)
    (X : Type v) (U : Type w) (Y : Type z)
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → V) (ir orr : U → Y → V),
    IsDissipative.{u, v, w, z} V ad le0 X U Y st ot sg ir orr →
    ∀ (Allowed : X → U → Prop) (R : V),
      (∀ x u, Allowed x u → le0 (ir u (ot x u)) (orr u (ot x u))) →
      Closed.{v} X (StepRel.{v, w} X U (dd_proc.{v, w} X U st Allowed)) (fun x => le0 (sg x) R)

def neutral_pair_invariant_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
    {Allowed : X → U → Prop} (R : V),
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    (∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))) →
    Becoming.Kernel.Modal.Closed (D.allowedStepRel Allowed) (D.sublevel R)

theorem neutral_pair_invariant_wen_witness : neutral_pair_invariant_wen_stmt.{u, v, w, z} :=
  @DaoliKernelExport.neutral_pair_invariant.{u, v, w, z}

theorem neutral_pair_invariant_becoming_witness : neutral_pair_invariant_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D {_} R hC hN =>
    Becoming.Kernel.DissipativeOpen.neutral_pair_invariant D R hC hN

theorem neutral_pair_invariant_equiv :
    neutral_pair_invariant_wen_stmt.{u, v, w, z} ↔ neutral_pair_invariant_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen V M X U Y D Allowed R hC hN x hx y ⟨u0, hSt⟩ =>
    hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2) (fun _ _ _ h => hC h)
      X U Y D.step D.out D.storage D.inRate D.outRate D.dissipative Allowed R hN
      x hx y (DaoliKernelExport.Exists.mk u0 ((dand_iff_and _ _).mpr hSt)),
   fun hBec _V z0 ad le0 hr ht hza haz ha hC _X _U _Y st ot sg ir orr hD _Allowed R hN x hx y hRel =>
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let D := mkDiss M st ot sg ir orr hD
    let ⟨u0, hSt⟩ := (dexists_iff_exists _).mp hRel
    hBec D R (fun {a b c} h => hC a b c h) hN x hx y ⟨u0, (dand_iff_and _ _).mp hSt⟩⟩

-- (21) Network.pooled_le
def Network_pooled_le_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hI : Interchange.{u} V ad)
    (ι : Type q) (X : Type v) (U : Type w)
    (nodes : DaoliKernelExport.List.{q} ι) (st : X → U → X → Prop)
    (sg : ι → X → V) (ir orr : ι → X → U → V),
    (∀ j, Mem.{q} ι j nodes → ∀ x u0 x', st x u0 x' → le0 (ad (sg j x') (orr j x u0)) (ad (sg j x) (ir j x u0))) →
    ∀ x x' u0, st x u0 x' →
      le0 (ad (scaleSum.{u, q} V z0 ad ι nodes (fun j => sg j x')) (scaleSum.{u, q} V z0 ad ι nodes (fun j => orr j x u0)))
          (ad (scaleSum.{u, q} V z0 ad ι nodes (fun j => sg j x)) (scaleSum.{u, q} V z0 ad ι nodes (fun j => ir j x u0)))

def Network_pooled_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {ι : Type q} {X : Type v} {U : Type w}
    (N : Becoming.Kernel.DissipativeOpen.Network V M ι X U),
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {x x' : X} {u0 : U}, N.step x u0 x' →
      M.le (M.add (M.sum N.nodes (fun j => N.storage j x')) (M.sum N.nodes (fun j => N.outRate j x u0)))
           (M.add (M.sum N.nodes (fun j => N.storage j x)) (M.sum N.nodes (fun j => N.inRate j x u0)))

theorem Network_pooled_le_wen_witness : Network_pooled_le_wen_stmt.{u, v, w, q} :=
  @DaoliKernelExport.Network.pooled_le.{u, q, v, w}

theorem Network_pooled_le_becoming_witness : Network_pooled_le_becoming_stmt.{u, v, w, q} :=
  fun {_ _ _ _ _} N hI {_ _ _} h => Becoming.Kernel.DissipativeOpen.Network.pooled_le N hI h

theorem Network_pooled_le_equiv :
    Network_pooled_le_wen_stmt.{u, v, w, q} ↔ Network_pooled_le_becoming_stmt.{u, v, w, q} := by
  constructor
  · intro hWen V M ι X U N hI x x' u0 hS
    have h0 := hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
      (fun a b c d => (deq_iff_eq _ _).mpr (hI a b c d))
      ι X U (leanToList N.nodes) N.step N.storage N.inRate N.outRate
      (fun j hj => N.dissipative j ((mem_leanToList_iff j N.nodes).mp hj))
      x x' u0 hS
    rw [scaleSum_leanToList M _ N.nodes, scaleSum_leanToList M _ N.nodes,
        scaleSum_leanToList M _ N.nodes, scaleSum_leanToList M _ N.nodes] at h0
    exact h0
  · intro hBec V z0 ad le0 hr ht hza haz ha hI ι X U nodes st sg ir orr hNetDiss x x' u0 hS
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let N : Becoming.Kernel.DissipativeOpen.Network V M ι X U :=
      { nodes := listToLean nodes
        step := st
        storage := sg
        inRate := ir
        outRate := orr
        dissipative := fun j hj => hNetDiss j ((mem_listToLean_iff j nodes).mpr hj) }
    have h0 := hBec N (fun a b c d => (deq_iff_eq _ _).mp (hI a b c d)) hS
    rw [← scaleSum_listToLean z0 ad M rfl rfl _ nodes,
        ← scaleSum_listToLean z0 ad M rfl rfl _ nodes,
        ← scaleSum_listToLean z0 ad M rfl rfl _ nodes,
        ← scaleSum_listToLean z0 ad M rfl rfl _ nodes] at h0
    exact h0

-- (22) cyclic_scale_pair_dissipative_invariant
def cyclic_scale_pair_dissipative_invariant_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hI : Interchange.{u} V ad) (_hCancel : RightCancellative.{u} V ad le0)
    (X₁ : Type v₁) (U₁ : Type w₁) (Y₁ : Type z₁)
    (X₂ : Type v₂) (U₂ : Type w₂) (Y₂ : Type z₂)
    (st1 : X₁ → U₁ → X₁ → Prop) (ot1 : X₁ → U₁ → Y₁) (sg1 : X₁ → V) (ir1 orr1 : U₁ → Y₁ → V)
    (st2 : X₂ → U₂ → X₂ → Prop) (ot2 : X₂ → U₂ → Y₂) (sg2 : X₂ → V) (ir2 orr2 : U₂ → Y₂ → V),
    IsDissipative.{u, v₁, w₁, z₁} V ad le0 X₁ U₁ Y₁ st1 ot1 sg1 ir1 orr1 →
    IsDissipative.{u, v₂, w₂, z₂} V ad le0 X₂ U₂ Y₂ st2 ot2 sg2 ir2 orr2 →
    ∀ (Allowed : DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂ → DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂ → Prop) (R : V),
      (∀ x1 x2 u1 u2, Allowed (DaoliKernelExport.Prod.mk x1 x2) (DaoliKernelExport.Prod.mk u1 u2) →
        le0 (ad (ir1 u1 (ot1 x1 u1)) (ir2 u2 (ot2 x2 u2))) (ad (orr1 u1 (ot1 x1 u1)) (orr2 u2 (ot2 x2 u2)))) →
      DAnd
        (∀ p : DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂,
          le0 (ad (sg1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p)) (sg2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p))) R →
          Box.{max v₁ v₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
            (StepRel.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
              (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                (fun p0 u0 p1 => DAnd (st1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                      (st2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1)))
                Allowed))
            (fun p0 => le0 (ad (sg1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0)) (sg2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0))) R) p)
        (DAnd
          (∀ x1 x2, le0 (ad (sg1 x1) (sg2 x2)) R →
            Gfp.{max v₁ v₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
              (guardBoxOp.{max v₁ v₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
                (StepRel.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                  (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                    (fun p0 u0 p1 => DAnd (st1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                          (st2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1)))
                    Allowed))
                (fun p0 => le0 (ad (sg1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0)) (sg2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0))) R))
              (DaoliKernelExport.Prod.mk x1 x2))
          (∀ x1 x2 x1' x2' us, le0 (ad (sg1 x1) (sg2 x2)) R →
            Trace.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
              (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                (fun p0 u0 p1 => DAnd (st1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                      (st2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1)))
                Allowed)
              (DaoliKernelExport.Prod.mk x1 x2) us (DaoliKernelExport.Prod.mk x1' x2') →
            le0 (ad (sg1 x1') (sg2 x2')) R))

def cyclic_scale_pair_dissipative_invariant_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    (hI : Becoming.Kernel.DissipativeOpen.Interchange M)
    (_hCancel : Becoming.Kernel.DissipativeOpen.RightCancellative M)
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : V),
    (∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      M.le (M.add (D₁.inRate u₁ (D₁.out x₁ u₁)) (D₂.inRate u₂ (D₂.out x₂ u₂)))
           (M.add (D₁.outRate u₁ (D₁.out x₁ u₁)) (D₂.outRate u₂ (D₂.out x₂ u₂)))) →
    Becoming.Kernel.Modal.Closed
      ((Becoming.Kernel.DissipativeOpen.coupledScalePair hI D₁ D₂).allowedStepRel Allowed)
      (fun p => M.le (M.add (D₁.storage p.1) (D₂.storage p.2)) R) ∧
    (∀ x₁ x₂, M.le (M.add (D₁.storage x₁) (D₂.storage x₂)) R →
      Becoming.Kernel.Modal.Gfp
        (Becoming.Kernel.Modal.guardBoxOp
          ((Becoming.Kernel.DissipativeOpen.coupledScalePair hI D₁ D₂).allowedStepRel Allowed)
          (fun p => M.le (M.add (D₁.storage p.1) (D₂.storage p.2)) R)) (x₁, x₂)) ∧
    (∀ x₁ x₂ x₁' x₂' us, M.le (M.add (D₁.storage x₁) (D₂.storage x₂)) R →
      Generative.Trace ((Becoming.Kernel.DissipativeOpen.coupledScalePair hI D₁ D₂).toProcess Allowed)
        (x₁, x₂) us (x₁', x₂') →
      M.le (M.add (D₁.storage x₁') (D₂.storage x₂')) R)

theorem cyclic_scale_pair_dissipative_invariant_wen_witness :
    cyclic_scale_pair_dissipative_invariant_wen_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  @DaoliKernelExport.cyclic_scale_pair_dissipative_invariant.{u, v₁, w₁, z₁, v₂, w₂, z₂}

theorem cyclic_scale_pair_dissipative_invariant_becoming_witness :
    cyclic_scale_pair_dissipative_invariant_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  fun {_ _} hI hC {_ _ _ _ _ _} D₁ D₂ Allowed R hN =>
    Becoming.Kernel.DissipativeOpen.cyclic_scale_pair_dissipative_invariant hI hC D₁ D₂ Allowed R hN

theorem cyclic_scale_pair_dissipative_invariant_equiv :
    cyclic_scale_pair_dissipative_invariant_wen_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} ↔
      cyclic_scale_pair_dissipative_invariant_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} := by
  constructor
  · intro hWen V M hI hC X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ Allowed R hN
    let AllowedW : DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂ → DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂ → Prop :=
      fun p u0 => Allowed (prodToLean p) (prodToLean u0)
    have hRaw := (dand_iff_and _ _).mp (hWen V M.zero M.add M.le M.le_refl
      (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
      (fun a b c d => (deq_iff_eq _ _).mpr (hI a b c d))
      (fun _ _ _ h => hC h)
      X₁ U₁ Y₁ X₂ U₂ Y₂ D₁.step D₁.out D₁.storage D₁.inRate D₁.outRate
      D₂.step D₂.out D₂.storage D₂.inRate D₂.outRate D₁.dissipative D₂.dissipative
      AllowedW R hN)
    have hPair := (dand_iff_and _ _).mp hRaw.2
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q ⟨u0, hSt⟩
      exact hRaw.1 (leanToProd p) hp (leanToProd q) (DaoliKernelExport.Exists.mk (leanToProd u0)
        ((dand_iff_and _ _).mpr ⟨hSt.1, (dand_iff_and _ _).mpr hSt.2⟩))
    · intro x1 x2 hSub
      have hG := hPair.1 x1 x2 hSub
      have ⟨K, hK⟩ := (dexists_iff_exists _).mp hG
      have ⟨hPF, hKin⟩ := (dand_iff_and _ _).mp hK
      refine ⟨fun p => K (leanToProd p), ?_, hKin⟩
      intro p hp
      have hS := (dand_iff_and _ _).mp (hPF (leanToProd p) hp)
      refine ⟨hS.1, fun q ⟨u0, hSt⟩ => hS.2 (leanToProd q) (DaoliKernelExport.Exists.mk (leanToProd u0)
        ((dand_iff_and _ _).mpr ⟨hSt.1, (dand_iff_and _ _).mpr hSt.2⟩))⟩
    · intro x1 x2 x1' x2' us hSub hTr
      refine hPair.2 x1 x2 x1' x2' (listMapOfLean leanToProd us) hSub ?_
      have hTrP : ∀ (p q : X₁ × X₂) (ws : _root_.List (U₁ × U₂)),
          Generative.Trace ((Becoming.Kernel.DissipativeOpen.coupledScalePair hI D₁ D₂).toProcess Allowed) p ws q →
          Trace.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
            (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
              (fun p0 u0 p1 => DAnd (D₁.step (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                    (D₂.step (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1))) AllowedW)
            (leanToProd p) (listMapOfLean leanToProd ws) (leanToProd q) := by
        intro p q ws tr
        induction tr with
        | nil s0 => exact Trace.nil (leanToProd s0)
        | cons hSt _ ih =>
          refine Trace.cons _ _ _ _ _ ?_ ih
          exact (dand_iff_and _ _).mpr ⟨hSt.1, (dand_iff_and _ _).mpr hSt.2⟩
      exact hTrP (x1, x2) (x1', x2') us hTr
  · intro hBec V z0 ad le0 hr ht hza haz ha hI hC X₁ U₁ Y₁ X₂ U₂ Y₂ st1 ot1 sg1 ir1 orr1 st2 ot2 sg2 ir2 orr2 hD1 hD2 Allowed R hN
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let D₁ := mkDiss M st1 ot1 sg1 ir1 orr1 hD1
    let D₂ := mkDiss M st2 ot2 sg2 ir2 orr2 hD2
    let AllowedL : (X₁ × X₂) → (U₁ × U₂) → Prop := fun p u0 => Allowed (leanToProd p) (leanToProd u0)
    have hIL : Becoming.Kernel.DissipativeOpen.Interchange M := fun a b c d => (deq_iff_eq _ _).mp (hI a b c d)
    have hRaw := hBec hIL (fun {a b c} h => hC a b c h) D₁ D₂ AllowedL R (fun x1 x2 u1 u2 ha0 => hN x1 x2 u1 u2 ha0)
    refine (dand_iff_and _ _).mpr ⟨?_, (dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩
    · intro p hp q hRel
      have ⟨u0, hSt⟩ := (dexists_iff_exists _).mp hRel
      have hP := (dand_iff_and _ _).mp hSt
      have hP2 := (dand_iff_and _ _).mp hP.2
      exact hRaw.1 (prodToLean p) hp (prodToLean q) ⟨prodToLean u0, hP.1, hP2⟩
    · intro x1 x2 hSub
      have ⟨K, hPF, hKin⟩ := hRaw.2.1 x1 x2 hSub
      refine DaoliKernelExport.Exists.mk (fun p => K (prodToLean p)) ((dand_iff_and _ _).mpr ⟨?_, hKin⟩)
      intro p hp
      have hS := hPF (prodToLean p) hp
      refine (dand_iff_and _ _).mpr ⟨hS.1, fun q hRel => ?_⟩
      have ⟨u0, hSt⟩ := (dexists_iff_exists _).mp hRel
      have hP := (dand_iff_and _ _).mp hSt
      exact hS.2 (prodToLean q) ⟨prodToLean u0, hP.1, (dand_iff_and _ _).mp hP.2⟩
    · intro x1 x2 x1' x2' us hSub hTr
      refine hRaw.2.2 x1 x2 x1' x2' (listMapToLean prodToLean us) hSub ?_
      have hTrL : ∀ (p q : DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (ws : DaoliKernelExport.List.{max w₁ w₂} (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)),
          Trace.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
            (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
              (fun p0 u0 p1 => DAnd (st1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                    (st2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1))) Allowed) p ws q →
          Generative.Trace ((Becoming.Kernel.DissipativeOpen.coupledScalePair hIL D₁ D₂).toProcess AllowedL)
            (prodToLean p) (listMapToLean prodToLean ws) (prodToLean q) := by
        intro p q ws tr
        induction tr with
        | nil s0 => exact .nil (prodToLean s0)
        | cons _ _ _ _ _ hSt _ ih =>
          have hP := (dand_iff_and _ _).mp hSt
          refine .cons ?_ ih
          exact ⟨hP.1, (dand_iff_and _ _).mp hP.2⟩
      exact hTrL (DaoliKernelExport.Prod.mk x1 x2) (DaoliKernelExport.Prod.mk x1' x2') us hTr

-- ============================================================================
-- 5. Section 4: ScaleTube & VSimulation Mother Theorems (2 theorems)
-- ============================================================================

-- (23) ScaleTube.certifies_gfp
def ScaleTube_certifies_gfp_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (le0 : V → V → Prop) (ad : V → V → V)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (S : Type v) (d : S → S → V) (_qr : ∀ x, DEq.{u + 1} V (d x x) z0)
    (_qt : ∀ x y z, le0 (d x z) (ad (d x y) (d y z)))
    (st rf : S → S) (vb : S → Prop) (gn : V → V) (ep rd : V),
    (∀ r1 r2, le0 r1 r2 → le0 (gn r1) (gn r2)) → le0 (ad (gn rd) ep) rd →
    (∀ s, le0 (d (st s) (rf (st s))) (ad (gn (d s (rf s))) ep)) →
    (∀ s, le0 (d s (rf s)) rd → vb s) →
    ∀ s, le0 (d s (rf s)) rd →
    Gfp.{v} S (guardBoxOp.{v} S (StepRel.{v, 0} S DaoliKernelExport.Unit
      (DaoliKernelExport.Process.mk (fun u0 _ t => DEq.{v + 1} S t (st u0)))) vb) s

def ScaleTube_certifies_gfp_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V} {S : Type v}
    (T : Becoming.Kernel.Enriched.ScaleTube M S) {s : S},
    T.tubeSet s →
    Becoming.Kernel.Modal.Gfp
      (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel T.detProc) T.viable) s

theorem ScaleTube_certifies_gfp_wen_witness : ScaleTube_certifies_gfp_wen_stmt.{u, v} :=
  @DaoliKernelExport.ScaleTube.certifies_gfp.{u, v}

theorem ScaleTube_certifies_gfp_becoming_witness : ScaleTube_certifies_gfp_becoming_stmt.{u, v} :=
  fun {_ _ _} T {_} hs => Becoming.Kernel.Enriched.ScaleTube.certifies_gfp T hs

theorem ScaleTube_certifies_gfp_equiv :
    ScaleTube_certifies_gfp_wen_stmt.{u, v} ↔ ScaleTube_certifies_gfp_becoming_stmt.{u, v} :=
  ⟨fun hWen V M S T s hs =>
    (detProc_gfp_iff T.step T.viable s).mp
      (hWen V M.zero M.le M.add M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
        (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
        (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
        (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
        S T.metric.d (fun x => (deq_iff_eq _ _).mpr (T.metric.refl x)) T.metric.tri
        T.step T.ref T.viable T.gain T.ε T.radius
        (fun _ _ h => T.gain_mono h) T.radius_closed T.step_contract T.tube_sound s hs),
   fun hBec _V z0 le0 ad hr ht hza haz ha S d qr qt st rf vb gn ep rd gm rc sc ts s hs =>
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let T : Becoming.Kernel.Enriched.ScaleTube M S :=
      { metric := ⟨d, fun x => (deq_iff_eq _ _).mp (qr x), qt⟩
        step := st
        ref := rf
        viable := vb
        gain := gn
        ε := ep
        radius := rd
        gain_mono := fun h => gm _ _ h
        radius_closed := rc
        step_contract := sc
        tube_sound := ts }
    (detProc_gfp_iff st vb s).mpr (hBec T hs)⟩

-- (24) VSimulation.absorbing_radius_transfer
def VSimulation_absorbing_radius_transfer_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (le0 : V → V → Prop) (ad : V → V → V)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (S : Type v) (A : Type w) (Q : Type z) (B : Type q)
    (P : DaoliKernelExport.Process.{v, w} S A) (R : DaoliKernelExport.Process.{z, q} Q B)
    (nr : S → Q → V → Prop) (gn : V → V)
    (_nm : ∀ s q' r1 r2, le0 r1 r2 → nr s q' r1 → nr s q' r2)
    (_gm : ∀ r1 r2, le0 r1 r2 → le0 (gn r1) (gn r2))
    (_ss : ∀ s a s' q' r, Process.step.{v, w} S A P s a s' → nr s q' r →
      DaoliKernelExport.Exists.{q + 1} B (fun b => DaoliKernelExport.Exists.{z + 1} Q (fun q'' =>
        DAnd (Process.step.{z, q} Q B R q' b q'') (nr s' q'' (gn r)))))
    (radius : V),
    (∀ r, le0 r radius → le0 (gn r) radius) →
    ∀ (guardS : S → Prop) (guardQ : Q → Prop),
      (∀ s q', guardQ q' → nr s q' radius → guardS s) →
      ∀ (s : S) (q' : Q) (r0 : V),
        Gfp.{z} Q (guardBoxOp.{z} Q (StepRel.{z, q} Q B R) guardQ) q' →
        nr s q' r0 → le0 r0 radius →
        DAnd (Gfp.{v} S (guardBoxOp.{v} S (StepRel.{v, w} S A P) guardS) s)
             (∀ s', DaoliKernelExport.Exists.{w + 1} (DaoliKernelExport.List.{w} A) (fun as => Trace.{v, w} S A P s as s') → guardS s')

def VSimulation_absorbing_radius_transfer_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Generative.Process S A} {R : Generative.Process Q B}
    (sim : Becoming.Kernel.Enriched.VSimulation M P R) {radius : V},
    (∀ {r : V}, M.le r radius → M.le (sim.gain r) radius) →
    ∀ {guardS : S → Prop} {guardQ : Q → Prop},
      (∀ s q', guardQ q' → sim.near s q' radius → guardS s) →
      ∀ {s : S} {q' : Q} {r₀ : V},
        Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel R) guardQ) q' →
        sim.near s q' r₀ → M.le r₀ radius →
        Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guardS) s ∧
        (∀ s', (∃ as, Generative.Trace P s as s') → guardS s')

theorem VSimulation_absorbing_radius_transfer_wen_witness :
    VSimulation_absorbing_radius_transfer_wen_stmt.{u, v, w, z, q} :=
  @DaoliKernelExport.VSimulation.absorbing_radius_transfer.{u, v, w, z, q}

theorem VSimulation_absorbing_radius_transfer_becoming_witness :
    VSimulation_absorbing_radius_transfer_becoming_stmt.{u, v, w, z, q} :=
  fun {_ _ _ _ _ _ _ _} sim {_} hAbs {_ _} hGT {_ _ _} hq hN hr0 =>
    Becoming.Kernel.Enriched.VSimulation.absorbing_radius_transfer sim hAbs hGT hq hN hr0

theorem VSimulation_absorbing_radius_transfer_equiv :
    VSimulation_absorbing_radius_transfer_wen_stmt.{u, v, w, z, q} ↔
      VSimulation_absorbing_radius_transfer_becoming_stmt.{u, v, w, z, q} := by
  constructor
  · intro hWen V M S A Q B P R sim radius hAbs guardS guardQ hGT s q' r0 hq hN hr0
    have hSS : ∀ s a s' q' r, Process.step.{v, w} S A (leanToProc P) s a s' → sim.near s q' r →
        DaoliKernelExport.Exists.{q + 1} B (fun b => DaoliKernelExport.Exists.{z + 1} Q (fun q'' =>
          DAnd (Process.step.{z, q} Q B (leanToProc R) q' b q'') (sim.near s' q'' (sim.gain r)))) := by
      intro s0 a s' q1 r hSt hNr
      have ⟨b, q'', hR, hN'⟩ := sim.step_sim hSt hNr
      exact DaoliKernelExport.Exists.mk b (DaoliKernelExport.Exists.mk q'' ((dand_iff_and _ _).mpr ⟨hR, hN'⟩))
    have hRaw := (dand_iff_and _ _).mp
      (hWen V M.zero M.le M.add M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
        (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
        (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
        (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
        S A Q B (leanToProc P) (leanToProc R) sim.near sim.gain
        (fun _ _ _ _ h hN => sim.near_mono h hN) (fun _ _ h => sim.gain_mono h) hSS
        radius (fun _ h => hAbs h) guardS guardQ hGT s q' r0
        ((gfp_guardBox_iff R guardQ q').mpr hq) hN hr0)
    exact ⟨(gfp_guardBox_iff P guardS s).mp hRaw.1,
           fun s' ⟨as, hTr⟩ => hRaw.2 s' (DaoliKernelExport.Exists.mk (leanToList as) (trace_ofLean P hTr))⟩
  · intro hBec V z0 le0 ad hr ht hza haz ha S A Q B P R nr gn nm gm ss radius hAbs guardS guardQ hGT s q' r0 hq hN hr0
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let sim : Becoming.Kernel.Enriched.VSimulation M (procToLean P) (procToLean R) :=
      { near := nr
        gain := gn
        near_mono := fun h hN => nm _ _ _ _ h hN
        gain_mono := fun h => gm _ _ h
        step_sim := fun hSt hN =>
          let ⟨b, hb⟩ := (dexists_iff_exists _).mp (ss _ _ _ _ _ hSt hN)
          let ⟨q'', hq''⟩ := (dexists_iff_exists _).mp hb
          let hP := (dand_iff_and _ _).mp hq''
          ⟨b, q'', hP.1, hP.2⟩ }
    have hRaw := hBec sim (fun h => hAbs _ h) hGT ((gfp_guardBox_iff (procToLean R) guardQ q').mp hq) hN hr0
    exact (dand_iff_and _ _).mpr
      ⟨(gfp_guardBox_iff (procToLean P) guardS s).mpr hRaw.1,
       fun s' hEx =>
         let ⟨as, hTr⟩ := (dexists_iff_exists _).mp hEx
         hRaw.2 s' ⟨listToLean as, trace_toLean (procToLean P) hTr⟩⟩

-- ============================================================================
-- 6. Section 5: CutAt & Reserve Margin Mother Theorems (3 theorems)
-- ============================================================================

-- (25) CutAt.iff_lt
def CutAt_iff_lt_wen_stmt : Prop :=
  ∀ (Rec : DNat → Prop), AntitoneNat Rec → ∀ (N : DNat), CutAt Rec N →
    ∀ n, DAnd (Rec n → Lt n N) (Lt n N → Rec n)

def CutAt_iff_lt_becoming_stmt : Prop :=
  ∀ {Rec : Nat → Prop}, Becoming.Kernel.FiniteCounting.AntitoneNat Rec →
    ∀ {N : Nat}, Becoming.Kernel.FiniteCounting.CutAt Rec N → ∀ {n : Nat}, Rec n ↔ n < N

theorem CutAt_iff_lt_wen_witness : CutAt_iff_lt_wen_stmt :=
  DaoliKernelExport.CutAt.iff_lt

theorem CutAt_iff_lt_becoming_witness : CutAt_iff_lt_becoming_stmt :=
  fun {_} hA {_} c {_} => Becoming.Kernel.FiniteCounting.CutAt.iff_lt hA c

theorem CutAt_iff_lt_equiv : CutAt_iff_lt_wen_stmt ↔ CutAt_iff_lt_becoming_stmt :=
  ⟨fun hWen Rec hA N c n =>
    let hRaw := (dand_iff_and _ _).mp (hWen (fun t => Rec (natOfDn t)) ((antitoneNat_dn_iff Rec).mpr hA)
      (dnOfNat N) ((cutAt_dn_iff Rec N).mpr c) (dnOfNat n))
    ⟨fun h => (dlt_iff_lt n N).mp (hRaw.1 (by rw [nat_roundtrip]; exact h)),
     fun h => by have h0 := hRaw.2 ((dlt_iff_lt n N).mpr h); rw [nat_roundtrip] at h0; exact h0⟩,
   fun hBec Rec hA N c n =>
    let hRaw := hBec ((antitoneNat_nat_iff Rec).mp hA) ((cutAt_nat_iff Rec N).mp c) (n := natOfDn n)
    (dand_iff_and _ _).mpr
      ⟨fun h => (dlt_iff_lt_dn n N).mpr (hRaw.mp (by rw [dnat_roundtrip]; exact h)),
       fun h => by have h0 := hRaw.mpr ((dlt_iff_lt_dn n N).mp h); rw [dnat_roundtrip] at h0; exact h0⟩⟩

-- (26) CutAt.turn_in_time_iff
def CutAt_turn_in_time_iff_wen_stmt : Prop :=
  ∀ (Rec : DNat → Prop), AntitoneNat Rec → ∀ (N : DNat), CutAt Rec N →
    ∀ t δ, DAnd (Rec (dadd t δ) → Lt (dadd t δ) N) (Lt (dadd t δ) N → Rec (dadd t δ))

def CutAt_turn_in_time_iff_becoming_stmt : Prop :=
  ∀ {Rec : Nat → Prop}, Becoming.Kernel.FiniteCounting.AntitoneNat Rec →
    ∀ {N : Nat}, Becoming.Kernel.FiniteCounting.CutAt Rec N → ∀ t δ : Nat, Rec (t + δ) ↔ t + δ < N

theorem CutAt_turn_in_time_iff_wen_witness : CutAt_turn_in_time_iff_wen_stmt :=
  DaoliKernelExport.CutAt.turn_in_time_iff

theorem CutAt_turn_in_time_iff_becoming_witness : CutAt_turn_in_time_iff_becoming_stmt :=
  fun {_} hA {_} c t δ => Becoming.Kernel.FiniteCounting.CutAt.turn_in_time_iff hA c t δ

theorem CutAt_turn_in_time_iff_equiv :
    CutAt_turn_in_time_iff_wen_stmt ↔ CutAt_turn_in_time_iff_becoming_stmt :=
  ⟨fun hWen Rec hA N c t δ =>
    let hRaw := (dand_iff_and _ _).mp (hWen (fun x => Rec (natOfDn x)) ((antitoneNat_dn_iff Rec).mpr hA)
      (dnOfNat N) ((cutAt_dn_iff Rec N).mpr c) (dnOfNat t) (dnOfNat δ))
    ⟨fun h => by
       have h0 := (dlt_iff_lt_dn _ _).mp (hRaw.1 (by rw [dadd_eq_add, nat_roundtrip, nat_roundtrip]; exact h))
       rw [dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip] at h0
       exact h0,
     fun h => by
       have hLt : Lt (dadd (dnOfNat t) (dnOfNat δ)) (dnOfNat N) :=
         (dlt_iff_lt_dn _ _).mpr (by rw [dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip]; exact h)
       have h0 := hRaw.2 hLt
       rw [dadd_eq_add, nat_roundtrip, nat_roundtrip] at h0
       exact h0⟩,
   fun hBec Rec hA N c t δ =>
    let hRaw := hBec ((antitoneNat_nat_iff Rec).mp hA) ((cutAt_nat_iff Rec N).mp c) (natOfDn t) (natOfDn δ)
    (dand_iff_and _ _).mpr
      ⟨fun h => (dlt_iff_lt_dn _ _).mpr (by
         rw [dadd_eq_add]
         exact hRaw.mp (by rw [← dadd_eq_add, dnat_roundtrip]; exact h)),
       fun h => by
         have hLt : natOfDn t + natOfDn δ < natOfDn N := by rw [← dadd_eq_add]; exact (dlt_iff_lt_dn _ _).mp h
         have h0 := hRaw.mpr hLt
         rw [← dadd_eq_add, dnat_roundtrip] at h0
         exact h0⟩⟩

-- (27) reserve_margin_viable_iff
def reserve_margin_viable_iff_wen_stmt : Prop :=
  ∀ (floor reserve d : DNat), Lt DNat.zero floor → Le floor reserve →
    DAnd (Le floor (p2_sub reserve d) → Le d (p2_sub reserve floor))
         (Le d (p2_sub reserve floor) → Le floor (p2_sub reserve d))

def reserve_margin_viable_iff_becoming_stmt : Prop :=
  ∀ {floor reserve d : Nat}, 0 < floor → floor ≤ reserve →
    (floor ≤ reserve - d ↔ d ≤ reserve - floor)

theorem reserve_margin_viable_iff_wen_witness : reserve_margin_viable_iff_wen_stmt :=
  DaoliKernelExport.reserve_margin_viable_iff

theorem reserve_margin_viable_iff_becoming_witness : reserve_margin_viable_iff_becoming_stmt :=
  fun {_ _ _} hP hI => Becoming.Kernel.FiniteCounting.reserve_margin_viable_iff hP hI

theorem reserve_margin_viable_iff_equiv :
    reserve_margin_viable_iff_wen_stmt ↔ reserve_margin_viable_iff_becoming_stmt :=
  ⟨fun hWen floor reserve d hP hI =>
    let hRaw := (dand_iff_and _ _).mp (hWen (dnOfNat floor) (dnOfNat reserve) (dnOfNat d)
      ((dlt_iff_lt 0 floor).mpr hP) ((dle_iff_le floor reserve).mpr hI))
    ⟨fun h => by
       have h0 := natLe_of_dnatLe (hRaw.1 ((dle_iff_le_dn _ _).mpr (by rw [sub_eq_sub, nat_roundtrip, nat_roundtrip, nat_roundtrip]; exact h)))
       rw [sub_eq_sub, nat_roundtrip, nat_roundtrip, nat_roundtrip] at h0
       exact h0,
     fun h => by
       have h0 := natLe_of_dnatLe (hRaw.2 ((dle_iff_le_dn _ _).mpr (by rw [sub_eq_sub, nat_roundtrip, nat_roundtrip, nat_roundtrip]; exact h)))
       rw [sub_eq_sub, nat_roundtrip, nat_roundtrip, nat_roundtrip] at h0
       exact h0⟩,
   fun hBec floor reserve d hP hI =>
    let hRaw := hBec ((dlt_iff_lt_dn _ _).mp hP) (natLe_of_dnatLe hI)
    (dand_iff_and _ _).mpr
      ⟨fun h => (dle_iff_le_dn _ _).mpr (by rw [sub_eq_sub]; exact hRaw.mp (by rw [← sub_eq_sub]; exact natLe_of_dnatLe h)),
       fun h => (dle_iff_le_dn _ _).mpr (by rw [sub_eq_sub]; exact hRaw.mpr (by rw [← sub_eq_sub]; exact natLe_of_dnatLe h))⟩⟩

#print axioms gfp_greatest_wen_witness
#print axioms gfp_greatest_becoming_witness
#print axioms gfp_greatest_equiv
#print axioms gfp_postfixed_wen_witness
#print axioms gfp_postfixed_becoming_witness
#print axioms gfp_postfixed_equiv
#print axioms gfp_prefixed_wen_witness
#print axioms gfp_prefixed_becoming_witness
#print axioms gfp_prefixed_equiv
#print axioms gfp_fixed_wen_witness
#print axioms gfp_fixed_becoming_witness
#print axioms gfp_fixed_equiv
#print axioms guardBoxOp_mono_wen_witness
#print axioms guardBoxOp_mono_becoming_witness
#print axioms guardBoxOp_mono_equiv
#print axioms postFixed_trace_preserved_wen_witness
#print axioms postFixed_trace_preserved_becoming_witness
#print axioms postFixed_trace_preserved_equiv
#print axioms gfp_trace_invariant_wen_witness
#print axioms gfp_trace_invariant_becoming_witness
#print axioms gfp_trace_invariant_equiv
#print axioms gfp_step_viability_wen_witness
#print axioms gfp_step_viability_becoming_witness
#print axioms gfp_step_viability_equiv
#print axioms lfp_least_wen_witness
#print axioms lfp_least_becoming_witness
#print axioms lfp_least_equiv
#print axioms lfp_prefixed_wen_witness
#print axioms lfp_prefixed_becoming_witness
#print axioms lfp_prefixed_equiv
#print axioms lfp_postfixed_wen_witness
#print axioms lfp_postfixed_becoming_witness
#print axioms lfp_postfixed_equiv
#print axioms lfp_fixed_wen_witness
#print axioms lfp_fixed_becoming_witness
#print axioms lfp_fixed_equiv
#print axioms lfp_box_closure_nonrecurrent_wen_witness
#print axioms lfp_box_closure_nonrecurrent_becoming_witness
#print axioms lfp_box_closure_nonrecurrent_equiv
#print axioms iter_iff_gfp_of_bounded_wen_witness
#print axioms iter_iff_gfp_of_bounded_becoming_witness
#print axioms iter_iff_gfp_of_bounded_equiv
#print axioms iter_within_pred_length_wen_witness
#print axioms iter_within_pred_length_becoming_witness
#print axioms iter_within_pred_length_equiv
#print axioms OrderedScale_interchange_iff_comm_assoc_wen_witness
#print axioms OrderedScale_interchange_iff_comm_assoc_becoming_witness
#print axioms OrderedScale_interchange_iff_comm_assoc_equiv
#print axioms storage_step_le_wen_witness
#print axioms storage_step_le_becoming_witness
#print axioms storage_step_le_equiv
#print axioms DiscreteDissipative_storage_trace_le_wen_witness
#print axioms DiscreteDissipative_storage_trace_le_becoming_witness
#print axioms DiscreteDissipative_storage_trace_le_equiv
#print axioms DiscreteDissipative_stretch_paired_le_wen_witness
#print axioms DiscreteDissipative_stretch_paired_le_becoming_witness
#print axioms DiscreteDissipative_stretch_paired_le_equiv
#print axioms neutral_pair_invariant_wen_witness
#print axioms neutral_pair_invariant_becoming_witness
#print axioms neutral_pair_invariant_equiv
#print axioms Network_pooled_le_wen_witness
#print axioms Network_pooled_le_becoming_witness
#print axioms Network_pooled_le_equiv
#print axioms cyclic_scale_pair_dissipative_invariant_wen_witness
#print axioms cyclic_scale_pair_dissipative_invariant_becoming_witness
#print axioms cyclic_scale_pair_dissipative_invariant_equiv
#print axioms ScaleTube_certifies_gfp_wen_witness
#print axioms ScaleTube_certifies_gfp_becoming_witness
#print axioms ScaleTube_certifies_gfp_equiv
#print axioms VSimulation_absorbing_radius_transfer_wen_witness
#print axioms VSimulation_absorbing_radius_transfer_becoming_witness
#print axioms VSimulation_absorbing_radius_transfer_equiv
#print axioms CutAt_iff_lt_wen_witness
#print axioms CutAt_iff_lt_becoming_witness
#print axioms CutAt_iff_lt_equiv
#print axioms CutAt_turn_in_time_iff_wen_witness
#print axioms CutAt_turn_in_time_iff_becoming_witness
#print axioms CutAt_turn_in_time_iff_equiv
#print axioms reserve_margin_viable_iff_wen_witness
#print axioms reserve_margin_viable_iff_becoming_witness
#print axioms reserve_margin_viable_iff_equiv

end WenCoreEquiv.P2Persistence
