import Becoming.Viability
import WenCoreExport.DeriveViabilityExport

set_option autoImplicit false

namespace WenCoreEquiv.DeriveViability

open DaoliKernelExport

universe u v

/-!
Pure `Init`-only (axiom-free, hole-free, zero `propext`/`funext`/`simp`) equivalence bridge
between `Becoming.Viability` (plus `Becoming.Invariant`, `Becoming.Certificate`,
`Becoming.detProcess`, `Becoming.Kernel.Modal`, `Becoming.Iteration`, `Becoming.Viability.Leaves`)
and `WenCoreExport/DeriveViabilityExport.lean` (`导/存核导.wen`, 14 theorems).
-/

-- ============================================================================
-- 1. Core Data, Process, Modal & ScaleTube Bridges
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

theorem deq_iff_eq {α : Sort _} (a b : α) : DEq α a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by cases h; exact DEq.refl⟩

theorem dfalse_iff_false : DFalse ↔ False :=
  ⟨fun h => (nomatch h), fun h => False.elim h⟩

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

def boolToLean : DBool → Bool
  | DBool.bfalse => false
  | DBool.btrue => true

def boolOfLean : Bool → DBool
  | false => DBool.bfalse
  | true => DBool.btrue

theorem bool_to_inj {a b : DBool} (h : boolToLean a = boolToLean b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim (Bool.noConfusion h)

theorem bool_of_to (b : DBool) : boolOfLean (boolToLean b) = b := by
  cases b <;> rfl

noncomputable def listToLean {A : Type u} : DaoliKernelExport.List.{u} A → _root_.List A
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons hd tl => hd :: listToLean tl

noncomputable def leanToList {A : Type u} : _root_.List A → DaoliKernelExport.List.{u} A
  | [] => DaoliKernelExport.List.nil
  | hd :: tl => DaoliKernelExport.List.cons hd (leanToList tl)

noncomputable def listMapToLean {A B : Type} (f : A → B) : DaoliKernelExport.List.{0} A → _root_.List B
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons hd tl => f hd :: listMapToLean f tl

noncomputable def listMapOfLean {A B : Type} (f : A → B) : _root_.List A → DaoliKernelExport.List.{0} B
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

theorem reach_iff {S : Type u} {A : Type v} (P : Generative.Process S A) (s t : S) :
    Reach.{u, v} S A (leanToProc P) s t ↔ Becoming.Reach P s t :=
  ⟨fun h => let ⟨as, has⟩ := (dexists_iff_exists _).mp h; ⟨listToLean as, trace_toLean P has⟩,
   fun ⟨as, has⟩ => DaoliKernelExport.Exists.mk (leanToList as) (trace_ofLean P has)⟩

theorem stepRel_iff {S : Type u} {A : Type v} (P : Generative.Process S A) (s t : S) :
    StepRel.{u, v} S A (leanToProc P) s t ↔ Becoming.Kernel.Modal.procStepRel P s t :=
  ⟨fun h => let ⟨a, ha⟩ := (dexists_iff_exists _).mp h; ⟨a, ha⟩,
   fun ⟨a, ha⟩ => DaoliKernelExport.Exists.mk a ha⟩

theorem closed_iff {S : Type u} {A : Type v} (P : Generative.Process S A) (K : S → Prop) :
    Closed.{u} S (StepRel.{u, v} S A (leanToProc P)) K ↔
      Becoming.Kernel.Modal.Closed (Becoming.Kernel.Modal.procStepRel P) K :=
  ⟨fun h x hx y hR => h x hx y ((stepRel_iff P x y).mpr hR),
   fun h x hx y hR => h x hx y ((stepRel_iff P x y).mp hR)⟩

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

theorem kernel_iff {S : Type u} {A : Type v} (P : Generative.Process S A)
    (guard : S → Prop) (s : S) :
    DaoliKernelExport.Kernel.{u, v} S A (leanToProc P) guard s ↔ Becoming.Viability.Kernel P guard s :=
  ⟨fun h t hR => h t ((reach_iff P s t).mpr hR),
   fun h t hR => h t ((reach_iff P s t).mp hR)⟩

theorem cert_iff {S : Type u} {A : Type v} (P : Generative.Process S A) (guard K : S → Prop) :
    Certificate.{u, v} S A (leanToProc P) guard K ↔ Becoming.Viability.Certificate P guard K :=
  ⟨fun h => let ⟨hw, hc⟩ := (dand_iff_and _ _).mp h; ⟨hw, hc⟩,
   fun ⟨hw, hc⟩ => (dand_iff_and _ _).mpr ⟨hw, hc⟩⟩

theorem iter_guardBox_dn_iff {S : Type u} {A : Type v} (P : Generative.Process S A)
    (guard : S → Prop) : ∀ (n : Nat) (s : S),
    iter.{u} S (guardBoxOp.{u} S (StepRel.{u, v} S A (leanToProc P)) guard) guard (dnOfNat n) s ↔
      Becoming.Iteration.iter (Becoming.regionStep (Becoming.Steps P) guard) guard n s
  | 0, _ => Iff.rfl
  | n + 1, s => by
    constructor
    · intro h
      have hStep := (dand_iff_and _ _).mp h
      refine ⟨hStep.1, fun t ⟨a, hSt⟩ => ?_⟩
      exact (iter_guardBox_dn_iff P guard n t).mp (hStep.2 t (DaoliKernelExport.Exists.mk a hSt))
    · intro ⟨hg, hBox⟩
      refine (dand_iff_and _ _).mpr ⟨hg, fun t hRel => ?_⟩
      have ⟨a, hSt⟩ := (dexists_iff_exists _).mp hRel
      exact (iter_guardBox_dn_iff P guard n t).mpr (hBox t ⟨a, hSt⟩)

theorem iter_guardBox_nat_iff {S : Type u} {A : Type v} (P : Generative.Process S A)
    (guard : S → Prop) (n : DNat) (s : S) :
    iter.{u} S (guardBoxOp.{u} S (StepRel.{u, v} S A (leanToProc P)) guard) guard n s ↔
      Becoming.Iteration.iter (Becoming.regionStep (Becoming.Steps P) guard) guard (natOfDn n) s := by
  have h := iter_guardBox_dn_iff P guard (natOfDn n) s
  rw [dnat_roundtrip] at h
  exact h

theorem leaves_step_iff (s : DBool) (a : DaoliKernelExport.Unit) (t : DBool) :
    Process.step.{0, 0} DBool DaoliKernelExport.Unit leavesProc s a t ↔
      Becoming.Viability.Leaves.process.step (boolToLean s) (unitToLean a) (boolToLean t) := by
  constructor
  · intro h
    have hp := (dand_iff_and _ _).mp h
    exact ⟨congrArg boolToLean ((deq_iff_eq _ _).mp hp.1), congrArg boolToLean ((deq_iff_eq _ _).mp hp.2)⟩
  · intro ⟨h1, h2⟩
    refine (dand_iff_and _ _).mpr ⟨(deq_iff_eq _ _).mpr (bool_to_inj h1), (deq_iff_eq _ _).mpr (bool_to_inj h2)⟩

theorem leaves_trace_toLean {s t : DBool} {as : DaoliKernelExport.List.{0} DaoliKernelExport.Unit}
    (h : DaoliKernelExport.Trace.{0, 0} DBool DaoliKernelExport.Unit leavesProc s as t) :
    Generative.Trace Becoming.Viability.Leaves.process (boolToLean s) (listMapToLean unitToLean as) (boolToLean t) := by
  induction h with
  | nil s0 => exact .nil (boolToLean s0)
  | cons _ _ _ _ _ hSt _ ih => exact .cons ((leaves_step_iff _ _ _).mp hSt) ih

theorem leaves_trace_ofLean {s₀ t₀ : Bool} {as : _root_.List _root_.Unit}
    (h : Generative.Trace Becoming.Viability.Leaves.process s₀ as t₀) :
    ∀ {s t : DBool}, boolToLean s = s₀ → boolToLean t = t₀ →
      DaoliKernelExport.Trace.{0, 0} DBool DaoliKernelExport.Unit leavesProc s (listMapOfLean unitOfLean as) t := by
  induction h with
  | nil _ =>
    intro s t hs ht
    have hEq := bool_to_inj (hs.trans ht.symm)
    cases hEq
    exact DaoliKernelExport.Trace.nil s
  | @cons _ m _ a _ hSt _ ih =>
    intro s t hs ht
    have hSt' : Becoming.Viability.Leaves.process.step (boolToLean s) (unitToLean (unitOfLean a)) (boolToLean (boolOfLean m)) := by
      cases a; rw [hs]; cases m <;> exact hSt
    exact DaoliKernelExport.Trace.cons s (boolOfLean m) t (unitOfLean a) (listMapOfLean unitOfLean _)
      ((leaves_step_iff _ _ _).mpr hSt') (ih (by cases m <;> rfl) ht)

theorem leaves_reach_iff (t : DBool) :
    Reach.{0, 0} DBool DaoliKernelExport.Unit leavesProc DBool.btrue t ↔
      Becoming.Reach Becoming.Viability.Leaves.process true (boolToLean t) :=
  ⟨fun h => let ⟨as, has⟩ := (dexists_iff_exists _).mp h; ⟨listMapToLean unitToLean as, leaves_trace_toLean has⟩,
   fun ⟨as, has⟩ => DaoliKernelExport.Exists.mk (listMapOfLean unitOfLean as) (leaves_trace_ofLean has rfl rfl)⟩

theorem detProc_step_iff {S : Type v} (st : S → S) (s : S) (a : DaoliKernelExport.Unit) (t : S) :
    Process.step.{v, 0} S DaoliKernelExport.Unit
        (DaoliKernelExport.Process.mk (fun u _ w => DEq.{v + 1} S w (st u))) s a t ↔
      (Becoming.detProcess st).step s (unitToLean a) t :=
  deq_iff_eq t (st s)

theorem detProc_trace_toLean {S : Type v} (st : S → S) {s t : S}
    {as : DaoliKernelExport.List.{0} DaoliKernelExport.Unit}
    (h : DaoliKernelExport.Trace.{v, 0} S DaoliKernelExport.Unit
      (DaoliKernelExport.Process.mk (fun u _ w => DEq.{v + 1} S w (st u))) s as t) :
    Generative.Trace (Becoming.detProcess st) s (listMapToLean unitToLean as) t := by
  induction h with
  | nil s0 => exact .nil s0
  | cons _ _ _ _ _ hSt _ ih => exact .cons ((detProc_step_iff st _ _ _).mp hSt) ih

theorem detProc_trace_ofLean {S : Type v} (st : S → S) {s t : S} {as : _root_.List _root_.Unit}
    (h : Generative.Trace (Becoming.detProcess st) s as t) :
    DaoliKernelExport.Trace.{v, 0} S DaoliKernelExport.Unit
      (DaoliKernelExport.Process.mk (fun u _ w => DEq.{v + 1} S w (st u))) s (listMapOfLean unitOfLean as) t := by
  induction h with
  | nil s0 => exact DaoliKernelExport.Trace.nil s0
  | @cons _ _ _ a _ hSt _ ih =>
    exact DaoliKernelExport.Trace.cons _ _ _ (unitOfLean a) _ ((detProc_step_iff st _ _ _).mpr hSt) ih

theorem detProc_kernel_iff {S : Type v} (st : S → S) (vb : S → Prop) (s : S) :
    DaoliKernelExport.Kernel.{v, 0} S DaoliKernelExport.Unit
        (DaoliKernelExport.Process.mk (fun u _ w => DEq.{v + 1} S w (st u))) vb s ↔
      Becoming.Viability.Kernel (Becoming.detProcess st) vb s := by
  constructor
  · intro hk t ⟨as, hTr⟩
    exact hk t (DaoliKernelExport.Exists.mk (listMapOfLean unitOfLean as) (detProc_trace_ofLean st hTr))
  · intro hk t hR
    have ⟨as, hTr⟩ := (dexists_iff_exists _).mp hR
    exact hk t ⟨listMapToLean unitToLean as, detProc_trace_toLean st hTr⟩

def mkScale {V : Type u} (z0 : V) (le0 : V → V → Prop) (ad : V → V → V)
    (hr : ∀ a, le0 a a) (ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d)) :
    Becoming.Viability.OrderedScale V where
  zero := z0
  add := ad
  le := le0
  le_refl := hr
  le_trans := fun h1 h2 => ht _ _ _ h1 h2
  zero_add := fun a => (deq_iff_eq _ _).mp (hza a)
  add_zero := fun a => (deq_iff_eq _ _).mp (haz a)
  add_le_add := fun h1 h2 => ha _ _ _ _ h1 h2

def mkTube {V : Type u} {S : Type v} (M : Becoming.Viability.OrderedScale V)
    (d : S → S → V) (qr : ∀ x, d x x = M.zero) (qt : ∀ x y z, M.le (d x z) (M.add (d x y) (d y z)))
    (st rf : S → S) (vb : S → Prop) (gn : V → V) (ep rd : V)
    (gm : ∀ r1 r2, M.le r1 r2 → M.le (gn r1) (gn r2)) (rc : M.le (M.add (gn rd) ep) rd)
    (sc : ∀ s, M.le (d (st s) (rf (st s))) (M.add (gn (d s (rf s))) ep))
    (ts : ∀ s, M.le (d s (rf s)) rd → vb s) :
    Becoming.Viability.ScaleTube M S where
  metric := ⟨d, qr, qt⟩
  step := st
  ref := rf
  viable := vb
  gain := gn
  ε := ep
  radius := rd
  gain_mono := fun h => gm _ _ h
  radius_closed := rc
  step_contract := sc
  tube_sound := ts

-- ============================================================================
-- 2. Section 1: Core Viability & Disturbed Kernel Theorems (11 theorems)
-- ============================================================================

-- (1) inv_iff_closed
def inv_iff_closed_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (K : S → Prop),
    DAnd (Invariant.{u, v} S A P K → Closed.{u} S (StepRel.{u, v} S A P) K)
         (Closed.{u} S (StepRel.{u, v} S A P) K → Invariant.{u, v} S A P K)

def inv_iff_closed_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} (P : Generative.Process S A) (K : S → Prop),
    Becoming.Invariant P K ↔ Becoming.Kernel.Modal.Closed (Becoming.Kernel.Modal.procStepRel P) K

theorem inv_iff_closed_wen_witness : inv_iff_closed_wen_stmt.{u, v} :=
  @DaoliKernelExport.inv_iff_closed.{u, v}

theorem inv_iff_closed_becoming_witness : inv_iff_closed_becoming_stmt.{u, v} :=
  fun {_ _} P K => (Becoming.Kernel.Modal.closed_iff_process_invariant (P := P) (I := K)).symm

theorem inv_iff_closed_equiv : inv_iff_closed_wen_stmt.{u, v} ↔ inv_iff_closed_becoming_stmt.{u, v} :=
  ⟨fun hWen S A P K =>
    let hRaw := (dand_iff_and _ _).mp (hWen S A (leanToProc P) K)
    ⟨fun hi => (closed_iff P K).mp (hRaw.1 hi), fun hc => hRaw.2 ((closed_iff P K).mpr hc)⟩,
   fun hBec _ _ P K =>
    let hRaw := hBec (procToLean P) K
    (dand_iff_and _ _).mpr ⟨fun hi => (closed_iff (procToLean P) K).mpr (hRaw.mp hi),
      fun hc => hRaw.mpr ((closed_iff (procToLean P) K).mp hc)⟩⟩

-- (2) kernel_iff_gfp
def kernel_iff_gfp_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop) (s : S),
    DAnd (DaoliKernelExport.Kernel.{u, v} S A P guard s → Gfp.{u} S (guardBoxOp.{u} S (StepRel.{u, v} S A P) guard) s)
         (Gfp.{u} S (guardBoxOp.{u} S (StepRel.{u, v} S A P) guard) s → DaoliKernelExport.Kernel.{u, v} S A P guard s)

def kernel_iff_gfp_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard : S → Prop} {s : S},
    Becoming.Viability.Kernel P guard s ↔
      Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) s

theorem kernel_iff_gfp_wen_witness : kernel_iff_gfp_wen_stmt.{u, v} :=
  @DaoliKernelExport.kernel_iff_gfp.{u, v}

theorem kernel_iff_gfp_becoming_witness : kernel_iff_gfp_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} => Becoming.Viability.kernel_iff_gfp

theorem kernel_iff_gfp_equiv : kernel_iff_gfp_wen_stmt.{u, v} ↔ kernel_iff_gfp_becoming_stmt.{u, v} :=
  ⟨fun hWen S A P guard s =>
    let hRaw := (dand_iff_and _ _).mp (hWen S A (leanToProc P) guard s)
    ⟨fun hk => (gfp_guardBox_iff P guard s).mp (hRaw.1 ((kernel_iff P guard s).mpr hk)),
     fun hg => (kernel_iff P guard s).mp (hRaw.2 ((gfp_guardBox_iff P guard s).mpr hg))⟩,
   fun hBec S A P guard s =>
    let hRaw := @hBec S A (procToLean P) guard s
    (dand_iff_and _ _).mpr
      ⟨fun hk => (gfp_guardBox_iff (procToLean P) guard s).mpr (hRaw.mp ((kernel_iff (procToLean P) guard s).mp hk)),
       fun hg => (kernel_iff (procToLean P) guard s).mpr (hRaw.mpr ((gfp_guardBox_iff (procToLean P) guard s).mp hg))⟩⟩

-- (3) kernel_iff_iter
def kernel_iff_iter_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop)
    (all : DaoliKernelExport.List.{u} S), (∀ x, guard x → Mem.{u} S x all) → ∀ s,
    DAnd (DaoliKernelExport.Kernel.{u, v} S A P guard s →
            iter.{u} S (guardBoxOp.{u} S (StepRel.{u, v} S A P) guard) guard (length.{u} S all) s)
         (iter.{u} S (guardBoxOp.{u} S (StepRel.{u, v} S A P) guard) guard (length.{u} S all) s →
            DaoliKernelExport.Kernel.{u, v} S A P guard s)

def kernel_iff_iter_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard : S → Prop}
    {all : _root_.List S}, (∀ x, guard x → x ∈ all) → ∀ {s},
    Becoming.Viability.Kernel P guard s ↔
      Becoming.Iteration.iter (Becoming.regionStep (Becoming.Steps P) guard) guard all.length s

theorem kernel_iff_iter_wen_witness : kernel_iff_iter_wen_stmt.{u, v} :=
  @DaoliKernelExport.kernel_iff_iter.{u, v}

theorem kernel_iff_iter_becoming_witness : kernel_iff_iter_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} within {_} => Becoming.Viability.kernel_iff_iter within

theorem kernel_iff_iter_equiv : kernel_iff_iter_wen_stmt.{u, v} ↔ kernel_iff_iter_becoming_stmt.{u, v} :=
  ⟨fun hWen S A P guard all within s =>
    let hRaw := (dand_iff_and _ _).mp
      (hWen S A (leanToProc P) guard (leanToList all) (fun x hx => (mem_leanToList_iff x all).mpr (within x hx)) s)
    ⟨fun hk => by
       have hi := hRaw.1 ((kernel_iff P guard s).mpr hk)
       rw [length_leanToList_dn] at hi
       exact (iter_guardBox_dn_iff P guard all.length s).mp hi,
     fun hi => (kernel_iff P guard s).mp (hRaw.2 (by
       rw [length_leanToList_dn]
       exact (iter_guardBox_dn_iff P guard all.length s).mpr hi))⟩,
   fun hBec S A P guard all within s =>
    let hRaw := @hBec S A (procToLean P) guard (listToLean all)
      (fun x hx => (mem_listToLean_iff x all).mp (within x hx)) s
    (dand_iff_and _ _).mpr
      ⟨fun hk => by
         have hi := hRaw.mp ((kernel_iff (procToLean P) guard s).mp hk)
         rw [← length_listToLean] at hi
         exact (iter_guardBox_nat_iff (procToLean P) guard (length.{u} S all) s).mpr hi,
       fun hi => (kernel_iff (procToLean P) guard s).mpr (hRaw.mpr (by
         rw [← length_listToLean]
         exact (iter_guardBox_nat_iff (procToLean P) guard (length.{u} S all) s).mp hi))⟩⟩

-- (4) Certificate.kernel
def Certificate_kernel_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard K : S → Prop),
    Certificate.{u, v} S A P guard K → ∀ s, K s → DaoliKernelExport.Kernel.{u, v} S A P guard s

def Certificate_kernel_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard K : S → Prop},
    Becoming.Viability.Certificate P guard K → ∀ {s}, K s → Becoming.Viability.Kernel P guard s

theorem Certificate_kernel_wen_witness : Certificate_kernel_wen_stmt.{u, v} :=
  @DaoliKernelExport.Certificate.kernel.{u, v}

theorem Certificate_kernel_becoming_witness : Certificate_kernel_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} hCert {_} hs => Becoming.Viability.Certificate.kernel hCert hs

theorem Certificate_kernel_equiv :
    Certificate_kernel_wen_stmt.{u, v} ↔ Certificate_kernel_becoming_stmt.{u, v} :=
  ⟨fun hWen S A P guard K hCert s hs =>
    (kernel_iff P guard s).mp (hWen S A (leanToProc P) guard K ((cert_iff P guard K).mpr hCert) s hs),
   fun hBec _ _ P guard K hCert s hs =>
    (kernel_iff (procToLean P) guard s).mpr (hBec ((cert_iff (procToLean P) guard K).mp hCert) hs)⟩

-- (5) kernel_certificate
def kernel_certificate_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop),
    Certificate.{u, v} S A P guard (DaoliKernelExport.Kernel.{u, v} S A P guard)

def kernel_certificate_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} (P : Generative.Process S A) (guard : S → Prop),
    Becoming.Viability.Certificate P guard (Becoming.Viability.Kernel P guard)

theorem kernel_certificate_wen_witness : kernel_certificate_wen_stmt.{u, v} :=
  @DaoliKernelExport.kernel_certificate.{u, v}

theorem kernel_certificate_becoming_witness : kernel_certificate_becoming_stmt.{u, v} :=
  fun {_ _} P guard => Becoming.Viability.kernel_certificate P guard

theorem kernel_certificate_equiv :
    kernel_certificate_wen_stmt.{u, v} ↔ kernel_certificate_becoming_stmt.{u, v} :=
  ⟨fun hWen S A P guard =>
    let hRaw := (cert_iff P guard (DaoliKernelExport.Kernel.{u, v} S A (leanToProc P) guard)).mp
      (hWen S A (leanToProc P) guard)
    ⟨fun s hs => hRaw.within s ((kernel_iff P guard s).mpr hs),
     fun s a t hSt hs => (kernel_iff P guard t).mp (hRaw.closed s a t hSt ((kernel_iff P guard s).mpr hs))⟩,
   fun hBec S A P guard =>
    let hRaw := hBec (procToLean P) guard
    (cert_iff (procToLean P) guard (DaoliKernelExport.Kernel.{u, v} S A P guard)).mpr
      ⟨fun s hs => hRaw.within s ((kernel_iff (procToLean P) guard s).mp hs),
       fun s a t hSt hs => (kernel_iff (procToLean P) guard t).mpr (hRaw.closed s a t hSt ((kernel_iff (procToLean P) guard s).mp hs))⟩⟩

-- (6) kernel_iff_certificate
def kernel_iff_certificate_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop) (s : S),
    DAnd (DaoliKernelExport.Kernel.{u, v} S A P guard s →
            DaoliKernelExport.Exists.{u + 1} (S → Prop) fun K => DAnd (K s) (Certificate.{u, v} S A P guard K))
         ((DaoliKernelExport.Exists.{u + 1} (S → Prop) fun K => DAnd (K s) (Certificate.{u, v} S A P guard K)) →
            DaoliKernelExport.Kernel.{u, v} S A P guard s)

def kernel_iff_certificate_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard : S → Prop} {s : S},
    Becoming.Viability.Kernel P guard s ↔ ∃ K : S → Prop, K s ∧ Becoming.Viability.Certificate P guard K

theorem kernel_iff_certificate_wen_witness : kernel_iff_certificate_wen_stmt.{u, v} :=
  @DaoliKernelExport.kernel_iff_certificate.{u, v}

theorem kernel_iff_certificate_becoming_witness : kernel_iff_certificate_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} => Becoming.Viability.kernel_iff_certificate

theorem kernel_iff_certificate_equiv :
    kernel_iff_certificate_wen_stmt.{u, v} ↔ kernel_iff_certificate_becoming_stmt.{u, v} :=
  ⟨fun hWen S A P guard s =>
    let hRaw := (dand_iff_and _ _).mp (hWen S A (leanToProc P) guard s)
    ⟨fun hk =>
       let ⟨K, hK⟩ := (dexists_iff_exists _).mp (hRaw.1 ((kernel_iff P guard s).mpr hk))
       let ⟨hKs, hC⟩ := (dand_iff_and _ _).mp hK
       ⟨K, hKs, (cert_iff P guard K).mp hC⟩,
     fun ⟨K, hKs, hC⟩ =>
       (kernel_iff P guard s).mp (hRaw.2 (DaoliKernelExport.Exists.mk K ((dand_iff_and _ _).mpr ⟨hKs, (cert_iff P guard K).mpr hC⟩)))⟩,
   fun hBec S A P guard s =>
    let hRaw := @hBec S A (procToLean P) guard s
    (dand_iff_and _ _).mpr
      ⟨fun hk =>
         let ⟨K, hKs, hC⟩ := hRaw.mp ((kernel_iff (procToLean P) guard s).mp hk)
         DaoliKernelExport.Exists.mk K ((dand_iff_and _ _).mpr ⟨hKs, (cert_iff (procToLean P) guard K).mpr hC⟩),
       fun hEx =>
         let ⟨K, hK⟩ := (dexists_iff_exists _).mp hEx
         let ⟨hKs, hC⟩ := (dand_iff_and _ _).mp hK
         (kernel_iff (procToLean P) guard s).mpr (hRaw.mpr ⟨K, hKs, (cert_iff (procToLean P) guard K).mp hC⟩)⟩⟩

-- (7) kernel_largest
def kernel_largest_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop),
    DAnd (Certificate.{u, v} S A P guard (DaoliKernelExport.Kernel.{u, v} S A P guard))
         (∀ K : S → Prop, Certificate.{u, v} S A P guard K → ∀ s, K s → DaoliKernelExport.Kernel.{u, v} S A P guard s)

def kernel_largest_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} (P : Generative.Process S A) (guard : S → Prop),
    Becoming.Viability.Certificate P guard (Becoming.Viability.Kernel P guard) ∧
    ∀ K : S → Prop, Becoming.Viability.Certificate P guard K → ∀ s, K s → Becoming.Viability.Kernel P guard s

theorem kernel_largest_wen_witness : kernel_largest_wen_stmt.{u, v} :=
  @DaoliKernelExport.kernel_largest.{u, v}

theorem kernel_largest_becoming_witness : kernel_largest_becoming_stmt.{u, v} :=
  fun {_ _} P guard => @Becoming.Viability.kernel_largest _ _ P guard

theorem kernel_largest_equiv : kernel_largest_wen_stmt.{u, v} ↔ kernel_largest_becoming_stmt.{u, v} :=
  ⟨fun hWen S A P guard =>
    let hRaw := (dand_iff_and _ _).mp (hWen S A (leanToProc P) guard)
    let hC := (dand_iff_and _ _).mp hRaw.1
    ⟨⟨fun s hs => hC.1 s ((kernel_iff P guard s).mpr hs),
      fun s a t hSt hs => (kernel_iff P guard t).mp (hC.2 s a t hSt ((kernel_iff P guard s).mpr hs))⟩,
     fun K hCert s hs => (kernel_iff P guard s).mp (hRaw.2 K ((cert_iff P guard K).mpr hCert) s hs)⟩,
   fun hBec _ _ P guard =>
    let hRaw := hBec (procToLean P) guard
    (dand_iff_and _ _).mpr
      ⟨(dand_iff_and _ _).mpr
         ⟨fun s hs => hRaw.1.within s ((kernel_iff (procToLean P) guard s).mp hs),
          fun s a t hSt hs => (kernel_iff (procToLean P) guard t).mpr (hRaw.1.closed s a t hSt ((kernel_iff (procToLean P) guard s).mp hs))⟩,
       fun K hCert s hs => (kernel_iff (procToLean P) guard s).mpr (hRaw.2 K ((cert_iff (procToLean P) guard K).mp hCert) s hs)⟩⟩

-- (8) kernel_step_iff
def kernel_step_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop) (s : S),
    DAnd (DaoliKernelExport.Kernel.{u, v} S A P guard s →
            DAnd (guard s) (∀ a t, Process.step.{u, v} S A P s a t → DaoliKernelExport.Kernel.{u, v} S A P guard t))
         (DAnd (guard s) (∀ a t, Process.step.{u, v} S A P s a t → DaoliKernelExport.Kernel.{u, v} S A P guard t) →
            DaoliKernelExport.Kernel.{u, v} S A P guard s)

def kernel_step_iff_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard : S → Prop} {s : S},
    Becoming.Viability.Kernel P guard s ↔ guard s ∧ ∀ a t, P.step s a t → Becoming.Viability.Kernel P guard t

theorem kernel_step_iff_wen_witness : kernel_step_iff_wen_stmt.{u, v} :=
  @DaoliKernelExport.kernel_step_iff.{u, v}

theorem kernel_step_iff_becoming_witness : kernel_step_iff_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} => Becoming.Viability.kernel_step_iff

theorem kernel_step_iff_equiv :
    kernel_step_iff_wen_stmt.{u, v} ↔ kernel_step_iff_becoming_stmt.{u, v} :=
  ⟨fun hWen S A P guard s =>
    let hRaw := (dand_iff_and _ _).mp (hWen S A (leanToProc P) guard s)
    ⟨fun hk =>
       let hS := (dand_iff_and _ _).mp (hRaw.1 ((kernel_iff P guard s).mpr hk))
       ⟨hS.1, fun a t hSt => (kernel_iff P guard t).mp (hS.2 a t hSt)⟩,
     fun ⟨hg, hNext⟩ =>
       (kernel_iff P guard s).mp (hRaw.2 ((dand_iff_and _ _).mpr ⟨hg, fun a t hSt => (kernel_iff P guard t).mpr (hNext a t hSt)⟩))⟩,
   fun hBec S A P guard s =>
    let hRaw := @hBec S A (procToLean P) guard s
    (dand_iff_and _ _).mpr
      ⟨fun hk =>
         let hS := hRaw.mp ((kernel_iff (procToLean P) guard s).mp hk)
         (dand_iff_and _ _).mpr ⟨hS.1, fun a t hSt => (kernel_iff (procToLean P) guard t).mpr (hS.2 a t hSt)⟩,
       fun hPair =>
         let hS := (dand_iff_and _ _).mp hPair
         (kernel_iff (procToLean P) guard s).mpr (hRaw.mpr ⟨hS.1, fun a t hSt => (kernel_iff (procToLean P) guard t).mp (hS.2 a t hSt)⟩)⟩⟩

-- (9) Kernel.mono
def Kernel_mono_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard guard' : S → Prop),
    (∀ s, guard s → guard' s) → ∀ s,
    DaoliKernelExport.Kernel.{u, v} S A P guard s → DaoliKernelExport.Kernel.{u, v} S A P guard' s

def Kernel_mono_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard guard' : S → Prop},
    (∀ s, guard s → guard' s) → ∀ {s},
    Becoming.Viability.Kernel P guard s → Becoming.Viability.Kernel P guard' s

theorem Kernel_mono_wen_witness : Kernel_mono_wen_stmt.{u, v} :=
  @DaoliKernelExport.Kernel.mono.{u, v}

theorem Kernel_mono_becoming_witness : Kernel_mono_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} hW {_} hK => Becoming.Viability.Kernel.mono hW hK

theorem Kernel_mono_equiv : Kernel_mono_wen_stmt.{u, v} ↔ Kernel_mono_becoming_stmt.{u, v} :=
  ⟨fun hWen S A P guard guard' hW s hK =>
    (kernel_iff P guard' s).mp (hWen S A (leanToProc P) guard guard' hW s ((kernel_iff P guard s).mpr hK)),
   fun hBec _ _ P guard guard' hW s hK =>
    (kernel_iff (procToLean P) guard' s).mpr (hBec hW ((kernel_iff (procToLean P) guard s).mp hK))⟩

-- (10) within_not_kernel
def within_not_kernel_wen_stmt : Prop :=
  DAnd (DEq.{1} DBool DBool.btrue DBool.btrue)
       (DaoliKernelExport.Kernel.{0, 0} DBool DaoliKernelExport.Unit leavesProc
          (fun b => DEq.{1} DBool b DBool.btrue) DBool.btrue → DFalse)

def within_not_kernel_becoming_stmt : Prop :=
  (fun b : Bool => b = true) true ∧
    ¬ Becoming.Viability.Kernel Becoming.Viability.Leaves.process (fun b => b = true) true

theorem within_not_kernel_wen_witness : within_not_kernel_wen_stmt :=
  DaoliKernelExport.within_not_kernel

theorem within_not_kernel_becoming_witness : within_not_kernel_becoming_stmt :=
  Becoming.Viability.Leaves.within_not_kernel

theorem within_not_kernel_equiv :
    within_not_kernel_wen_stmt ↔ within_not_kernel_becoming_stmt := by
  constructor
  · intro hWen
    have hRaw := (dand_iff_and _ _).mp hWen
    refine ⟨rfl, fun hK => (dfalse_iff_false).mp (hRaw.2 fun t hR => ?_)⟩
    exact (deq_iff_eq _ _).mpr (bool_to_inj (hK (boolToLean t) ((leaves_reach_iff t).mp hR)))
  · intro ⟨_, hNK⟩
    refine (dand_iff_and _ _).mpr ⟨DEq.refl, fun hK => (dnot_iff_not _).mpr hNK fun t hR => ?_⟩
    have hEq := (deq_iff_eq _ _).mp (hK (boolOfLean t) ((leaves_reach_iff (boolOfLean t)).mpr (by
      cases t <;> exact hR)))
    cases t <;> cases hEq <;> rfl

-- (11) certificate_disturbed_iff
def certificate_disturbed_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (adm : A → Prop) (guard K : S → Prop),
    DAnd (Certificate.{u, v} S A (disturbed.{u, v} S A f adm) guard K →
            DAnd (∀ x, K x → guard x) (∀ x a, adm a → K x → K (f x a)))
         (DAnd (∀ x, K x → guard x) (∀ x a, adm a → K x → K (f x a)) →
            Certificate.{u, v} S A (disturbed.{u, v} S A f adm) guard K)

def certificate_disturbed_iff_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {f : S → A → S} {adm : A → Prop} {guard K : S → Prop},
    Becoming.Viability.Certificate (Becoming.Viability.disturbed f adm) guard K ↔
      (∀ x, K x → guard x) ∧ ∀ x a, adm a → K x → K (f x a)

theorem certificate_disturbed_iff_wen_witness : certificate_disturbed_iff_wen_stmt.{u, v} :=
  @DaoliKernelExport.certificate_disturbed_iff.{u, v}

theorem certificate_disturbed_iff_becoming_witness : certificate_disturbed_iff_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _ _} => Becoming.Viability.certificate_disturbed_iff

theorem certificate_disturbed_iff_equiv :
    certificate_disturbed_iff_wen_stmt.{u, v} ↔ certificate_disturbed_iff_becoming_stmt.{u, v} := by
  constructor
  · intro hWen S A f adm guard K
    have hRaw := (dand_iff_and _ _).mp (hWen S A f adm guard K)
    constructor
    · intro hCert
      refine (dand_iff_and _ _).mp (hRaw.1 ((dand_iff_and _ _).mpr ⟨hCert.within, fun s a t hSt hs => ?_⟩))
      exact hCert.closed s a t ⟨(dand_iff_and _ _).mp hSt |>.1, (deq_iff_eq _ _).mp ((dand_iff_and _ _).mp hSt |>.2)⟩ hs
    · intro hPair
      have hC := (dand_iff_and _ _).mp (hRaw.2 ((dand_iff_and _ _).mpr hPair))
      exact ⟨hC.1, fun s a t ⟨hAdm, hEq⟩ hs => hC.2 s a t ((dand_iff_and _ _).mpr ⟨hAdm, (deq_iff_eq _ _).mpr hEq⟩) hs⟩
  · intro hBec S A f adm guard K
    have hRaw := @hBec S A f adm guard K
    refine (dand_iff_and _ _).mpr ⟨fun hCert => ?_, fun hPair => ?_⟩
    · have hC := (dand_iff_and _ _).mp hCert
      refine (dand_iff_and _ _).mpr (hRaw.mp ⟨hC.1, fun s a t ⟨hAdm, hEq⟩ hs => ?_⟩)
      exact hC.2 s a t ((dand_iff_and _ _).mpr ⟨hAdm, (deq_iff_eq _ _).mpr hEq⟩) hs
    · have hC := hRaw.mpr ((dand_iff_and _ _).mp hPair)
      refine (dand_iff_and _ _).mpr ⟨hC.within, fun s a t hSt hs => ?_⟩
      have hP := (dand_iff_and _ _).mp hSt
      exact hC.closed s a t ⟨hP.1, (deq_iff_eq _ _).mp hP.2⟩ hs

-- ============================================================================
-- 3. Section 2: ScaleTube Bridges (3 theorems)
-- ============================================================================

-- (12) ScaleTube_toViabilityInvariant
def ScaleTube_toViabilityInvariant_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (le0 : V → V → Prop) (ad : V → V → V),
    (∀ a, le0 a a) → (∀ a b c, le0 a b → le0 b c → le0 a c) →
    (∀ a, DEq.{u + 1} V (ad z0 a) a) → (∀ a, DEq.{u + 1} V (ad a z0) a) →
    (∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d)) →
    ∀ (S : Type v) (d : S → S → V), (∀ x, DEq.{u + 1} V (d x x) z0) →
    (∀ x y z, le0 (d x z) (ad (d x y) (d y z))) →
    ∀ (st rf : S → S) (gn : V → V) (ep rd : V),
    (∀ r1 r2, le0 r1 r2 → le0 (gn r1) (gn r2)) → le0 (ad (gn rd) ep) rd →
    (∀ s, le0 (d (st s) (rf (st s))) (ad (gn (d s (rf s))) ep)) →
    Invariant.{v, 0} S DaoliKernelExport.Unit
      (DaoliKernelExport.Process.mk (fun u0 _ t => DEq.{v + 1} S t (st u0)))
      (fun s => le0 (d s (rf s)) rd)

def ScaleTube_toViabilityInvariant_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Viability.OrderedScale V} {S : Type v}
    (T : Becoming.Viability.ScaleTube M S),
    Becoming.Invariant (Becoming.detProcess T.step) T.tubeSet

theorem ScaleTube_toViabilityInvariant_wen_witness : ScaleTube_toViabilityInvariant_wen_stmt.{u, v} :=
  @DaoliKernelExport.ScaleTube_toViabilityInvariant.{u, v}

theorem ScaleTube_toViabilityInvariant_becoming_witness :
    ScaleTube_toViabilityInvariant_becoming_stmt.{u, v} :=
  fun {_ _ _} T => Becoming.Viability.ScaleTube.toViabilityInvariant T

theorem ScaleTube_toViabilityInvariant_equiv :
    ScaleTube_toViabilityInvariant_wen_stmt.{u, v} ↔ ScaleTube_toViabilityInvariant_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ M _} T s _ t hSt hs =>
    hWen _ M.zero M.le M.add M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
      _ T.metric.d (fun x => (deq_iff_eq _ _).mpr (T.metric.refl x)) T.metric.tri
      T.step T.ref T.gain T.ε T.radius (fun _ _ h => T.gain_mono h) T.radius_closed T.step_contract
      s DaoliKernelExport.Unit.star t ((deq_iff_eq _ _).mpr hSt) hs,
   fun hBec _ z0 le0 ad hr ht hza haz ha _ d qr qt st rf gn ep rd gm rc sc s _ t hSt hs =>
    let M := mkScale z0 le0 ad hr ht hza haz ha
    let T := mkTube M d (fun x => (deq_iff_eq _ _).mp (qr x)) qt st rf (fun _ => True) gn ep rd gm rc sc (fun _ _ => trivial)
    hBec T s () t ((deq_iff_eq _ _).mp hSt) hs⟩

-- (13) ScaleTube_toViabilityCertificate
def ScaleTube_toViabilityCertificate_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (le0 : V → V → Prop) (ad : V → V → V),
    (∀ a, le0 a a) → (∀ a b c, le0 a b → le0 b c → le0 a c) →
    (∀ a, DEq.{u + 1} V (ad z0 a) a) → (∀ a, DEq.{u + 1} V (ad a z0) a) →
    (∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d)) →
    ∀ (S : Type v) (d : S → S → V), (∀ x, DEq.{u + 1} V (d x x) z0) →
    (∀ x y z, le0 (d x z) (ad (d x y) (d y z))) →
    ∀ (st rf : S → S) (vb : S → Prop) (gn : V → V) (ep rd : V),
    (∀ r1 r2, le0 r1 r2 → le0 (gn r1) (gn r2)) → le0 (ad (gn rd) ep) rd →
    (∀ s, le0 (d (st s) (rf (st s))) (ad (gn (d s (rf s))) ep)) →
    (∀ s, le0 (d s (rf s)) rd → vb s) →
    Certificate.{v, 0} S DaoliKernelExport.Unit
      (DaoliKernelExport.Process.mk (fun u0 _ t => DEq.{v + 1} S t (st u0))) vb
      (fun s => le0 (d s (rf s)) rd)

def ScaleTube_toViabilityCertificate_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Viability.OrderedScale V} {S : Type v}
    (T : Becoming.Viability.ScaleTube M S),
    Becoming.Viability.Certificate (Becoming.detProcess T.step) T.viable T.tubeSet

theorem ScaleTube_toViabilityCertificate_wen_witness :
    ScaleTube_toViabilityCertificate_wen_stmt.{u, v} :=
  @DaoliKernelExport.ScaleTube_toViabilityCertificate.{u, v}

theorem ScaleTube_toViabilityCertificate_becoming_witness :
    ScaleTube_toViabilityCertificate_becoming_stmt.{u, v} :=
  fun {_ _ _} T => Becoming.Viability.ScaleTube.toViabilityCertificate T

theorem ScaleTube_toViabilityCertificate_equiv :
    ScaleTube_toViabilityCertificate_wen_stmt.{u, v} ↔
      ScaleTube_toViabilityCertificate_becoming_stmt.{u, v} := by
  constructor
  · intro hWen V M S T
    have hRaw := (dand_iff_and _ _).mp
      (hWen V M.zero M.le M.add M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
        (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
        (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
        (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
        S T.metric.d (fun x => (deq_iff_eq _ _).mpr (T.metric.refl x)) T.metric.tri
        T.step T.ref T.viable T.gain T.ε T.radius
        (fun _ _ h => T.gain_mono h) T.radius_closed T.step_contract T.tube_sound)
    exact ⟨hRaw.1, fun s _ t hSt hs => hRaw.2 s DaoliKernelExport.Unit.star t ((deq_iff_eq _ _).mpr hSt) hs⟩
  · intro hBec V z0 le0 ad hr ht hza haz ha S d qr qt st rf vb gn ep rd gm rc sc ts
    let M := mkScale z0 le0 ad hr ht hza haz ha
    let T := mkTube M d (fun x => (deq_iff_eq _ _).mp (qr x)) qt st rf vb gn ep rd gm rc sc ts
    have hC := hBec T
    exact (dand_iff_and _ _).mpr ⟨hC.within, fun s _ t hSt hs => hC.closed s () t ((deq_iff_eq _ _).mp hSt) hs⟩

-- (14) ScaleTube_certifies_kernel
def ScaleTube_certifies_kernel_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (le0 : V → V → Prop) (ad : V → V → V),
    (∀ a, le0 a a) → (∀ a b c, le0 a b → le0 b c → le0 a c) →
    (∀ a, DEq.{u + 1} V (ad z0 a) a) → (∀ a, DEq.{u + 1} V (ad a z0) a) →
    (∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d)) →
    ∀ (S : Type v) (d : S → S → V), (∀ x, DEq.{u + 1} V (d x x) z0) →
    (∀ x y z, le0 (d x z) (ad (d x y) (d y z))) →
    ∀ (st rf : S → S) (vb : S → Prop) (gn : V → V) (ep rd : V),
    (∀ r1 r2, le0 r1 r2 → le0 (gn r1) (gn r2)) → le0 (ad (gn rd) ep) rd →
    (∀ s, le0 (d (st s) (rf (st s))) (ad (gn (d s (rf s))) ep)) →
    (∀ s, le0 (d s (rf s)) rd → vb s) →
    ∀ s, le0 (d s (rf s)) rd →
    DaoliKernelExport.Kernel.{v, 0} S DaoliKernelExport.Unit
      (DaoliKernelExport.Process.mk (fun u0 _ t => DEq.{v + 1} S t (st u0))) vb s

def ScaleTube_certifies_kernel_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Viability.OrderedScale V} {S : Type v}
    (T : Becoming.Viability.ScaleTube M S) {s : S},
    T.tubeSet s → Becoming.Viability.Kernel (Becoming.detProcess T.step) T.viable s

theorem ScaleTube_certifies_kernel_wen_witness : ScaleTube_certifies_kernel_wen_stmt.{u, v} :=
  @DaoliKernelExport.ScaleTube_certifies_kernel.{u, v}

theorem ScaleTube_certifies_kernel_becoming_witness :
    ScaleTube_certifies_kernel_becoming_stmt.{u, v} :=
  fun {_ _ _} T {_} hs => Becoming.Viability.ScaleTube.certifies_kernel T hs

theorem ScaleTube_certifies_kernel_equiv :
    ScaleTube_certifies_kernel_wen_stmt.{u, v} ↔ ScaleTube_certifies_kernel_becoming_stmt.{u, v} :=
  ⟨fun hWen V M S T s hs =>
    (detProc_kernel_iff T.step T.viable s).mp
      (hWen V M.zero M.le M.add M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
        (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
        (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
        (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
        S T.metric.d (fun x => (deq_iff_eq _ _).mpr (T.metric.refl x)) T.metric.tri
        T.step T.ref T.viable T.gain T.ε T.radius
        (fun _ _ h => T.gain_mono h) T.radius_closed T.step_contract T.tube_sound s hs),
   fun hBec _ z0 le0 ad hr ht hza haz ha _ d qr qt st rf vb gn ep rd gm rc sc ts s hs =>
    let M := mkScale z0 le0 ad hr ht hza haz ha
    let T := mkTube M d (fun x => (deq_iff_eq _ _).mp (qr x)) qt st rf vb gn ep rd gm rc sc ts
    (detProc_kernel_iff st vb s).mpr (hBec T hs)⟩

#print axioms inv_iff_closed_wen_witness
#print axioms inv_iff_closed_becoming_witness
#print axioms inv_iff_closed_equiv
#print axioms kernel_iff_gfp_wen_witness
#print axioms kernel_iff_gfp_becoming_witness
#print axioms kernel_iff_gfp_equiv
#print axioms kernel_iff_iter_wen_witness
#print axioms kernel_iff_iter_becoming_witness
#print axioms kernel_iff_iter_equiv
#print axioms Certificate_kernel_wen_witness
#print axioms Certificate_kernel_becoming_witness
#print axioms Certificate_kernel_equiv
#print axioms kernel_certificate_wen_witness
#print axioms kernel_certificate_becoming_witness
#print axioms kernel_certificate_equiv
#print axioms kernel_iff_certificate_wen_witness
#print axioms kernel_iff_certificate_becoming_witness
#print axioms kernel_iff_certificate_equiv
#print axioms kernel_largest_wen_witness
#print axioms kernel_largest_becoming_witness
#print axioms kernel_largest_equiv
#print axioms kernel_step_iff_wen_witness
#print axioms kernel_step_iff_becoming_witness
#print axioms kernel_step_iff_equiv
#print axioms Kernel_mono_wen_witness
#print axioms Kernel_mono_becoming_witness
#print axioms Kernel_mono_equiv
#print axioms within_not_kernel_wen_witness
#print axioms within_not_kernel_becoming_witness
#print axioms within_not_kernel_equiv
#print axioms certificate_disturbed_iff_wen_witness
#print axioms certificate_disturbed_iff_becoming_witness
#print axioms certificate_disturbed_iff_equiv
#print axioms ScaleTube_toViabilityInvariant_wen_witness
#print axioms ScaleTube_toViabilityInvariant_becoming_witness
#print axioms ScaleTube_toViabilityInvariant_equiv
#print axioms ScaleTube_toViabilityCertificate_wen_witness
#print axioms ScaleTube_toViabilityCertificate_becoming_witness
#print axioms ScaleTube_toViabilityCertificate_equiv
#print axioms ScaleTube_certifies_kernel_wen_witness
#print axioms ScaleTube_certifies_kernel_becoming_witness
#print axioms ScaleTube_certifies_kernel_equiv

end WenCoreEquiv.DeriveViability
