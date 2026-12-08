/-
  ViabilityEquiv.lean — Structural equivalence proof between
  `DaoliKernelExport` (compiled from `daoli-wasm/wen-becoming/存核.wen` via
  `daoli-elab` + `daoli-goal` and verified on both frozen `daoli_kernel_wasm.wasm`
  and Wave 1 `wen-kernel.wasm`) and `Becoming.Kernel.Modal` (3 `guardBoxOp`
  theorems) + `Becoming.Viability` (24 theorems across `Kernel`, `Certificate`,
  `Leaves.within_not_kernel`, `disturbed`/`history`/`extend`, `detProcess`/
  `iterMap`, `strict_mono_le`/`strict_lt_of_lt`, and `trace_split`).

  Pure `Init`-only (axiom-free, hole-free, zero extensionality)
  structural `↔` bridges: zero theorem cross-citations in `_equiv` proofs (`bad_refs = 0`).
-/
import Becoming.Viability
import WenExport.ViabilityExport

set_option autoImplicit false

namespace WenEquivalence.Viability

open DaoliKernelExport

universe u v

-- ============================================================================
-- 1. Core Data & Structural Bridges (DBool, DNat, Unit, List, Process, Trace)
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

theorem natLe_of_dnatLe {a b : DNat} (h : DaoliKernelExport.Le a b) : natOfDn a ≤ natOfDn b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ ih => exact Nat.le_succ_of_le ih

theorem dnatLe_of_natLe {a b : Nat} (h : a ≤ b) :
    DaoliKernelExport.Le (dnOfNat a) (dnOfNat b) := by
  induction h with
  | refl => exact DaoliKernelExport.Le.refl
  | step _ ih => exact DaoliKernelExport.Le.step _ ih

theorem deq_iff_eq {α : Sort _} {a b : α} : DEq α a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by cases h; exact DEq.refl⟩

theorem dand_iff_and {P Q : Prop} : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => by cases h with | conj hp hq => exact ⟨hp, hq⟩,
   fun ⟨hp, hq⟩ => DAnd.conj hp hq⟩

theorem dexists_iff_exists {α : Sort _} {P : α → Prop} :
    DaoliKernelExport.Exists α P ↔ ∃ w : α, P w :=
  ⟨fun h => by cases h with | mk w hw => exact ⟨w, hw⟩,
   fun ⟨w, hw⟩ => DaoliKernelExport.Exists.mk w hw⟩

def unitToKernel : _root_.Unit → DaoliKernelExport.Unit
  | () => DaoliKernelExport.Unit.star

def unitOfKernel : DaoliKernelExport.Unit → _root_.Unit
  | DaoliKernelExport.Unit.star => ()

def listToKernel {α : Type v} : _root_.List α → DaoliKernelExport.List.{v} α
  | [] => DaoliKernelExport.List.nil
  | hd :: tl => DaoliKernelExport.List.cons hd (listToKernel tl)

def listOfKernel {α : Type v} : DaoliKernelExport.List.{v} α → _root_.List α
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons hd tl => hd :: listOfKernel tl

def listMapToKernel {α : Type} {β : Type} (f : α → β) :
    _root_.List α → DaoliKernelExport.List.{0} β
  | [] => DaoliKernelExport.List.nil
  | hd :: tl => DaoliKernelExport.List.cons (f hd) (listMapToKernel f tl)

def listMapOfKernel {α : Type} {β : Type} (f : α → β) :
    DaoliKernelExport.List.{0} α → _root_.List β
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons hd tl => f hd :: listMapOfKernel f tl

theorem list_toKernel_ofKernel {α : Type v} (xs : DaoliKernelExport.List.{v} α) :
    listToKernel (listOfKernel xs) = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => exact congrArg (DaoliKernelExport.List.cons hd) ih

theorem list_ofKernel_toKernel {α : Type v} (xs : _root_.List α) :
    listOfKernel (listToKernel xs) = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => exact congrArg (hd :: ·) ih

theorem length_toKernel {α : Type v} (xs : _root_.List α) :
    DaoliKernelExport.length.{v} α (listToKernel xs) = dnOfNat xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg DNat.succ ih

theorem length_ofKernel {α : Type v} (xs : DaoliKernelExport.List.{v} α) :
    natOfDn (DaoliKernelExport.length.{v} α xs) = (listOfKernel xs).length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem listMap_length_toKernel {α : Type} {β : Type} (f : α → β) (xs : _root_.List α) :
    DaoliKernelExport.length.{0} β (listMapToKernel f xs) = dnOfNat xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg DNat.succ ih

theorem listMap_length_ofKernel {α : Type} {β : Type} (f : α → β) (xs : DaoliKernelExport.List.{0} α) :
    natOfDn (DaoliKernelExport.length.{0} α xs) = (listMapOfKernel f xs).length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem append_toKernel {α : Type v} (w1 w2 : _root_.List α) :
    DaoliKernelExport.append.{v} α (listToKernel w1) (listToKernel w2) = listToKernel (w1 ++ w2) := by
  induction w1 with
  | nil => rfl
  | cons hd _ ih => exact congrArg (DaoliKernelExport.List.cons hd) ih

theorem append_ofKernel {α : Type v} (w1 w2 : DaoliKernelExport.List.{v} α) :
    listOfKernel (DaoliKernelExport.append.{v} α w1 w2) = listOfKernel w1 ++ listOfKernel w2 := by
  induction w1 with
  | nil => rfl
  | cons hd _ ih => exact congrArg (hd :: ·) ih

theorem list_length_append {α : Type v} :
    ∀ (w1 w2 : _root_.List α), (w1 ++ w2).length = w1.length + w2.length
  | [], w2 => (Nat.zero_add w2.length).symm
  | _ :: tl, w2 =>
    (congrArg Nat.succ (list_length_append tl w2)).trans (Nat.succ_add tl.length w2.length).symm

theorem take_append_drop {α : Type v} :
    ∀ (m : Nat) (w : _root_.List α), _root_.List.take m w ++ _root_.List.drop m w = w
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | m + 1, hd :: tl => congrArg (hd :: ·) (take_append_drop m tl)

theorem length_take_of_le {α : Type v} :
    ∀ {m : Nat} {w : _root_.List α}, m ≤ w.length → (_root_.List.take m w).length = m
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ :: _, h => congrArg Nat.succ (length_take_of_le (Nat.le_of_succ_le_succ h))

theorem list_append_inj_left {α : Type v} :
    ∀ {a1 a2 b1 b2 : _root_.List α},
      a1 ++ b1 = a2 ++ b2 → a1.length = a2.length → a1 = a2 ∧ b1 = b2
  | [], [], _, _, heq, _ => ⟨rfl, heq⟩
  | [], _ :: _, _, _, _, hlen => Nat.noConfusion hlen
  | _ :: _, [], _, _, _, hlen => Nat.noConfusion hlen
  | x :: a1, y :: a2, b1, b2, heq, hlen => by
    have hxy : x = y := congrArg (fun l => match l with | [] => x | h :: _ => h) heq
    have hrest : a1 ++ b1 = a2 ++ b2 := congrArg (fun l => match l with | [] => [] | _ :: t => t) heq
    have hlen' : a1.length = a2.length := Nat.succ.inj hlen
    have ⟨ha, hb⟩ := list_append_inj_left hrest hlen'
    exact ⟨hxy ▸ ha ▸ rfl, hb⟩

theorem dmem_iff_mem_toKernel {α : Type v} (a : α) :
    ∀ (xs : _root_.List α), DaoliKernelExport.Mem.{v} α a (listToKernel xs) ↔ a ∈ xs
  | [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | x :: xs =>
    ⟨fun h => by
      cases h with
      | head _ => exact _root_.List.Mem.head _
      | tail _ _ htl => exact _root_.List.Mem.tail x ((dmem_iff_mem_toKernel a xs).mp htl),
     fun h => by
      cases h with
      | head _ => exact DaoliKernelExport.Mem.head _
      | tail _ htl => exact DaoliKernelExport.Mem.tail x _ ((dmem_iff_mem_toKernel a xs).mpr htl)⟩

theorem dmem_iff_mem_ofKernel {α : Type v} (a : α) :
    ∀ (xs : DaoliKernelExport.List.{v} α), DaoliKernelExport.Mem.{v} α a xs ↔ a ∈ listOfKernel xs
  | DaoliKernelExport.List.nil => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | DaoliKernelExport.List.cons x xs =>
    ⟨fun h => by
      cases h with
      | head _ => exact _root_.List.Mem.head _
      | tail _ _ htl => exact _root_.List.Mem.tail x ((dmem_iff_mem_ofKernel a xs).mp htl),
     fun h => by
      cases h with
      | head _ => exact DaoliKernelExport.Mem.head _
      | tail _ htl => exact DaoliKernelExport.Mem.tail x _ ((dmem_iff_mem_ofKernel a xs).mpr htl)⟩

theorem foldl_toKernel {S : Type u} {A : Type v} (f : S → A → S) :
    ∀ (s : S) (xs : _root_.List A),
      DaoliKernelExport.foldl.{u, v} S A f s (listToKernel xs) = xs.foldl f s
  | _, [] => rfl
  | s, a :: xs => foldl_toKernel f (f s a) xs

theorem foldl_ofKernel {S : Type u} {A : Type v} (f : S → A → S) :
    ∀ (s : S) (xs : DaoliKernelExport.List.{v} A),
      DaoliKernelExport.foldl.{u, v} S A f s xs = (listOfKernel xs).foldl f s
  | _, DaoliKernelExport.List.nil => rfl
  | s, DaoliKernelExport.List.cons a xs => foldl_ofKernel f (f s a) xs

theorem history_toKernel {S : Type u} {A : Type v} (f : S → A → S) (s : S) (d : Nat → A) :
    ∀ (n : Nat),
      DaoliKernelExport.history.{u, v} S A f s (fun k => d (natOfDn k)) (dnOfNat n) =
        Becoming.Viability.history f s d n
  | 0 => rfl
  | n + 1 => by
    change f (DaoliKernelExport.history.{u, v} S A f s (fun k => d (natOfDn k)) (dnOfNat n))
        (d (natOfDn (dnOfNat n))) =
      f (Becoming.Viability.history f s d n) (d n)
    rw [history_toKernel f s d n, nat_roundtrip]

theorem history_ofKernel {S : Type u} {A : Type v} (f : S → A → S) (s : S) (d : DNat → A) :
    ∀ (n : DNat),
      DaoliKernelExport.history.{u, v} S A f s d n =
        Becoming.Viability.history f s (fun k => d (dnOfNat k)) (natOfDn n)
  | DNat.zero => rfl
  | DNat.succ n => by
    change f (DaoliKernelExport.history.{u, v} S A f s d n) (d n) =
      f (Becoming.Viability.history f s (fun k => d (dnOfNat k)) (natOfDn n)) (d (dnOfNat (natOfDn n)))
    rw [history_ofKernel f s d n, dnat_roundtrip]

theorem extend_toKernel {A : Type v} (a0 : A) :
    ∀ (plan : _root_.List A) (n : Nat),
      DaoliKernelExport.extend.{v} A (listToKernel plan) a0 (dnOfNat n) =
        Becoming.Viability.extend plan a0 n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, n + 1 => extend_toKernel a0 rest n

theorem extend_ofKernel {A : Type v} (a0 : A) :
    ∀ (plan : DaoliKernelExport.List.{v} A) (n : DNat),
      DaoliKernelExport.extend.{v} A plan a0 n =
        Becoming.Viability.extend (listOfKernel plan) a0 (natOfDn n)
  | DaoliKernelExport.List.nil, _ => rfl
  | DaoliKernelExport.List.cons _ _, DNat.zero => rfl
  | DaoliKernelExport.List.cons _ rest, DNat.succ n => extend_ofKernel a0 rest n

theorem iterMap_toKernel {S : Type u} (g : S → S) :
    ∀ (n : Nat) (x : S),
      DaoliKernelExport.iterMap.{u} S g (dnOfNat n) x = Becoming.Viability.iterMap g n x
  | 0, _ => rfl
  | n + 1, x => iterMap_toKernel g n (g x)

theorem iterMap_ofKernel {S : Type u} (g : S → S) :
    ∀ (n : DNat) (x : S),
      DaoliKernelExport.iterMap.{u} S g n x = Becoming.Viability.iterMap g (natOfDn n) x
  | DNat.zero, _ => rfl
  | DNat.succ n, x => iterMap_ofKernel g n (g x)

noncomputable def procToKernel {S : Type u} {A : Type v} (P : Generative.Process S A) :
    DaoliKernelExport.Process.{u, v} S A :=
  DaoliKernelExport.Process.mk P.step

noncomputable def procOfKernel {S : Type u} {A : Type v} (P : DaoliKernelExport.Process.{u, v} S A) :
    Generative.Process S A :=
  ⟨fun s a t => DaoliKernelExport.Process.step.{u, v} S A P s a t⟩

theorem traceToKernel {S : Type u} {A : Type v}
    {P : Generative.Process S A} {PK : DaoliKernelExport.Process.{u, v} S A}
    (hStep : ∀ s a t, P.step s a t → DaoliKernelExport.Process.step.{u, v} S A PK s a t) :
    ∀ {s t : S} {as : _root_.List A},
      Generative.Trace P s as t → DaoliKernelExport.Trace.{u, v} S A PK s (listToKernel as) t
  | _, _, _, .nil s0 => DaoliKernelExport.Trace.nil s0
  | _, _, _, .cons hSt hRest =>
    DaoliKernelExport.Trace.cons _ _ _ _ _ (hStep _ _ _ hSt) (traceToKernel hStep hRest)

theorem traceOfKernel {S : Type u} {A : Type v}
    {P : Generative.Process S A} {PK : DaoliKernelExport.Process.{u, v} S A}
    (hStep : ∀ s a t, DaoliKernelExport.Process.step.{u, v} S A PK s a t → P.step s a t) :
    ∀ {s t : S} {as : DaoliKernelExport.List.{v} A},
      DaoliKernelExport.Trace.{u, v} S A PK s as t → Generative.Trace P s (listOfKernel as) t
  | _, _, _, .nil s0 => Generative.Trace.nil s0
  | _, _, _, .cons _ _ _ _ _ hSt hRest =>
    Generative.Trace.cons (hStep _ _ _ hSt) (traceOfKernel hStep hRest)

theorem traceMapToKernel {S : Type u} {A : Type} {B : Type} (f : A → B)
    {P : Generative.Process S A} {PK : DaoliKernelExport.Process.{u, 0} S B}
    (hStep : ∀ s a t, P.step s a t → DaoliKernelExport.Process.step.{u, 0} S B PK s (f a) t) :
    ∀ {s t : S} {as : _root_.List A},
      Generative.Trace P s as t → DaoliKernelExport.Trace.{u, 0} S B PK s (listMapToKernel f as) t
  | _, _, _, .nil s0 => DaoliKernelExport.Trace.nil s0
  | _, _, _, .cons hSt hRest =>
    DaoliKernelExport.Trace.cons _ _ _ _ _ (hStep _ _ _ hSt) (traceMapToKernel f hStep hRest)

theorem traceMapOfKernel {S : Type u} {A : Type} {B : Type} (f : A → B)
    {P : Generative.Process S B} {PK : DaoliKernelExport.Process.{u, 0} S A}
    (hStep : ∀ s a t, DaoliKernelExport.Process.step.{u, 0} S A PK s a t → P.step s (f a) t) :
    ∀ {s t : S} {as : DaoliKernelExport.List.{0} A},
      DaoliKernelExport.Trace.{u, 0} S A PK s as t → Generative.Trace P s (listMapOfKernel f as) t
  | _, _, _, .nil s0 => Generative.Trace.nil s0
  | _, _, _, .cons _ _ _ _ _ hSt hRest =>
    Generative.Trace.cons (hStep _ _ _ hSt) (traceMapOfKernel f hStep hRest)

theorem reach_toKernel {S : Type u} {A : Type v} (P : Generative.Process S A) {s t : S} :
    Becoming.Reach P s t → DaoliKernelExport.Reach.{u, v} S A (procToKernel P) s t
  | ⟨as, hTr⟩ => DaoliKernelExport.Exists.mk (listToKernel as) (traceToKernel (fun _ _ _ h => h) hTr)

theorem reach_ofKernel {S : Type u} {A : Type v} (P : DaoliKernelExport.Process.{u, v} S A) {s t : S} :
    DaoliKernelExport.Reach.{u, v} S A P s t → Becoming.Reach (procOfKernel P) s t :=
  fun h => by
    cases h with
    | mk as hTr => exact ⟨listOfKernel as, traceOfKernel (fun _ _ _ h => h) hTr⟩

theorem trace_append_helper {S : Type u} {A : Type v} {P : Generative.Process S A} :
    ∀ {s m t : S} {as bs : _root_.List A},
      Generative.Trace P s as m → Generative.Trace P m bs t → Generative.Trace P s (as ++ bs) t
  | _, _, _, [], _, .nil _, h2 => h2
  | _, _, _, _ :: _, _, .cons hSt h1, h2 => .cons hSt (trace_append_helper h1 h2)

theorem withinClosure_of_trace_helper {S : Type u} {A : Type v} {P : Generative.Process S A} :
    ∀ {s t : S} {as : _root_.List A},
      Generative.Trace P s as t → Becoming.«所闭» (Becoming.Steps P) s t
  | _, _, _, .nil _ => fun _ _ hs => hs
  | _, _, _, .cons hSt hRest => fun Q hClosed hs =>
    withinClosure_of_trace_helper hRest Q hClosed (hClosed _ _ hs ⟨_, hSt⟩)

theorem withinClosure_iff_reach {S : Type u} {A : Type v} (P : Generative.Process S A) (s t : S) :
    Becoming.«所闭» (Becoming.Steps P) s t ↔ Becoming.Reach P s t :=
  ⟨fun hW => hW (Becoming.Reach P s)
      (fun _ _ ⟨as, hTr⟩ ⟨a, hSt⟩ => ⟨as ++ [a], trace_append_helper hTr (.cons hSt (.nil _))⟩)
      ⟨[], .nil s⟩,
   fun ⟨_, hTr⟩ => withinClosure_of_trace_helper hTr⟩

theorem postFixed_dtrace_helper {S : Type u} {A : Type v}
    {P : DaoliKernelExport.Process.{u, v} S A} {guard K : S → Prop}
    (hPost : DaoliKernelExport.PostFixed.{u} S
      (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) guard) K) :
    ∀ {s t : S} {as : DaoliKernelExport.List.{v} A},
      DaoliKernelExport.Trace.{u, v} S A P s as t → K s → K t
  | _, _, _, .nil _ => fun hs => hs
  | _, _, _, .cons _ m _ a _ hSt hRest => fun hs =>
    postFixed_dtrace_helper hPost hRest
      ((dand_iff_and.mp (hPost _ hs)).2 m (DaoliKernelExport.Exists.mk a hSt))

theorem gfp_iff_held_struct {S : Type u} {A : Type v}
    (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop) (s : S) :
    DaoliKernelExport.Kernel.{u, v} S A P guard s ↔
      DaoliKernelExport.Held.{u, v} S A P guard s :=
  ⟨fun hK t hReach => by
    cases hK with
    | mk K hPair =>
      cases hPair with
      | conj hPost hKs =>
        cases hReach with
        | mk _ hTr =>
          exact (dand_iff_and.mp (hPost t (postFixed_dtrace_helper hPost hTr hKs))).1,
   fun hHeld =>
    DaoliKernelExport.Exists.mk (DaoliKernelExport.Held.{u, v} S A P guard)
      (DAnd.conj
        (fun u hu => DAnd.conj
          (hu u (DaoliKernelExport.Exists.mk DaoliKernelExport.List.nil (DaoliKernelExport.Trace.nil u)))
          (fun _ hStep t hReach => by
            cases hStep with
            | mk a hSt =>
              cases hReach with
              | mk bs hTr =>
                exact hu t (DaoliKernelExport.Exists.mk (DaoliKernelExport.List.cons a bs)
                  (DaoliKernelExport.Trace.cons _ _ _ _ _ hSt hTr))))
        hHeld)⟩

theorem held_toKernel_iff_kernel {S : Type u} {A : Type v}
    (P : Generative.Process S A) (guard : S → Prop) (s : S) :
    DaoliKernelExport.Held.{u, v} S A (procToKernel P) guard s ↔
      Becoming.Viability.Kernel P guard s :=
  ⟨fun h t hReach => h t (reach_toKernel P hReach),
   fun h t hReach => by
    cases hReach with
    | mk as hTr =>
      exact h t ⟨listOfKernel as, traceOfKernel (P := P) (PK := procToKernel P) (fun _ _ _ h => h) hTr⟩⟩

theorem held_ofKernel_iff_kernel {S : Type u} {A : Type v}
    (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop) (s : S) :
    DaoliKernelExport.Held.{u, v} S A P guard s ↔
      Becoming.Viability.Kernel (procOfKernel P) guard s :=
  ⟨fun h t hReach => by
    rcases hReach with ⟨as, hTr⟩
    exact h t (DaoliKernelExport.Exists.mk (listToKernel as)
      (traceToKernel (P := procOfKernel P) (PK := P) (fun _ _ _ h => h) hTr)),
   fun h t hReach => h t (reach_ofKernel P hReach)⟩

theorem cert_toKernel_iff {S : Type u} {A : Type v}
    (P : Generative.Process S A) (guard K : S → Prop) :
    DaoliKernelExport.Certificate.{u, v} S A (procToKernel P) guard K ↔
      Becoming.Viability.Certificate P guard K :=
  ⟨fun h =>
    have hPair := dand_iff_and.mp h
    ⟨hPair.1, fun s a t hSt hs => hPair.2 s hs t (DaoliKernelExport.Exists.mk a hSt)⟩,
   fun h => DAnd.conj h.within (fun s hs t ⟨a, hSt⟩ => h.closed s a t hSt hs)⟩

theorem cert_ofKernel_iff {S : Type u} {A : Type v}
    (P : DaoliKernelExport.Process.{u, v} S A) (guard K : S → Prop) :
    DaoliKernelExport.Certificate.{u, v} S A P guard K ↔
      Becoming.Viability.Certificate (procOfKernel P) guard K :=
  ⟨fun h =>
    have hPair := dand_iff_and.mp h
    ⟨hPair.1, fun s a t hSt hs => hPair.2 s hs t (DaoliKernelExport.Exists.mk a hSt)⟩,
   fun h => DAnd.conj h.within (fun s hs t ⟨a, hSt⟩ => h.closed s a t hSt hs)⟩

-- ============================================================================
-- 2. Modal `guardBoxOp` Equivalence Proofs (3/3)
-- ============================================================================

-- (1) guardBoxOp_mono
def guardBoxOp_mono_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (guard : S → Prop),
    DaoliKernelExport.MonotoneOp.{u} S (DaoliKernelExport.guardBoxOp.{u} S R guard)

def guardBoxOp_mono_becoming_stmt : Prop :=
  ∀ {S : Type u} (R : S → S → Prop) (guard : S → Prop),
    Becoming.Kernel.Modal.MonotoneOp (Becoming.Kernel.Modal.guardBoxOp R guard)

theorem guardBoxOp_mono_wen_witness : guardBoxOp_mono_wen_stmt.{u} :=
  DaoliKernelExport.guardBoxOp_mono.{u}

theorem guardBoxOp_mono_becoming_witness : guardBoxOp_mono_becoming_stmt.{u} :=
  fun R guard => Becoming.Kernel.Modal.guardBoxOp_mono R guard

theorem guardBoxOp_mono_equiv :
    guardBoxOp_mono_wen_stmt.{u} ↔ guardBoxOp_mono_becoming_stmt.{u} :=
  ⟨fun hWen {_} R guard A B hSub x ⟨hg, hBox⟩ =>
    dand_iff_and.mp (hWen _ R guard A B hSub x (dand_iff_and.mpr ⟨hg, hBox⟩)),
   fun hBec _ R guard A B hSub x hx =>
    dand_iff_and.mpr (hBec R guard A B hSub x (dand_iff_and.mp hx))⟩

-- (2) postFixed_guardBoxOp_iff
def postFixed_guardBoxOp_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (guard K : S → Prop),
    DAnd
      (DaoliKernelExport.PostFixed.{u} S (DaoliKernelExport.guardBoxOp.{u} S R guard) K →
        DAnd (∀ x, K x → guard x) (DaoliKernelExport.Closed.{u} S R K))
      (DAnd (∀ x, K x → guard x) (DaoliKernelExport.Closed.{u} S R K) →
        DaoliKernelExport.PostFixed.{u} S (DaoliKernelExport.guardBoxOp.{u} S R guard) K)

def postFixed_guardBoxOp_iff_becoming_stmt : Prop :=
  ∀ {S : Type u} (R : S → S → Prop) (guard K : S → Prop),
    Becoming.Kernel.Modal.PostFixed (Becoming.Kernel.Modal.guardBoxOp R guard) K ↔
      (∀ x, K x → guard x) ∧ Becoming.Kernel.Modal.Closed R K

theorem postFixed_guardBoxOp_iff_wen_witness : postFixed_guardBoxOp_iff_wen_stmt.{u} :=
  DaoliKernelExport.postFixed_guardBoxOp_iff.{u}

theorem postFixed_guardBoxOp_iff_becoming_witness : postFixed_guardBoxOp_iff_becoming_stmt.{u} :=
  fun R guard K => Becoming.Kernel.Modal.postFixed_guardBoxOp_iff R guard K

theorem postFixed_guardBoxOp_iff_equiv :
    postFixed_guardBoxOp_iff_wen_stmt.{u} ↔ postFixed_guardBoxOp_iff_becoming_stmt.{u} :=
  ⟨fun hWen {_} R guard K =>
    have hK := dand_iff_and.mp (hWen _ R guard K)
    ⟨fun hPost => dand_iff_and.mp (hK.1 (fun x hx => dand_iff_and.mpr (hPost x hx))),
     fun ⟨hW, hC⟩ x hx => dand_iff_and.mp (hK.2 (DAnd.conj hW hC) x hx)⟩,
   fun hBec _ R guard K =>
    DAnd.conj
      (fun hPost => dand_iff_and.mpr ((hBec R guard K).mp (fun x hx => dand_iff_and.mp (hPost x hx))))
      (fun hPair x hx => dand_iff_and.mpr ((hBec R guard K).mpr (dand_iff_and.mp hPair) x hx))⟩

-- (3) postFixed_trace_preserved
def postFixed_trace_preserved_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard K : S → Prop),
    DaoliKernelExport.PostFixed.{u} S
      (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) guard) K →
    ∀ s t as, DaoliKernelExport.Trace.{u, v} S A P s as t → K s → K t

def postFixed_trace_preserved_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard K : S → Prop},
    Becoming.Kernel.Modal.PostFixed
      (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) K →
    ∀ {s t : S} {as : _root_.List A}, Generative.Trace P s as t → K s → K t

theorem postFixed_trace_preserved_wen_witness : postFixed_trace_preserved_wen_stmt.{u, v} :=
  DaoliKernelExport.postFixed_trace_preserved.{u, v}

theorem postFixed_trace_preserved_becoming_witness : postFixed_trace_preserved_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} hPost {_ _ _} hTr hs => Becoming.Kernel.Modal.postFixed_trace_preserved hPost hTr hs

theorem postFixed_trace_preserved_equiv :
    postFixed_trace_preserved_wen_stmt.{u, v} ↔ postFixed_trace_preserved_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ P guard K} hPost {s t as} hTr hs =>
    hWen _ _ (procToKernel P) guard K
      (fun x hx => DAnd.conj (hPost x hx).1 (fun y ⟨a, hSt⟩ => (hPost x hx).2 y ⟨a, hSt⟩))
      s t (listToKernel as) (traceToKernel (fun _ _ _ h => h) hTr) hs,
   fun hBec _ _ P _ _ hPost _ _ _ hTr hs =>
    hBec (P := procOfKernel P)
      (fun x hx =>
        have hP := dand_iff_and.mp (hPost x hx)
        ⟨hP.1, fun y ⟨a, hSt⟩ => hP.2 y (DaoliKernelExport.Exists.mk a hSt)⟩)
      (traceOfKernel (fun _ _ _ h => h) hTr) hs⟩

-- ============================================================================
-- 3. Viability Equivalence Proofs (24/24 Exported Viability Theorems)
-- ============================================================================

-- (4) kernel_iff_held
def kernel_iff_held_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop) (s : S),
    DAnd
      (DaoliKernelExport.Kernel.{u, v} S A P guard s → DaoliKernelExport.Held.{u, v} S A P guard s)
      (DaoliKernelExport.Held.{u, v} S A P guard s → DaoliKernelExport.Kernel.{u, v} S A P guard s)

def kernel_iff_held_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard : S → Prop} {s : S},
    Becoming.Viability.Kernel P guard s ↔
      Becoming.«承» (Becoming.«逆» (Becoming.«所闭» (Becoming.Steps P))) guard s

theorem kernel_iff_held_wen_witness : kernel_iff_held_wen_stmt.{u, v} :=
  DaoliKernelExport.kernel_iff_held.{u, v}

theorem kernel_iff_held_becoming_witness : kernel_iff_held_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} => Becoming.Viability.kernel_iff_held

theorem kernel_iff_held_equiv :
    kernel_iff_held_wen_stmt.{u, v} ↔ kernel_iff_held_becoming_stmt.{u, v} :=
  ⟨fun _ {_ _ P _ s} =>
    ⟨fun hK t hWithin => hK t ((withinClosure_iff_reach P s t).mp hWithin),
     fun hHeld t hReach => hHeld t ((withinClosure_iff_reach P s t).mpr hReach)⟩,
   fun _ _ _ P guard s =>
    DAnd.conj (gfp_iff_held_struct P guard s).mp (gfp_iff_held_struct P guard s).mpr⟩

-- (5) Certificate.kernel
def Certificate_kernel_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A)
    (guard K : S → Prop),
    DaoliKernelExport.Certificate.{u, v} S A P guard K →
    ∀ s : S, K s → DaoliKernelExport.Kernel.{u, v} S A P guard s

def Certificate_kernel_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard K : S → Prop},
    Becoming.Viability.Certificate P guard K →
    ∀ {s : S}, K s → Becoming.Viability.Kernel P guard s

theorem Certificate_kernel_wen_witness : Certificate_kernel_wen_stmt.{u, v} :=
  DaoliKernelExport.Certificate.kernel.{u, v}

theorem Certificate_kernel_becoming_witness : Certificate_kernel_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} cert {_} h => Becoming.Viability.Certificate.kernel cert h

theorem Certificate_kernel_equiv :
    Certificate_kernel_wen_stmt.{u, v} ↔ Certificate_kernel_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ P guard K} cert {s} hs =>
    (held_toKernel_iff_kernel P guard s).mp
      ((gfp_iff_held_struct (procToKernel P) guard s).mp
        (hWen _ _ (procToKernel P) guard K ((cert_toKernel_iff P guard K).mpr cert) s hs)),
   fun hBec _ _ P guard K cert s hs =>
    (gfp_iff_held_struct P guard s).mpr
      ((held_ofKernel_iff_kernel P guard s).mpr
        (hBec ((cert_ofKernel_iff P guard K).mp cert) hs))⟩

-- (6) kernel_certificate
def kernel_certificate_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop),
    DaoliKernelExport.Certificate.{u, v} S A P guard (DaoliKernelExport.Kernel.{u, v} S A P guard)

def kernel_certificate_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} (P : Generative.Process S A) (guard : S → Prop),
    Becoming.Viability.Certificate P guard (Becoming.Viability.Kernel P guard)

theorem kernel_certificate_wen_witness : kernel_certificate_wen_stmt.{u, v} :=
  DaoliKernelExport.kernel_certificate.{u, v}

theorem kernel_certificate_becoming_witness : kernel_certificate_becoming_stmt.{u, v} :=
  fun P guard => Becoming.Viability.kernel_certificate P guard

theorem kernel_certificate_equiv :
    kernel_certificate_wen_stmt.{u, v} ↔ kernel_certificate_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _} P guard =>
    have hCert := dand_iff_and.mp (hWen _ _ (procToKernel P) guard)
    ⟨fun s hs => hCert.1 s ((gfp_iff_held_struct (procToKernel P) guard s).mpr
        ((held_toKernel_iff_kernel P guard s).mpr hs)),
     fun s a t hSt hs =>
      (held_toKernel_iff_kernel P guard t).mp
        ((gfp_iff_held_struct (procToKernel P) guard t).mp
          (hCert.2 s ((gfp_iff_held_struct (procToKernel P) guard s).mpr
            ((held_toKernel_iff_kernel P guard s).mpr hs)) t (DaoliKernelExport.Exists.mk a hSt)))⟩,
   fun hBec S A P guard =>
    have hCert := hBec (procOfKernel P) guard
    DAnd.conj
      (fun s hs => hCert.within s ((held_ofKernel_iff_kernel P guard s).mp
        ((gfp_iff_held_struct P guard s).mp hs)))
      (fun s hs t hStep => by
        cases hStep with
        | mk a hSt =>
          exact (gfp_iff_held_struct P guard t).mpr
            ((held_ofKernel_iff_kernel P guard t).mpr
              (hCert.closed s a t hSt ((held_ofKernel_iff_kernel P guard s).mp
                ((gfp_iff_held_struct P guard s).mp hs)))))⟩

-- (7) kernel_iff_certificate
def kernel_iff_certificate_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A)
    (guard : S → Prop) (s : S),
    DAnd
      (DaoliKernelExport.Kernel.{u, v} S A P guard s →
        DaoliKernelExport.Exists.{u + 1} (S → Prop)
          (fun K => DAnd (DaoliKernelExport.Certificate.{u, v} S A P guard K) (K s)))
      (DaoliKernelExport.Exists.{u + 1} (S → Prop)
          (fun K => DAnd (DaoliKernelExport.Certificate.{u, v} S A P guard K) (K s)) →
        DaoliKernelExport.Kernel.{u, v} S A P guard s)

def kernel_iff_certificate_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard : S → Prop} {s : S},
    Becoming.Viability.Kernel P guard s ↔
      ∃ K : S → Prop, K s ∧ Becoming.Viability.Certificate P guard K

theorem kernel_iff_certificate_wen_witness : kernel_iff_certificate_wen_stmt.{u, v} :=
  DaoliKernelExport.kernel_iff_certificate.{u, v}

theorem kernel_iff_certificate_becoming_witness : kernel_iff_certificate_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} => Becoming.Viability.kernel_iff_certificate

theorem kernel_iff_certificate_equiv :
    kernel_iff_certificate_wen_stmt.{u, v} ↔ kernel_iff_certificate_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ P guard s} =>
    have hK := dand_iff_and.mp (hWen _ _ (procToKernel P) guard s)
    ⟨fun hs =>
      match dexists_iff_exists.mp (hK.1 ((gfp_iff_held_struct (procToKernel P) guard s).mpr
          ((held_toKernel_iff_kernel P guard s).mpr hs))) with
      | ⟨K, hPair⟩ =>
        let p := dand_iff_and.mp hPair
        ⟨K, p.2, (cert_toKernel_iff P guard K).mp p.1⟩,
     fun ⟨K, hs, cert⟩ =>
      (held_toKernel_iff_kernel P guard s).mp
        ((gfp_iff_held_struct (procToKernel P) guard s).mp
          (hK.2 (DaoliKernelExport.Exists.mk K (DAnd.conj ((cert_toKernel_iff P guard K).mpr cert) hs))))⟩,
   fun hBec _ _ P guard s =>
    have hB := hBec (P := procOfKernel P) (guard := guard) (s := s)
    DAnd.conj
      (fun hs =>
        match hB.mp ((held_ofKernel_iff_kernel P guard s).mp ((gfp_iff_held_struct P guard s).mp hs)) with
        | ⟨K, hKs, cert⟩ => DaoliKernelExport.Exists.mk K (DAnd.conj ((cert_ofKernel_iff P guard K).mpr cert) hKs))
      (fun hEx =>
        match dexists_iff_exists.mp hEx with
        | ⟨K, hPair⟩ =>
          let p := dand_iff_and.mp hPair
          (gfp_iff_held_struct P guard s).mpr
            ((held_ofKernel_iff_kernel P guard s).mpr (hB.mpr ⟨K, p.2, (cert_ofKernel_iff P guard K).mp p.1⟩)))⟩

-- (8) kernel_largest
def kernel_largest_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard K : S → Prop),
    DaoliKernelExport.Certificate.{u, v} S A P guard K →
    ∀ s : S, K s → DaoliKernelExport.Kernel.{u, v} S A P guard s

def kernel_largest_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard : S → Prop},
    Becoming.Viability.Certificate P guard (Becoming.Viability.Kernel P guard) ∧
      ∀ K : S → Prop, Becoming.Viability.Certificate P guard K →
        ∀ s, K s → Becoming.Viability.Kernel P guard s

theorem kernel_largest_wen_witness : kernel_largest_wen_stmt.{u, v} :=
  DaoliKernelExport.kernel_largest.{u, v}

theorem kernel_largest_becoming_witness : kernel_largest_becoming_stmt.{u, v} :=
  fun {_ _ _ _} => Becoming.Viability.kernel_largest

theorem kernel_largest_equiv :
    kernel_largest_wen_stmt.{u, v} ↔ kernel_largest_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ P guard} =>
    ⟨⟨fun s hs => hs s ⟨[], .nil s⟩,
      fun _ _ _ hSt hs t' ⟨as, hTr⟩ => hs t' ⟨_ :: as, .cons hSt hTr⟩⟩,
     fun K cert s hs =>
      (held_toKernel_iff_kernel P guard s).mp
        ((gfp_iff_held_struct (procToKernel P) guard s).mp
          (hWen _ _ (procToKernel P) guard K ((cert_toKernel_iff P guard K).mpr cert) s hs))⟩,
   fun hBec _ _ P guard K cert s hs =>
    (gfp_iff_held_struct P guard s).mpr
      ((held_ofKernel_iff_kernel P guard s).mpr
        ((hBec (P := procOfKernel P) (guard := guard)).2 K ((cert_ofKernel_iff P guard K).mp cert) s hs))⟩

-- (9) kernel_step_iff
def kernel_step_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A)
    (guard : S → Prop) (s : S),
    DAnd
      (DaoliKernelExport.Kernel.{u, v} S A P guard s →
        DAnd (guard s)
          (∀ a : A, ∀ t : S, DaoliKernelExport.Process.step.{u, v} S A P s a t →
            DaoliKernelExport.Kernel.{u, v} S A P guard t))
      (DAnd (guard s)
          (∀ a : A, ∀ t : S, DaoliKernelExport.Process.step.{u, v} S A P s a t →
            DaoliKernelExport.Kernel.{u, v} S A P guard t) →
        DaoliKernelExport.Kernel.{u, v} S A P guard s)

def kernel_step_iff_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard : S → Prop} {s : S},
    Becoming.Viability.Kernel P guard s ↔
      guard s ∧ ∀ a t, P.step s a t → Becoming.Viability.Kernel P guard t

theorem kernel_step_iff_wen_witness : kernel_step_iff_wen_stmt.{u, v} :=
  DaoliKernelExport.kernel_step_iff.{u, v}

theorem kernel_step_iff_becoming_witness : kernel_step_iff_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} => Becoming.Viability.kernel_step_iff

theorem kernel_step_iff_equiv :
    kernel_step_iff_wen_stmt.{u, v} ↔ kernel_step_iff_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ P guard s} =>
    have hK := dand_iff_and.mp (hWen _ _ (procToKernel P) guard s)
    ⟨fun hs =>
      have hPair := dand_iff_and.mp (hK.1 ((gfp_iff_held_struct (procToKernel P) guard s).mpr
        ((held_toKernel_iff_kernel P guard s).mpr hs)))
      ⟨hPair.1, fun a t hSt =>
        (held_toKernel_iff_kernel P guard t).mp
          ((gfp_iff_held_struct (procToKernel P) guard t).mp (hPair.2 a t hSt))⟩,
     fun ⟨hg, hNext⟩ =>
      (held_toKernel_iff_kernel P guard s).mp
        ((gfp_iff_held_struct (procToKernel P) guard s).mp
          (hK.2 (DAnd.conj hg (fun a t hSt =>
            (gfp_iff_held_struct (procToKernel P) guard t).mpr
              ((held_toKernel_iff_kernel P guard t).mpr (hNext a t hSt))))))⟩,
   fun hBec _ _ P guard s =>
    have hB := hBec (P := procOfKernel P) (guard := guard) (s := s)
    DAnd.conj
      (fun hs =>
        have hPair := hB.mp ((held_ofKernel_iff_kernel P guard s).mp ((gfp_iff_held_struct P guard s).mp hs))
        DAnd.conj hPair.1 (fun a t hSt =>
          (gfp_iff_held_struct P guard t).mpr
            ((held_ofKernel_iff_kernel P guard t).mpr (hPair.2 a t hSt))))
      (fun hPair =>
        have hp := dand_iff_and.mp hPair
        (gfp_iff_held_struct P guard s).mpr
          ((held_ofKernel_iff_kernel P guard s).mpr
            (hB.mpr ⟨hp.1, fun a t hSt =>
              (held_ofKernel_iff_kernel P guard t).mp ((gfp_iff_held_struct P guard t).mp (hp.2 a t hSt))⟩)))⟩

-- (10) Kernel.mono
def Kernel_mono_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A)
    (guard guard' : S → Prop),
    (∀ s : S, guard s → guard' s) →
    ∀ s : S, DaoliKernelExport.Kernel.{u, v} S A P guard s →
      DaoliKernelExport.Kernel.{u, v} S A P guard' s

def Kernel_mono_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard guard' : S → Prop},
    (∀ s, guard s → guard' s) →
    ∀ {s : S}, Becoming.Viability.Kernel P guard s → Becoming.Viability.Kernel P guard' s

theorem Kernel_mono_wen_witness : Kernel_mono_wen_stmt.{u, v} :=
  DaoliKernelExport.Kernel.mono.{u, v}

theorem Kernel_mono_becoming_witness : Kernel_mono_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} hW {_} hK => Becoming.Viability.Kernel.mono hW hK

theorem Kernel_mono_equiv :
    Kernel_mono_wen_stmt.{u, v} ↔ Kernel_mono_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ P guard guard'} hW {s} hs =>
    (held_toKernel_iff_kernel P guard' s).mp
      ((gfp_iff_held_struct (procToKernel P) guard' s).mp
        (hWen _ _ (procToKernel P) guard guard' hW s
          ((gfp_iff_held_struct (procToKernel P) guard s).mpr
            ((held_toKernel_iff_kernel P guard s).mpr hs)))),
   fun hBec _ _ P guard guard' hW s hs =>
    (gfp_iff_held_struct P guard' s).mpr
      ((held_ofKernel_iff_kernel P guard' s).mpr
        (hBec (P := procOfKernel P) hW
          ((held_ofKernel_iff_kernel P guard s).mp ((gfp_iff_held_struct P guard s).mp hs))))⟩

-- (11) Leaves.within_not_kernel
def within_not_kernel_wen_stmt : Prop :=
  DAnd (DEq.{1} DBool DBool.btrue DBool.btrue)
    (DaoliKernelExport.Kernel.{0, 0} DBool DaoliKernelExport.Unit leaves_process
      (fun b => DEq.{1} DBool b DBool.btrue) DBool.btrue → DFalse)

def within_not_kernel_becoming_stmt : Prop :=
  (fun b : Bool => b = true) true ∧
    ¬ Becoming.Viability.Kernel Becoming.Viability.Leaves.process (fun b => b = true) true

theorem within_not_kernel_wen_witness : within_not_kernel_wen_stmt :=
  DaoliKernelExport.within_not_kernel

theorem within_not_kernel_becoming_witness : within_not_kernel_becoming_stmt :=
  Becoming.Viability.Leaves.within_not_kernel

theorem within_not_kernel_equiv :
    within_not_kernel_wen_stmt ↔ within_not_kernel_becoming_stmt :=
  ⟨fun _ => ⟨rfl, fun hK => Bool.noConfusion (hK false ⟨[()], .cons ⟨rfl, rfl⟩ (.nil false)⟩)⟩,
   fun _ => DAnd.conj DEq.refl fun hK => by
    cases hK with
    | mk K hPair =>
      cases hPair with
      | conj hPost hKt =>
        have hBf : K DBool.bfalse :=
          (dand_iff_and.mp (hPost DBool.btrue hKt)).2 DBool.bfalse
            (DaoliKernelExport.Exists.mk DaoliKernelExport.Unit.star
              (DAnd.conj DEq.refl DEq.refl))
        have hEq := (dand_iff_and.mp (hPost DBool.bfalse hBf)).1
        cases hEq⟩

-- (12) trace_disturbed_iff
def trace_disturbed_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (adm : A → Prop)
    (s t : S) (plan : DaoliKernelExport.List.{v} A),
    DAnd
      (DaoliKernelExport.Trace.{u, v} S A (disturbedProcess.{u, v} S A f adm) s plan t →
        DAnd (∀ a : A, DaoliKernelExport.Mem.{v} A a plan → adm a)
          (DEq.{u + 1} S (DaoliKernelExport.foldl.{u, v} S A f s plan) t))
      (DAnd (∀ a : A, DaoliKernelExport.Mem.{v} A a plan → adm a)
          (DEq.{u + 1} S (DaoliKernelExport.foldl.{u, v} S A f s plan) t) →
        DaoliKernelExport.Trace.{u, v} S A (disturbedProcess.{u, v} S A f adm) s plan t)

def trace_disturbed_iff_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {f : S → A → S} {adm : A → Prop}
    {s t : S} {plan : _root_.List A},
    Generative.Trace (Becoming.Viability.disturbed f adm) s plan t ↔
      (∀ a, a ∈ plan → adm a) ∧ plan.foldl f s = t

theorem trace_disturbed_iff_wen_witness : trace_disturbed_iff_wen_stmt.{u, v} :=
  DaoliKernelExport.trace_disturbed_iff.{u, v}

theorem trace_disturbed_iff_becoming_witness : trace_disturbed_iff_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _ _ _} => Becoming.Viability.trace_disturbed_iff

theorem trace_disturbed_iff_equiv :
    trace_disturbed_iff_wen_stmt.{u, v} ↔ trace_disturbed_iff_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ f adm s t plan} =>
    have hK := dand_iff_and.mp (hWen _ _ f adm s t (listToKernel plan))
    ⟨fun hTr =>
      have hP := dand_iff_and.mp (hK.1 (traceToKernel
        (P := Becoming.Viability.disturbed f adm)
        (PK := disturbedProcess.{u, v} _ _ f adm)
        (fun _ _ _ ⟨hAdm, hEq⟩ => DAnd.conj hAdm (deq_iff_eq.mpr hEq)) hTr))
      ⟨fun a hMem => hP.1 a ((dmem_iff_mem_toKernel a plan).mpr hMem),
       (foldl_toKernel f s plan).symm.trans (deq_iff_eq.mp hP.2)⟩,
     fun ⟨hAdm, hFold⟩ =>
      traceOfKernel
        (P := Becoming.Viability.disturbed f adm)
        (PK := disturbedProcess.{u, v} _ _ f adm)
        (fun _ _ _ hSt =>
          have hp := dand_iff_and.mp hSt
          ⟨hp.1, deq_iff_eq.mp hp.2⟩)
        (hK.2 (DAnd.conj
          (fun a hMem => hAdm a ((dmem_iff_mem_toKernel a plan).mp hMem))
          (deq_iff_eq.mpr ((foldl_toKernel f s plan).trans hFold))))
      |> fun h => by rw [list_ofKernel_toKernel] at h; exact h⟩,
   fun hBec _ _ f adm s t plan =>
    have hB := hBec (f := f) (adm := adm) (s := s) (t := t) (plan := listOfKernel plan)
    DAnd.conj
      (fun hTr =>
        have hP := hB.mp (traceOfKernel
          (P := Becoming.Viability.disturbed f adm)
          (PK := disturbedProcess.{u, v} _ _ f adm)
          (fun _ _ _ hSt =>
            have hp := dand_iff_and.mp hSt
            ⟨hp.1, deq_iff_eq.mp hp.2⟩) hTr)
        DAnd.conj
          (fun a hMem => hP.1 a ((dmem_iff_mem_ofKernel a plan).mp hMem))
          (deq_iff_eq.mpr ((foldl_ofKernel f s plan).trans hP.2)))
      (fun hPair =>
        have hp := dand_iff_and.mp hPair
        traceToKernel
          (P := Becoming.Viability.disturbed f adm)
          (PK := disturbedProcess.{u, v} _ _ f adm)
          (fun _ _ _ ⟨hAdm, hEq⟩ => DAnd.conj hAdm (deq_iff_eq.mpr hEq))
          (hB.mpr ⟨fun a hMem => hp.1 a ((dmem_iff_mem_ofKernel a plan).mpr hMem),
            (foldl_ofKernel f s plan).symm.trans (deq_iff_eq.mp hp.2)⟩)
        |> fun h => by rw [list_toKernel_ofKernel] at h; exact h)⟩

-- (13) certificate_disturbed_iff
def certificate_disturbed_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (adm : A → Prop) (guard K : S → Prop),
    DAnd
      (DaoliKernelExport.Certificate.{u, v} S A (disturbedProcess.{u, v} S A f adm) guard K →
        DAnd (∀ x : S, K x → guard x) (∀ x : S, ∀ a : A, adm a → K x → K (f x a)))
      (DAnd (∀ x : S, K x → guard x) (∀ x : S, ∀ a : A, adm a → K x → K (f x a)) →
        DaoliKernelExport.Certificate.{u, v} S A (disturbedProcess.{u, v} S A f adm) guard K)

def certificate_disturbed_iff_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {f : S → A → S} {adm : A → Prop} {guard K : S → Prop},
    Becoming.Viability.Certificate (Becoming.Viability.disturbed f adm) guard K ↔
      (∀ x, K x → guard x) ∧ ∀ x a, adm a → K x → K (f x a)

theorem certificate_disturbed_iff_wen_witness : certificate_disturbed_iff_wen_stmt.{u, v} :=
  DaoliKernelExport.certificate_disturbed_iff.{u, v}

theorem certificate_disturbed_iff_becoming_witness : certificate_disturbed_iff_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _ _} => Becoming.Viability.certificate_disturbed_iff

theorem certificate_disturbed_iff_equiv :
    certificate_disturbed_iff_wen_stmt.{u, v} ↔ certificate_disturbed_iff_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ f adm guard K} =>
    have hK := dand_iff_and.mp (hWen _ _ f adm guard K)
    ⟨fun cert => dand_iff_and.mp (hK.1 (DAnd.conj cert.within (fun s hs t ⟨a, hAdm, hEq⟩ =>
        cert.closed s a t ⟨hAdm, deq_iff_eq.mp hEq⟩ hs))),
     fun ⟨hW, hC⟩ =>
      have hCert := dand_iff_and.mp (hK.2 (DAnd.conj hW hC))
      ⟨hCert.1, fun s a t ⟨hAdm, hEq⟩ hs =>
        hCert.2 s hs t (DaoliKernelExport.Exists.mk a (DAnd.conj hAdm (deq_iff_eq.mpr hEq)))⟩⟩,
   fun hBec _ _ f adm guard K =>
    have hB := hBec (f := f) (adm := adm) (guard := guard) (K := K)
    DAnd.conj
      (fun hCert =>
        have hc := dand_iff_and.mp hCert
        dand_iff_and.mpr (hB.mp ⟨hc.1, fun s a t ⟨hAdm, hEq⟩ hs =>
          hc.2 s hs t (DaoliKernelExport.Exists.mk a (DAnd.conj hAdm (deq_iff_eq.mpr hEq)))⟩))
      (fun hPair =>
        have hc := hB.mpr (dand_iff_and.mp hPair)
        DAnd.conj hc.within (fun s hs t hStep => by
          cases hStep with
          | mk a hSt =>
            have hp := dand_iff_and.mp hSt
            exact hc.closed s a t ⟨hp.1, deq_iff_eq.mp hp.2⟩ hs))⟩

-- (14) history_reach
def history_reach_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (adm : A → Prop) (s : S) (d : DNat → A),
    (∀ n : DNat, adm (d n)) →
    ∀ n : DNat, DaoliKernelExport.Reach.{u, v} S A (disturbedProcess.{u, v} S A f adm) s
      (DaoliKernelExport.history.{u, v} S A f s d n)

def history_reach_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {f : S → A → S} {adm : A → Prop} {s : S} {d : Nat → A},
    (∀ n, adm (d n)) →
    ∀ n, Becoming.Reach (Becoming.Viability.disturbed f adm) s (Becoming.Viability.history f s d n)

theorem history_reach_wen_witness : history_reach_wen_stmt.{u, v} :=
  DaoliKernelExport.history_reach.{u, v}

theorem history_reach_becoming_witness : history_reach_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _ _} hAdm n => Becoming.Viability.history_reach hAdm n

theorem history_reach_equiv :
    history_reach_wen_stmt.{u, v} ↔ history_reach_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ f adm s d} hAdm n => by
    have hK := hWen _ _ f adm s (fun k => d (natOfDn k)) (fun k => hAdm (natOfDn k)) (dnOfNat n)
    rw [history_toKernel f s d n] at hK
    cases hK with
    | mk as hTr =>
      exact ⟨listOfKernel as, traceOfKernel
        (P := Becoming.Viability.disturbed f adm)
        (PK := disturbedProcess.{u, v} _ _ f adm)
        (fun _ _ _ hSt =>
          have hp := dand_iff_and.mp hSt
          ⟨hp.1, deq_iff_eq.mp hp.2⟩) hTr⟩,
   fun hBec _ _ f adm s d hAdm n => by
    have hB := hBec (f := f) (adm := adm) (s := s) (d := fun k => d (dnOfNat k))
      (fun k => hAdm (dnOfNat k)) (natOfDn n)
    rw [← history_ofKernel f s d n] at hB
    cases hB with
    | intro as hTr =>
      exact DaoliKernelExport.Exists.mk (listToKernel as)
        (traceToKernel
          (P := Becoming.Viability.disturbed f adm)
          (PK := disturbedProcess.{u, v} _ _ f adm)
          (fun _ _ _ ⟨ha, he⟩ => DAnd.conj ha (deq_iff_eq.mpr he)) hTr)⟩

-- (15) extend_admissible
def extend_admissible_wen_stmt : Prop :=
  ∀ (A : Type v) (adm : A → Prop) (a0 : A),
    adm a0 →
    ∀ plan : DaoliKernelExport.List.{v} A,
    (∀ a : A, DaoliKernelExport.Mem.{v} A a plan → adm a) →
    ∀ n : DNat, adm (DaoliKernelExport.extend.{v} A plan a0 n)

def extend_admissible_becoming_stmt : Prop :=
  ∀ {A : Type v} {adm : A → Prop} {a0 : A},
    adm a0 →
    ∀ {plan : _root_.List A},
    (∀ a, a ∈ plan → adm a) →
    ∀ n, adm (Becoming.Viability.extend plan a0 n)

theorem extend_admissible_wen_witness : extend_admissible_wen_stmt.{v} :=
  DaoliKernelExport.extend_admissible.{v}

theorem extend_admissible_becoming_witness : extend_admissible_becoming_stmt.{v} :=
  fun {_ _ _} h0 {_} hAll n => Becoming.Viability.extend_admissible h0 hAll n

theorem extend_admissible_equiv :
    extend_admissible_wen_stmt.{v} ↔ extend_admissible_becoming_stmt.{v} :=
  ⟨fun hWen {_ adm a0} h0 {plan} hAll n => by
    have hK := hWen _ adm a0 h0 (listToKernel plan)
      (fun a hMem => hAll a ((dmem_iff_mem_toKernel a plan).mp hMem)) (dnOfNat n)
    rw [extend_toKernel a0 plan n] at hK
    exact hK,
   fun hBec _ adm a0 h0 plan hAll n => by
    have hB := hBec h0 (fun a hMem => hAll a ((dmem_iff_mem_ofKernel a plan).mpr hMem)) (natOfDn n)
    rw [← extend_ofKernel a0 plan n] at hB
    exact hB⟩

-- (16) history_shift
def history_shift_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (s : S) (d : DNat → A) (k : DNat),
    DEq.{u + 1} S
      (DaoliKernelExport.history.{u, v} S A f s d (DNat.succ k))
      (DaoliKernelExport.history.{u, v} S A f (f s (d DNat.zero)) (fun m => d (DNat.succ m)) k)

def history_shift_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} (f : S → A → S) (s : S) (d : Nat → A) (n : Nat),
    Becoming.Viability.history f s d (n + 1) =
      Becoming.Viability.history f (f s (d 0)) (fun k => d (k + 1)) n

theorem history_shift_wen_witness : history_shift_wen_stmt.{u, v} :=
  DaoliKernelExport.history_shift.{u, v}

theorem history_shift_becoming_witness : history_shift_becoming_stmt.{u, v} :=
  fun {_ _} f s d n => Becoming.Viability.history_shift f s d n

theorem history_shift_equiv :
    history_shift_wen_stmt.{u, v} ↔ history_shift_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _} f s d n => by
    have hK := deq_iff_eq.mp (hWen _ _ f s (fun k => d (natOfDn k)) (dnOfNat n))
    change DaoliKernelExport.history.{u, v} _ _ f s (fun k => d (natOfDn k)) (dnOfNat (n + 1)) =
      DaoliKernelExport.history.{u, v} _ _ f (f s (d 0)) (fun m => d (natOfDn m + 1)) (dnOfNat n) at hK
    rw [history_toKernel f s d (n + 1), history_toKernel f (f s (d 0)) (fun k => d (k + 1)) n] at hK
    exact hK,
   fun hBec _ _ f s d k => by
    have hB := hBec f s (fun n => d (dnOfNat n)) (natOfDn k)
    have hSub : (fun m => d (dnOfNat (m + 1))) = (fun m => d (DNat.succ (dnOfNat m))) := rfl
    change Becoming.Viability.history f s (fun n => d (dnOfNat n)) (natOfDn (DNat.succ k)) =
      Becoming.Viability.history f (f s (d DNat.zero)) (fun m => d (dnOfNat (m + 1))) (natOfDn k) at hB
    rw [hSub, ← history_ofKernel f s d (DNat.succ k), ← history_ofKernel f (f s (d DNat.zero)) (fun m => d (DNat.succ m)) k] at hB
    exact deq_iff_eq.mpr hB⟩

-- (17) history_extend
def history_extend_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (a0 : A)
    (plan : DaoliKernelExport.List.{v} A) (s : S),
    DEq.{u + 1} S
      (DaoliKernelExport.history.{u, v} S A f s (DaoliKernelExport.extend.{v} A plan a0)
        (DaoliKernelExport.length.{v} A plan))
      (DaoliKernelExport.foldl.{u, v} S A f s plan)

def history_extend_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} (f : S → A → S) (a0 : A)
    (plan : _root_.List A) (s : S),
    Becoming.Viability.history f s (Becoming.Viability.extend plan a0) plan.length =
      plan.foldl f s

theorem history_extend_wen_witness : history_extend_wen_stmt.{u, v} :=
  DaoliKernelExport.history_extend.{u, v}

theorem history_extend_becoming_witness : history_extend_becoming_stmt.{u, v} :=
  fun {_ _} f a0 plan s => Becoming.Viability.history_extend f a0 plan s

theorem history_extend_equiv :
    history_extend_wen_stmt.{u, v} ↔ history_extend_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ A} f a0 plan s => by
    have hK := deq_iff_eq.mp (hWen _ _ f a0 (listToKernel plan) s)
    rw [length_toKernel, foldl_toKernel] at hK
    have hHist : ∀ n (d1 d2 : DNat → A), (∀ j, d1 j = d2 j) →
        DaoliKernelExport.history.{u, v} _ _ f s d1 n =
          DaoliKernelExport.history.{u, v} _ _ f s d2 n := by
      intro n d1 d2 hd
      induction n with
      | zero => rfl
      | succ m ih =>
        change f (DaoliKernelExport.history.{u, v} _ _ f s d1 m) (d1 m) =
          f (DaoliKernelExport.history.{u, v} _ _ f s d2 m) (d2 m)
        rw [ih, hd m]
    have hExt : ∀ j : DNat,
        DaoliKernelExport.extend.{v} _ (listToKernel plan) a0 j =
          Becoming.Viability.extend plan a0 (natOfDn j) := by
      intro j
      have h := extend_toKernel a0 plan (natOfDn j)
      rw [dnat_roundtrip] at h
      exact h
    rw [hHist (dnOfNat plan.length) _ _ hExt, history_toKernel] at hK
    exact hK,
   fun hBec _ A f a0 plan s => by
    have hB := hBec f a0 (listOfKernel plan) s
    rw [← length_ofKernel plan, ← foldl_ofKernel f s plan] at hB
    have hHist : ∀ n (d1 d2 : Nat → A), (∀ j, d1 j = d2 j) →
        Becoming.Viability.history f s d1 n =
          Becoming.Viability.history f s d2 n := by
      intro n d1 d2 hd
      induction n with
      | zero => rfl
      | succ m ih =>
        change f (Becoming.Viability.history f s d1 m) (d1 m) =
          f (Becoming.Viability.history f s d2 m) (d2 m)
        rw [ih, hd m]
    have hExt : ∀ j : Nat,
        Becoming.Viability.extend (listOfKernel plan) a0 j =
          DaoliKernelExport.extend.{v} A plan a0 (dnOfNat j) := by
      intro j
      have h := extend_ofKernel a0 plan (dnOfNat j)
      rw [nat_roundtrip] at h
      exact h.symm
    rw [hHist (natOfDn (DaoliKernelExport.length.{v} A plan)) _ _ hExt, ← history_ofKernel] at hB
    exact deq_iff_eq.mpr hB⟩

-- (18) never_leaves_iff_kernel
def never_leaves_iff_kernel_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (adm : A → Prop)
    (a0 : A), adm a0 → ∀ (guard : S → Prop) (s : S),
    DAnd
      ((∀ d : DNat → A, (∀ k : DNat, adm (d k)) → ∀ k : DNat, guard (DaoliKernelExport.history.{u, v} S A f s d k)) →
        DaoliKernelExport.Kernel.{u, v} S A (disturbedProcess.{u, v} S A f adm) guard s)
      (DaoliKernelExport.Kernel.{u, v} S A (disturbedProcess.{u, v} S A f adm) guard s →
        ∀ d : DNat → A, (∀ k : DNat, adm (d k)) → ∀ k : DNat, guard (DaoliKernelExport.history.{u, v} S A f s d k))

def never_leaves_iff_kernel_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {f : S → A → S} {adm : A → Prop} {guard : S → Prop} {s : S}
    {a0 : A}, adm a0 →
    ((∀ d : Nat → A, (∀ n, adm (d n)) → ∀ n, guard (Becoming.Viability.history f s d n)) ↔
      Becoming.Viability.Kernel (Becoming.Viability.disturbed f adm) guard s)

theorem never_leaves_iff_kernel_wen_witness : never_leaves_iff_kernel_wen_stmt.{u, v} :=
  DaoliKernelExport.never_leaves_iff_kernel.{u, v}

theorem never_leaves_iff_kernel_becoming_witness : never_leaves_iff_kernel_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _ _ _} h0 => Becoming.Viability.never_leaves_iff_kernel h0

theorem never_leaves_iff_kernel_equiv :
    never_leaves_iff_kernel_wen_stmt.{u, v} ↔ never_leaves_iff_kernel_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ f adm guard s a0} h0 =>
    have hK := dand_iff_and.mp (hWen _ _ f adm a0 h0 guard s)
    ⟨fun hNever => by
      have hKernel := hK.1 fun d hd k => by
        rw [history_ofKernel]
        exact hNever (fun m => d (dnOfNat m)) (fun m => hd (dnOfNat m)) (natOfDn k)
      have hHeld := (gfp_iff_held_struct (disturbedProcess.{u, v} _ _ f adm) guard s).mp hKernel
      intro t ⟨as, hTr⟩
      exact hHeld t (DaoliKernelExport.Exists.mk (listToKernel as)
        (traceToKernel
          (P := Becoming.Viability.disturbed f adm)
          (PK := disturbedProcess.{u, v} _ _ f adm)
          (fun _ _ _ ⟨ha, he⟩ => DAnd.conj ha (deq_iff_eq.mpr he)) hTr)),
     fun hKernel d hd n => by
      have hHeld : DaoliKernelExport.Held.{u, v} _ _ (disturbedProcess.{u, v} _ _ f adm) guard s := by
        intro t hReach
        cases hReach with
        | mk as hTr =>
          exact hKernel t ⟨listOfKernel as, traceOfKernel
            (P := Becoming.Viability.disturbed f adm)
            (PK := disturbedProcess.{u, v} _ _ f adm)
            (fun _ _ _ hSt =>
              have hp := dand_iff_and.mp hSt
              ⟨hp.1, deq_iff_eq.mp hp.2⟩) hTr⟩
      have hD := hK.2 ((gfp_iff_held_struct (disturbedProcess.{u, v} _ _ f adm) guard s).mpr hHeld)
        (fun k => d (natOfDn k)) (fun k => hd (natOfDn k)) (dnOfNat n)
      rw [history_toKernel] at hD
      exact hD⟩,
   fun hBec _ _ f adm a0 h0 guard s =>
    have hB := hBec (f := f) (adm := adm) (guard := guard) (s := s) h0
    DAnd.conj
      (fun hNever =>
        have hKernel := hB.mp fun d hd n => by
          have hD := hNever (fun k => d (natOfDn k)) (fun k => hd (natOfDn k)) (dnOfNat n)
          rw [history_toKernel] at hD
          exact hD
        (gfp_iff_held_struct (disturbedProcess.{u, v} _ _ f adm) guard s).mpr fun t hReach => by
          cases hReach with
          | mk as hTr =>
            exact hKernel t ⟨listOfKernel as, traceOfKernel
              (P := Becoming.Viability.disturbed f adm)
              (PK := disturbedProcess.{u, v} _ _ f adm)
              (fun _ _ _ hSt =>
                have hp := dand_iff_and.mp hSt
                ⟨hp.1, deq_iff_eq.mp hp.2⟩) hTr⟩)
      (fun hKernel d hd k => by
        have hHeld := (gfp_iff_held_struct (disturbedProcess.{u, v} _ _ f adm) guard s).mp hKernel
        have hKB : Becoming.Viability.Kernel (Becoming.Viability.disturbed f adm) guard s := by
          intro t ⟨as, hTr⟩
          exact hHeld t (DaoliKernelExport.Exists.mk (listToKernel as)
            (traceToKernel
              (P := Becoming.Viability.disturbed f adm)
              (PK := disturbedProcess.{u, v} _ _ f adm)
              (fun _ _ _ ⟨ha, he⟩ => DAnd.conj ha (deq_iff_eq.mpr he)) hTr))
        have hRes := hB.mpr hKB (fun m => d (dnOfNat m)) (fun m => hd (dnOfNat m)) (natOfDn k)
        rw [← history_ofKernel] at hRes
        exact hRes)⟩

-- (19) never_leaves_iff_certificate
def never_leaves_iff_certificate_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (adm : A → Prop)
    (a0 : A), adm a0 → ∀ (guard : S → Prop) (s : S),
    DAnd
      ((∀ d : DNat → A, (∀ k : DNat, adm (d k)) → ∀ k : DNat, guard (DaoliKernelExport.history.{u, v} S A f s d k)) →
        DaoliKernelExport.Exists.{u + 1} (S → Prop)
          (fun K => DAnd (DaoliKernelExport.Certificate.{u, v} S A (disturbedProcess.{u, v} S A f adm) guard K) (K s)))
      (DaoliKernelExport.Exists.{u + 1} (S → Prop)
          (fun K => DAnd (DaoliKernelExport.Certificate.{u, v} S A (disturbedProcess.{u, v} S A f adm) guard K) (K s)) →
        ∀ d : DNat → A, (∀ k : DNat, adm (d k)) → ∀ k : DNat, guard (DaoliKernelExport.history.{u, v} S A f s d k))

def never_leaves_iff_certificate_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {f : S → A → S} {adm : A → Prop} {guard : S → Prop} {s : S}
    {a0 : A}, adm a0 →
    ((∀ d : Nat → A, (∀ n, adm (d n)) → ∀ n, guard (Becoming.Viability.history f s d n)) ↔
      ∃ K : S → Prop, K s ∧ (∀ x, K x → guard x) ∧ ∀ x a, adm a → K x → K (f x a))

theorem never_leaves_iff_certificate_wen_witness : never_leaves_iff_certificate_wen_stmt.{u, v} :=
  DaoliKernelExport.never_leaves_iff_certificate.{u, v}

theorem never_leaves_iff_certificate_becoming_witness : never_leaves_iff_certificate_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _ _ _} h0 => Becoming.Viability.never_leaves_iff_certificate h0

theorem never_leaves_iff_certificate_equiv :
    never_leaves_iff_certificate_wen_stmt.{u, v} ↔ never_leaves_iff_certificate_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ f adm guard s a0} h0 =>
    have hK := dand_iff_and.mp (hWen _ _ f adm a0 h0 guard s)
    ⟨fun hNever =>
      match dexists_iff_exists.mp (hK.1 fun d hd k => by
          rw [history_ofKernel]
          exact hNever (fun m => d (dnOfNat m)) (fun m => hd (dnOfNat m)) (natOfDn k)) with
      | ⟨K, hPair⟩ =>
        let p := dand_iff_and.mp hPair
        let hc := dand_iff_and.mp p.1
        ⟨K, p.2, hc.1, fun x a ha hKx =>
          hc.2 x hKx (f x a) (DaoliKernelExport.Exists.mk a (DAnd.conj ha DEq.refl))⟩,
     fun ⟨K, hKs, hW, hC⟩ d hd n => by
      have hCert : DaoliKernelExport.Certificate.{u, v} _ _ (disturbedProcess.{u, v} _ _ f adm) guard K :=
        DAnd.conj hW fun x hKx y ⟨a, hSt⟩ =>
          have hp := dand_iff_and.mp hSt
          (deq_iff_eq.mp hp.2).symm ▸ hC x a hp.1 hKx
      have hD := hK.2 (DaoliKernelExport.Exists.mk K (DAnd.conj hCert hKs))
        (fun k => d (natOfDn k)) (fun k => hd (natOfDn k)) (dnOfNat n)
      rw [history_toKernel] at hD
      exact hD⟩,
   fun hBec _ _ f adm a0 h0 guard s =>
    have hB := hBec (f := f) (adm := adm) (guard := guard) (s := s) h0
    DAnd.conj
      (fun hNever =>
        match hB.mp fun d hd n => by
            have hD := hNever (fun k => d (natOfDn k)) (fun k => hd (natOfDn k)) (dnOfNat n)
            rw [history_toKernel] at hD
            exact hD with
        | ⟨K, hKs, hW, hC⟩ =>
          DaoliKernelExport.Exists.mk K
            (DAnd.conj (DAnd.conj hW fun x hKx y ⟨a, hSt⟩ =>
              have hp := dand_iff_and.mp hSt
              (deq_iff_eq.mp hp.2).symm ▸ hC x a hp.1 hKx) hKs))
      (fun hEx d hd k =>
        match dexists_iff_exists.mp hEx with
        | ⟨K, hPair⟩ =>
          let p := dand_iff_and.mp hPair
          let hc := dand_iff_and.mp p.1
          have hRes := hB.mpr ⟨K, p.2, hc.1, fun x a ha hKx =>
            hc.2 x hKx (f x a) (DaoliKernelExport.Exists.mk a (DAnd.conj ha DEq.refl))⟩
            (fun m => d (dnOfNat m)) (fun m => hd (dnOfNat m)) (natOfDn k)
          by rw [← history_ofKernel] at hRes; exact hRes)⟩

-- (20) certificate_never_leaves
def certificate_never_leaves_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (adm : A → Prop)
    (guard K : S → Prop),
    (∀ x : S, K x → guard x) →
    (∀ x : S, ∀ a : A, K x → adm a → K (f x a)) →
    ∀ s : S, K s → ∀ d : DNat → A, (∀ k : DNat, adm (d k)) →
    ∀ k : DNat, guard (DaoliKernelExport.history.{u, v} S A f s d k)

def certificate_never_leaves_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {f : S → A → S} {adm : A → Prop} {guard K : S → Prop},
    (∀ x, K x → guard x) →
    (∀ x a, adm a → K x → K (f x a)) →
    ∀ {s : S}, K s → ∀ d : Nat → A, (∀ n, adm (d n)) →
    ∀ n, guard (Becoming.Viability.history f s d n)

theorem certificate_never_leaves_wen_witness : certificate_never_leaves_wen_stmt.{u, v} :=
  DaoliKernelExport.certificate_never_leaves.{u, v}

theorem certificate_never_leaves_becoming_witness : certificate_never_leaves_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _ _} hW hC {_} hKs d hAdm n => Becoming.Viability.certificate_never_leaves hW hC hKs d hAdm n

theorem certificate_never_leaves_equiv :
    certificate_never_leaves_wen_stmt.{u, v} ↔ certificate_never_leaves_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ f adm guard K} hW hC {s} hKs d hAdm n => by
    have hK := hWen _ _ f adm guard K hW (fun x a hKx ha => hC x a ha hKx)
      s hKs (fun k => d (natOfDn k)) (fun k => hAdm (natOfDn k)) (dnOfNat n)
    rw [history_toKernel] at hK
    exact hK,
   fun hBec _ _ f adm guard K hW hC s hKs d hAdm k => by
    have hB := hBec (f := f) (adm := adm) hW (fun x a ha hKx => hC x a hKx ha)
      hKs (fun m => d (dnOfNat m)) (fun m => hAdm (dnOfNat m)) (natOfDn k)
    rw [← history_ofKernel] at hB
    exact hB⟩

-- (21) iterMap_succ_apply
def iterMap_succ_apply_wen_stmt : Prop :=
  ∀ (S : Type u) (g : S → S) (n : DNat) (x : S),
    DEq.{u + 1} S (DaoliKernelExport.iterMap.{u} S g (DNat.succ n) x)
      (g (DaoliKernelExport.iterMap.{u} S g n x))

def iterMap_succ_apply_becoming_stmt : Prop :=
  ∀ {S : Type u} (g : S → S) (n : Nat) (x : S),
    Becoming.Viability.iterMap g (n + 1) x = g (Becoming.Viability.iterMap g n x)

theorem iterMap_succ_apply_wen_witness : iterMap_succ_apply_wen_stmt.{u} :=
  DaoliKernelExport.iterMap_succ_apply.{u}

theorem iterMap_succ_apply_becoming_witness : iterMap_succ_apply_becoming_stmt.{u} :=
  fun {_} g n x => Becoming.Viability.iterMap_succ_apply g n x

theorem iterMap_succ_apply_equiv :
    iterMap_succ_apply_wen_stmt.{u} ↔ iterMap_succ_apply_becoming_stmt.{u} :=
  ⟨fun hWen {_} g n x => by
    have hK := deq_iff_eq.mp (hWen _ g (dnOfNat n) x)
    change DaoliKernelExport.iterMap.{u} _ g (dnOfNat (n + 1)) x =
      g (DaoliKernelExport.iterMap.{u} _ g (dnOfNat n) x) at hK
    rw [iterMap_toKernel g (n + 1) x, iterMap_toKernel g n x] at hK
    exact hK,
   fun hBec _ g n x => by
    have hB := hBec g (natOfDn n) x
    change Becoming.Viability.iterMap g (natOfDn (DNat.succ n)) x =
      g (Becoming.Viability.iterMap g (natOfDn n) x) at hB
    rw [← iterMap_ofKernel g (DNat.succ n) x, ← iterMap_ofKernel g n x] at hB
    exact deq_iff_eq.mpr hB⟩

-- (22) trace_detProcess_eq_iterMap
def trace_detProcess_eq_iterMap_wen_stmt : Prop :=
  ∀ (S : Type u) (g : S → S) (x : S) (w : DaoliKernelExport.List.{0} DaoliKernelExport.Unit) (y : S),
    DaoliKernelExport.Trace.{u, 0} S DaoliKernelExport.Unit (DaoliKernelExport.detProcess.{u} S g) x w y →
    DEq.{u + 1} S y (DaoliKernelExport.iterMap.{u} S g (DaoliKernelExport.length.{0} DaoliKernelExport.Unit w) x)

def trace_detProcess_eq_iterMap_becoming_stmt : Prop :=
  ∀ {S : Type u} (g : S → S) {x y : S} {w : _root_.List _root_.Unit},
    Generative.Trace (Becoming.detProcess g) x w y → y = Becoming.Viability.iterMap g w.length x

theorem trace_detProcess_eq_iterMap_wen_witness : trace_detProcess_eq_iterMap_wen_stmt.{u} :=
  DaoliKernelExport.trace_detProcess_eq_iterMap.{u}

theorem trace_detProcess_eq_iterMap_becoming_witness : trace_detProcess_eq_iterMap_becoming_stmt.{u} :=
  fun {_} g {_ _ _} hTr => Becoming.Viability.trace_detProcess_eq_iterMap g hTr

theorem trace_detProcess_eq_iterMap_equiv :
    trace_detProcess_eq_iterMap_wen_stmt.{u} ↔ trace_detProcess_eq_iterMap_becoming_stmt.{u} :=
  ⟨fun hWen {_} g {x y w} hTr => by
    have hK := deq_iff_eq.mp (hWen _ g x (listMapToKernel unitToKernel w) y
      (traceMapToKernel unitToKernel (P := Becoming.detProcess g)
        (PK := DaoliKernelExport.detProcess.{u} _ g)
        (fun _ _ _ hEq => deq_iff_eq.mpr hEq) hTr))
    rw [listMap_length_toKernel, iterMap_toKernel] at hK
    exact hK,
   fun hBec _ g x w y hTr => by
    have hB := hBec g (traceMapOfKernel unitOfKernel (P := Becoming.detProcess g)
      (PK := DaoliKernelExport.detProcess.{u} _ g)
      (fun _ _ _ hEq => deq_iff_eq.mp hEq) hTr)
    rw [← listMap_length_ofKernel unitOfKernel w, ← iterMap_ofKernel] at hB
    exact deq_iff_eq.mpr hB⟩

-- (23) reach_detProcess_iterMap
def reach_detProcess_iterMap_wen_stmt : Prop :=
  ∀ (S : Type u) (g : S → S) (n : DNat) (x : S),
    DaoliKernelExport.Reach.{u, 0} S DaoliKernelExport.Unit (DaoliKernelExport.detProcess.{u} S g)
      x (DaoliKernelExport.iterMap.{u} S g n x)

def reach_detProcess_iterMap_becoming_stmt : Prop :=
  ∀ {S : Type u} (g : S → S) (n : Nat) (x : S),
    Becoming.Reach (Becoming.detProcess g) x (Becoming.Viability.iterMap g n x)

theorem reach_detProcess_iterMap_wen_witness : reach_detProcess_iterMap_wen_stmt.{u} :=
  DaoliKernelExport.reach_detProcess_iterMap.{u}

theorem reach_detProcess_iterMap_becoming_witness : reach_detProcess_iterMap_becoming_stmt.{u} :=
  fun {_} g n x => Becoming.Viability.reach_detProcess_iterMap g n x

theorem reach_detProcess_iterMap_equiv :
    reach_detProcess_iterMap_wen_stmt.{u} ↔ reach_detProcess_iterMap_becoming_stmt.{u} :=
  ⟨fun hWen {_} g n x => by
    have hK := hWen _ g (dnOfNat n) x
    rw [iterMap_toKernel] at hK
    cases hK with
    | mk w hTr =>
      exact ⟨listMapOfKernel unitOfKernel w,
        traceMapOfKernel unitOfKernel (P := Becoming.detProcess g)
          (PK := DaoliKernelExport.detProcess.{u} _ g)
          (fun _ _ _ hEq => deq_iff_eq.mp hEq) hTr⟩,
   fun hBec _ g n x => by
    have hB := hBec g (natOfDn n) x
    rw [← iterMap_ofKernel] at hB
    cases hB with
    | intro w hTr =>
      exact DaoliKernelExport.Exists.mk (listMapToKernel unitToKernel w)
        (traceMapToKernel unitToKernel (P := Becoming.detProcess g)
          (PK := DaoliKernelExport.detProcess.{u} _ g)
          (fun _ _ _ hEq => deq_iff_eq.mpr hEq) hTr)⟩

-- (24) kernel_detProcess_iff_iterMap
def kernel_detProcess_iff_iterMap_wen_stmt : Prop :=
  ∀ (S : Type u) (g : S → S) (G : S → Prop) (x : S),
    DAnd
      (DaoliKernelExport.Kernel.{u, 0} S DaoliKernelExport.Unit (DaoliKernelExport.detProcess.{u} S g) G x →
        ∀ n : DNat, G (DaoliKernelExport.iterMap.{u} S g n x))
      ((∀ n : DNat, G (DaoliKernelExport.iterMap.{u} S g n x)) →
        DaoliKernelExport.Kernel.{u, 0} S DaoliKernelExport.Unit (DaoliKernelExport.detProcess.{u} S g) G x)

def kernel_detProcess_iff_iterMap_becoming_stmt : Prop :=
  ∀ {S : Type u} (g : S → S) (G : S → Prop) (x : S),
    Becoming.Viability.Kernel (Becoming.detProcess g) G x ↔ ∀ n, G (Becoming.Viability.iterMap g n x)

theorem kernel_detProcess_iff_iterMap_wen_witness : kernel_detProcess_iff_iterMap_wen_stmt.{u} :=
  DaoliKernelExport.kernel_detProcess_iff_iterMap.{u}

theorem kernel_detProcess_iff_iterMap_becoming_witness : kernel_detProcess_iff_iterMap_becoming_stmt.{u} :=
  fun {_} g G x => Becoming.Viability.kernel_detProcess_iff_iterMap g G x

theorem kernel_detProcess_iff_iterMap_equiv :
    kernel_detProcess_iff_iterMap_wen_stmt.{u} ↔ kernel_detProcess_iff_iterMap_becoming_stmt.{u} :=
  ⟨fun hWen {_} g G x =>
    have hK := dand_iff_and.mp (hWen _ g G x)
    ⟨fun hKernel n => by
      have hHeld : DaoliKernelExport.Held.{u, 0} _ DaoliKernelExport.Unit
          (DaoliKernelExport.detProcess.{u} _ g) G x := fun t hReach => by
        cases hReach with
        | mk w hTr =>
          exact hKernel t ⟨listMapOfKernel unitOfKernel w,
            traceMapOfKernel unitOfKernel (P := Becoming.detProcess g)
              (PK := DaoliKernelExport.detProcess.{u} _ g)
              (fun _ _ _ hEq => deq_iff_eq.mp hEq) hTr⟩
      have hRes := hK.1 ((gfp_iff_held_struct (DaoliKernelExport.detProcess.{u} _ g) G x).mpr hHeld) (dnOfNat n)
      rw [iterMap_toKernel] at hRes
      exact hRes,
     fun hAll t ⟨w, hTr⟩ =>
      have hKernel := hK.2 fun n => by
        rw [iterMap_ofKernel]
        exact hAll (natOfDn n)
      (gfp_iff_held_struct (DaoliKernelExport.detProcess.{u} _ g) G x).mp hKernel t
        (DaoliKernelExport.Exists.mk (listMapToKernel unitToKernel w)
          (traceMapToKernel unitToKernel (P := Becoming.detProcess g)
            (PK := DaoliKernelExport.detProcess.{u} _ g)
            (fun _ _ _ hEq => deq_iff_eq.mpr hEq) hTr))⟩,
   fun hBec _ g G x =>
    have hB := hBec g G x
    DAnd.conj
      (fun hKernel n => by
        have hHeld := (gfp_iff_held_struct (DaoliKernelExport.detProcess.{u} _ g) G x).mp hKernel
        have hKB : Becoming.Viability.Kernel (Becoming.detProcess g) G x := fun t ⟨w, hTr⟩ =>
          hHeld t (DaoliKernelExport.Exists.mk (listMapToKernel unitToKernel w)
            (traceMapToKernel unitToKernel (P := Becoming.detProcess g)
              (PK := DaoliKernelExport.detProcess.{u} _ g)
              (fun _ _ _ hEq => deq_iff_eq.mpr hEq) hTr))
        have hRes := hB.mp hKB (natOfDn n)
        rw [← iterMap_ofKernel] at hRes
        exact hRes)
      (fun hAll =>
        have hKB := hB.mpr fun n => by
          have hRes := hAll (dnOfNat n)
          rw [iterMap_toKernel] at hRes
          exact hRes
        (gfp_iff_held_struct (DaoliKernelExport.detProcess.{u} _ g) G x).mpr fun t hReach => by
          cases hReach with
          | mk w hTr =>
            exact hKB t ⟨listMapOfKernel unitOfKernel w,
              traceMapOfKernel unitOfKernel (P := Becoming.detProcess g)
                (PK := DaoliKernelExport.detProcess.{u} _ g)
                (fun _ _ _ hEq => deq_iff_eq.mp hEq) hTr⟩)⟩

-- (25) strict_mono_le
def strict_mono_le_wen_stmt : Prop :=
  ∀ (σ : DNat → DNat),
    (∀ k : DNat, DaoliKernelExport.Le (DNat.succ (σ k)) (σ (DNat.succ k))) →
    ∀ i j : DNat, DaoliKernelExport.Le i j → DaoliKernelExport.Le (σ i) (σ j)

def strict_mono_le_becoming_stmt : Prop :=
  ∀ {σ : Nat → Nat},
    (∀ k, σ k < σ (k + 1)) →
    ∀ {i j : Nat}, i ≤ j → σ i ≤ σ j

theorem strict_mono_le_wen_witness : strict_mono_le_wen_stmt :=
  DaoliKernelExport.strict_mono_le

theorem strict_mono_le_becoming_witness : strict_mono_le_becoming_stmt :=
  fun {_} hS {_ _} h => Becoming.Viability.strict_mono_le hS h

theorem strict_mono_le_equiv :
    strict_mono_le_wen_stmt ↔ strict_mono_le_becoming_stmt :=
  ⟨fun hWen {σ} hS {i j} hLe => by
    have hK := natLe_of_dnatLe (hWen (fun k => dnOfNat (σ (natOfDn k)))
      (fun k => by
        change DaoliKernelExport.Le (dnOfNat (σ (natOfDn k) + 1)) (dnOfNat (σ (natOfDn k + 1)))
        exact dnatLe_of_natLe (hS (natOfDn k)))
      (dnOfNat i) (dnOfNat j) (dnatLe_of_natLe hLe))
    change natOfDn (dnOfNat (σ (natOfDn (dnOfNat i)))) ≤ natOfDn (dnOfNat (σ (natOfDn (dnOfNat j)))) at hK
    rw [nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip] at hK
    exact hK,
   fun hBec σ hS i j hLe => by
    have hB := dnatLe_of_natLe (hBec (σ := fun n => natOfDn (σ (dnOfNat n)))
      (fun n => by
        change natOfDn (DNat.succ (σ (dnOfNat n))) ≤ natOfDn (σ (DNat.succ (dnOfNat n)))
        exact natLe_of_dnatLe (hS (dnOfNat n)))
      (natLe_of_dnatLe hLe))
    change DaoliKernelExport.Le (dnOfNat (natOfDn (σ (dnOfNat (natOfDn i)))))
      (dnOfNat (natOfDn (σ (dnOfNat (natOfDn j))))) at hB
    rw [dnat_roundtrip, dnat_roundtrip, dnat_roundtrip, dnat_roundtrip] at hB
    exact hB⟩

-- (26) trace_split
def trace_split_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A)
    (s : S) (w1 w2 : DaoliKernelExport.List.{v} A) (t : S),
    DaoliKernelExport.Trace.{u, v} S A P s (DaoliKernelExport.append.{v} A w1 w2) t →
    DaoliKernelExport.Exists.{u + 1} S (fun u0 =>
      DAnd (DaoliKernelExport.Trace.{u, v} S A P s w1 u0)
        (DaoliKernelExport.Trace.{u, v} S A P u0 w2 t))

def trace_split_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A}
    (m : Nat) {s t : S} {w : _root_.List A},
    m ≤ w.length →
    Generative.Trace P s w t →
    ∃ u w1 w2, w = w1 ++ w2 ∧ w1.length = m ∧
      Generative.Trace P s w1 u ∧ Generative.Trace P u w2 t

theorem trace_split_wen_witness : trace_split_wen_stmt.{u, v} :=
  DaoliKernelExport.trace_split.{u, v}

theorem trace_split_becoming_witness : trace_split_becoming_stmt.{u, v} :=
  fun {_ _ _} m {_ _ _} hle tr => Becoming.Viability.trace_split m hle tr

theorem trace_split_equiv :
    trace_split_wen_stmt.{u, v} ↔ trace_split_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ P} m {s t w} hle hTr => by
    have hEq := (take_append_drop m w).symm
    have hTrSplit : Generative.Trace P s (_root_.List.take m w ++ _root_.List.drop m w) t :=
      hEq ▸ hTr
    have hTrK : DaoliKernelExport.Trace.{u, v} _ _ (procToKernel P) s
        (DaoliKernelExport.append.{v} _ (listToKernel (_root_.List.take m w))
          (listToKernel (_root_.List.drop m w))) t := by
      rw [append_toKernel]
      exact traceToKernel (fun _ _ _ h => h) hTrSplit
    cases hWen _ _ (procToKernel P) s (listToKernel (_root_.List.take m w))
        (listToKernel (_root_.List.drop m w)) t hTrK with
    | mk u0 hPair =>
      cases hPair with
      | conj h1 h2 =>
        have h1' := traceOfKernel (fun _ _ _ h => h) h1
        have h2' := traceOfKernel (fun _ _ _ h => h) h2
        rw [list_ofKernel_toKernel] at h1' h2'
        exact ⟨u0, _root_.List.take m w, _root_.List.drop m w, hEq, length_take_of_le hle, h1', h2'⟩,
   fun hBec _ _ P s w1 w2 t hTr => by
    have hTrB : Generative.Trace (procOfKernel P) s (listOfKernel w1 ++ listOfKernel w2) t := by
      rw [← append_ofKernel]
      exact traceOfKernel (fun _ _ _ h => h) hTr
    have hLenLe : (listOfKernel w1).length ≤ (listOfKernel w1 ++ listOfKernel w2).length := by
      rw [list_length_append]
      exact Nat.le_add_right _ _
    have ⟨u0, u1, u2, heq, hlen, tr1, tr2⟩ :=
      hBec (listOfKernel w1).length hLenLe hTrB
    have ⟨hU1, hU2⟩ := list_append_inj_left heq.symm hlen
    subst hU1; subst hU2
    have h1 := traceToKernel (PK := P) (fun _ _ _ h => h) tr1
    have h2 := traceToKernel (PK := P) (fun _ _ _ h => h) tr2
    rw [list_toKernel_ofKernel] at h1 h2
    exact DaoliKernelExport.Exists.mk u0 (DAnd.conj h1 h2)⟩

-- (27) strict_lt_of_lt
def strict_lt_of_lt_wen_stmt : Prop :=
  ∀ (σ : DNat → DNat),
    (∀ k : DNat, DaoliKernelExport.Le (DNat.succ (σ k)) (σ (DNat.succ k))) →
    ∀ j k : DNat, DaoliKernelExport.Le (DNat.succ j) k →
    DaoliKernelExport.Le (DNat.succ (σ j)) (σ k)

def strict_lt_of_lt_becoming_stmt : Prop :=
  ∀ {σ : Nat → Nat},
    (∀ k, σ k < σ (k + 1)) →
    ∀ {a b : Nat}, σ a < σ b → a < b

theorem strict_lt_of_lt_wen_witness : strict_lt_of_lt_wen_stmt :=
  DaoliKernelExport.strict_lt_of_lt

theorem strict_lt_of_lt_becoming_witness : strict_lt_of_lt_becoming_stmt :=
  fun {_} hS {_ _} h => Becoming.Viability.strict_lt_of_lt hS h

theorem strict_lt_of_lt_equiv :
    strict_lt_of_lt_wen_stmt ↔ strict_lt_of_lt_becoming_stmt :=
  ⟨fun _ {σ} hS {a b} hLt => by
    have hMono : ∀ {i j : Nat}, i ≤ j → σ i ≤ σ j := fun {i j} hLe => by
      induction hLe with
      | refl => exact Nat.le_refl _
      | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (hS _))
    match Nat.lt_or_ge a b with
    | .inl lt => exact lt
    | .inr ge => exact absurd (Nat.lt_of_lt_of_le hLt (hMono ge)) (Nat.lt_irrefl _),
   fun _ σ hS j k hLt => by
    have hMono : ∀ {x y : DNat}, DaoliKernelExport.Le x y →
        DaoliKernelExport.Le (σ x) (σ y) := fun {x y} hLe => by
      induction hLe with
      | refl => exact DaoliKernelExport.Le.refl
      | step m _ ih =>
        have hs : natOfDn (σ m) + 1 ≤ natOfDn (σ (DNat.succ m)) := natLe_of_dnatLe (hS m)
        have hm : natOfDn (σ x) ≤ natOfDn (σ m) := natLe_of_dnatLe ih
        have hres := dnatLe_of_natLe (Nat.le_trans hm (Nat.le_of_lt hs))
        rw [dnat_roundtrip, dnat_roundtrip] at hres
        exact hres
    have hMonoSucc := natLe_of_dnatLe (hMono hLt)
    have hStep := natLe_of_dnatLe (hS j)
    have hComb := dnatLe_of_natLe (Nat.le_trans hStep hMonoSucc)
    rw [dnat_roundtrip, dnat_roundtrip] at hComb
    exact hComb⟩

-- ============================================================================
-- 4. Axiom-Freedom Checks (Strict 0-Axiom Verification for BO10)
-- ============================================================================

#print axioms guardBoxOp_mono_equiv
#print axioms postFixed_guardBoxOp_iff_equiv
#print axioms postFixed_trace_preserved_equiv
#print axioms kernel_iff_held_equiv
#print axioms Certificate_kernel_equiv
#print axioms kernel_certificate_equiv
#print axioms kernel_iff_certificate_equiv
#print axioms kernel_largest_equiv
#print axioms kernel_step_iff_equiv
#print axioms Kernel_mono_equiv
#print axioms within_not_kernel_equiv
#print axioms trace_disturbed_iff_equiv
#print axioms certificate_disturbed_iff_equiv
#print axioms history_reach_equiv
#print axioms extend_admissible_equiv
#print axioms history_shift_equiv
#print axioms history_extend_equiv
#print axioms never_leaves_iff_kernel_equiv
#print axioms never_leaves_iff_certificate_equiv
#print axioms certificate_never_leaves_equiv
#print axioms iterMap_succ_apply_equiv
#print axioms trace_detProcess_eq_iterMap_equiv
#print axioms reach_detProcess_iterMap_equiv
#print axioms kernel_detProcess_iff_iterMap_equiv
#print axioms strict_mono_le_equiv
#print axioms trace_split_equiv
#print axioms strict_lt_of_lt_equiv

end WenEquivalence.Viability

