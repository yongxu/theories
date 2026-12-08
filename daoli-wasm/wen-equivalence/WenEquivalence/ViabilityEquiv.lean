/-
  ViabilityEquiv.lean — Structural equivalence proof between
  `DaoliKernelExport` / `Part2.DaoliKernelExport` (compiled from
  `daoli-wasm/wen-becoming/存核.wen` + `存核下.wen` via `daoli-elab` + `daoli-goal`
  and verified on both frozen `daoli_kernel_wasm.wasm` and `wen-kernel.wasm`)
  and `Becoming.Viability` (all 49 exported Viability theorems across `Kernel`,
  `Certificate`, `Leaves.within_not_kernel`, `disturbed`/`history`/`extend`,
  `below_closed`/`kept_below_iff`/`needs_admissible`, `guardedStep`/`guardedHistory`,
  `OrderedScale`/`QuasiDist`/`IsScaleDPI`/`ScaleTube`, `detProcess`/`iterMap`,
  `strict_mono_le`/`strict_lt_of_lt`/`block_of_strict`, and `trace_split`/
  `epochTrace`/`blockAdvance`/`blockTraceBound`).

  Pure `Init`-only (zero-axiom, hole-free, zero extensionality)
  structural `↔` bridges: zero theorem cross-citations in `_equiv` proofs (`bad_refs = 0`).
-/
import Becoming.Viability
import WenExport.ViabilityExport

set_option autoImplicit false

namespace WenEquivalence.Viability

open DaoliKernelExport

universe u v w z q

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

def decOfDecidable {P : Prop} : Decidable P → DaoliKernelExport.Dec P
  | isFalse h => DaoliKernelExport.Dec.isFalse h
  | isTrue h => DaoliKernelExport.Dec.isTrue h

def decidableOfDec {P : Prop} : DaoliKernelExport.Dec P → Decidable P
  | DaoliKernelExport.Dec.isFalse h => isFalse (fun hp => False.elim (h hp))
  | DaoliKernelExport.Dec.isTrue h => isTrue h

def optionToKernel {α : Type u} : _root_.Option α → DaoliKernelExport.Option.{u} α
  | none => DaoliKernelExport.Option.none
  | some a => DaoliKernelExport.Option.some a

def optionOfKernel {α : Type u} : DaoliKernelExport.Option.{u} α → _root_.Option α
  | DaoliKernelExport.Option.none => none
  | DaoliKernelExport.Option.some a => some a

theorem option_toKernel_ofKernel {α : Type u} :
    ∀ (o : DaoliKernelExport.Option.{u} α), optionToKernel (optionOfKernel o) = o
  | DaoliKernelExport.Option.none => rfl
  | DaoliKernelExport.Option.some _ => rfl

theorem option_ofKernel_toKernel {α : Type u} :
    ∀ (o : _root_.Option α), optionOfKernel (optionToKernel o) = o
  | none => rfl
  | some _ => rfl

theorem guardedStep_toKernel_eq {S : Type u} {A : Type v}
    (f : S → A → S) (guard : S → Prop) (dec : ∀ s, Decidable (guard s))
    (a : A) : ∀ (o : _root_.Option S),
    optionToKernel (@Becoming.Viability.guardedStep S A f guard dec a o) =
      DaoliKernelExport.guardedStep.{u, v} S A f guard (fun s => decOfDecidable (dec s)) a
        (optionToKernel o)
  | none => rfl
  | some s => by
    change optionToKernel (if guard s ∧ guard (f s a) then some (f s a) else none) = _
    cases h1 : dec s with
    | isFalse hn1 =>
      have hNeg : ¬ (guard s ∧ guard (f s a)) := fun ⟨hs, _⟩ => hn1 hs
      rw [if_neg hNeg]
      change DaoliKernelExport.Option.none =
        DaoliKernelExport.Dec.rec (fun _ => DaoliKernelExport.Option.none) _ (DaoliKernelExport.Dec.isFalse hn1)
      rfl
    | isTrue hp1 =>
      cases h2 : dec (f s a) with
      | isFalse hn2 =>
        have hNeg : ¬ (guard s ∧ guard (f s a)) := fun ⟨_, hs2⟩ => hn2 hs2
        rw [if_neg hNeg]
        change DaoliKernelExport.Option.none =
          DaoliKernelExport.Dec.rec _ (fun _ =>
            DaoliKernelExport.Dec.rec (fun _ => DaoliKernelExport.Option.none) _ (DaoliKernelExport.Dec.isFalse hn2))
            (DaoliKernelExport.Dec.isTrue hp1)
        rfl
      | isTrue hp2 =>
        have hPos : guard s ∧ guard (f s a) := ⟨hp1, hp2⟩
        rw [if_pos hPos]
        change DaoliKernelExport.Option.some (f s a) =
          DaoliKernelExport.Dec.rec _ (fun _ =>
            DaoliKernelExport.Dec.rec _ (fun _ => DaoliKernelExport.Option.some (f s a))
              (DaoliKernelExport.Dec.isTrue hp2))
            (DaoliKernelExport.Dec.isTrue hp1)
        rfl

theorem guardedStep_toKernel_eq {S : Type u} {A : Type v}
    (f : S → A → S) (guard : S → Prop) (dec : ∀ s, Decidable (guard s))
    (a : A) : ∀ (o : _root_.Option S),
    optionToKernel (@Becoming.Viability.guardedStep S A f guard dec a o) =
      DaoliKernelExport.guardedStep.{u, v} S A f guard (fun s => decOfDecidable (dec s)) a
        (optionToKernel o)
  | none => rfl
  | some s => by
    letI : DecidablePred guard := dec
    change optionToKernel (if guard s ∧ guard (f s a) then some (f s a) else none) =
      DaoliKernelExport.Dec.rec
        (fun _ => DaoliKernelExport.Option.none)
        (fun _ => DaoliKernelExport.Dec.rec
          (fun _ => DaoliKernelExport.Option.none)
          (fun _ => DaoliKernelExport.Option.some (f s a))
          (decOfDecidable (dec (f s a))))
        (decOfDecidable (dec s))
    cases h1 : dec s with
    | isFalse hn1 =>
      rw [if_neg (fun h => hn1 h.1)]
      change DaoliKernelExport.Option.none =
        DaoliKernelExport.Dec.rec (fun _ => DaoliKernelExport.Option.none) _ (decOfDecidable (dec s))
      rw [h1]; rfl
    | isTrue hp1 =>
      cases h2 : dec (f s a) with
      | isFalse hn2 =>
        rw [if_neg (fun h => hn2 h.2)]
        change DaoliKernelExport.Option.none =
          DaoliKernelExport.Dec.rec (fun _ => DaoliKernelExport.Option.none)
            (fun _ => DaoliKernelExport.Dec.rec (fun _ => DaoliKernelExport.Option.none) _
              (decOfDecidable (dec (f s a))))
            (decOfDecidable (dec s))
        rw [h1, h2]; rfl
      | isTrue hp2 =>
        rw [if_pos ⟨hp1, hp2⟩]
        change DaoliKernelExport.Option.some (f s a) =
          DaoliKernelExport.Dec.rec (fun _ => DaoliKernelExport.Option.none)
            (fun _ => DaoliKernelExport.Dec.rec (fun _ => DaoliKernelExport.Option.none)
              (fun _ => DaoliKernelExport.Option.some (f s a))
              (decOfDecidable (dec (f s a))))
            (decOfDecidable (dec s))
        rw [h1, h2]; rfl

theorem guardedStep_ofKernel_eq {S : Type u} {A : Type v}
    (f : S → A → S) (guard : S → Prop) (dec : ∀ s, DaoliKernelExport.Dec (guard s))
    (a : A) : ∀ (o : DaoliKernelExport.Option.{u} S),
    optionOfKernel (DaoliKernelExport.guardedStep.{u, v} S A f guard dec a o) =
      @Becoming.Viability.guardedStep S A f guard (fun s => decidableOfDec (dec s)) a
        (optionOfKernel o)
  | DaoliKernelExport.Option.none => rfl
  | DaoliKernelExport.Option.some s => by
    letI : DecidablePred guard := fun s => decidableOfDec (dec s)
    change optionOfKernel
      (DaoliKernelExport.Dec.rec
        (fun _ => DaoliKernelExport.Option.none)
        (fun _ => DaoliKernelExport.Dec.rec
          (fun _ => DaoliKernelExport.Option.none)
          (fun _ => DaoliKernelExport.Option.some (f s a))
          (dec (f s a)))
        (dec s)) =
      if guard s ∧ guard (f s a) then some (f s a) else none
    cases h1 : dec s with
    | isFalse hn1 =>
      have hn1' : ¬ guard s := fun hp => False.elim (hn1 hp)
      rw [if_neg (fun h => hn1' h.1)]
      change optionOfKernel (DaoliKernelExport.Dec.rec (fun _ => DaoliKernelExport.Option.none) _ (dec s)) = none
      rw [h1]; rfl
    | isTrue hp1 =>
      cases h2 : dec (f s a) with
      | isFalse hn2 =>
        have hn2' : ¬ guard (f s a) := fun hp => False.elim (hn2 hp)
        rw [if_neg (fun h => hn2' h.2)]
        change optionOfKernel (DaoliKernelExport.Dec.rec (fun _ => DaoliKernelExport.Option.none)
          (fun _ => DaoliKernelExport.Dec.rec (fun _ => DaoliKernelExport.Option.none) _ (dec (f s a)))
          (dec s)) = none
        rw [h1, h2]; rfl
      | isTrue hp2 =>
        rw [if_pos ⟨hp1, hp2⟩]
        change optionOfKernel (DaoliKernelExport.Dec.rec (fun _ => DaoliKernelExport.Option.none)
          (fun _ => DaoliKernelExport.Dec.rec (fun _ => DaoliKernelExport.Option.none)
            (fun _ => DaoliKernelExport.Option.some (f s a)) (dec (f s a)))
          (dec s)) = some (f s a)
        rw [h1, h2]; rfl

theorem guardedHistory_toKernel {S : Type u} {A : Type v}
    (f : S → A → S) (guard : S → Prop) (dec : ∀ s, Decidable (guard s))
    (s : S) (d : Nat → A) : ∀ n : Nat,
    optionToKernel (@Becoming.Viability.guardedHistory S A f guard dec s d n) =
      DaoliKernelExport.guardedHistory.{u, v} S A f guard (fun x => decOfDecidable (dec x)) s
        (fun k => d (natOfDn k)) (dnOfNat n)
  | 0 => rfl
  | n + 1 => by
    have ih := guardedHistory_toKernel f guard dec s d n
    change optionToKernel (@Becoming.Viability.guardedStep S A f guard dec (d n)
      (@Becoming.Viability.guardedHistory S A f guard dec s d n)) =
      DaoliKernelExport.guardedStep.{u, v} S A f guard (fun x => decOfDecidable (dec x))
        (d (natOfDn (dnOfNat n)))
        (DaoliKernelExport.guardedHistory.{u, v} S A f guard (fun x => decOfDecidable (dec x)) s
          (fun k => d (natOfDn k)) (dnOfNat n))
    rw [guardedStep_toKernel_eq, ih, nat_roundtrip]

theorem guardedHistory_ofKernel {S : Type u} {A : Type v}
    (f : S → A → S) (guard : S → Prop) (dec : ∀ s, DaoliKernelExport.Dec (guard s))
    (s : S) (d : DNat → A) : ∀ n : DNat,
    optionOfKernel (DaoliKernelExport.guardedHistory.{u, v} S A f guard dec s d n) =
      @Becoming.Viability.guardedHistory S A f guard (fun x => decidableOfDec (dec x)) s
        (fun k => d (dnOfNat k)) (natOfDn n)
  | DNat.zero => rfl
  | DNat.succ n => by
    have ih := guardedHistory_ofKernel f guard dec s d n
    change optionOfKernel (DaoliKernelExport.guardedStep.{u, v} S A f guard dec (d n)
      (DaoliKernelExport.guardedHistory.{u, v} S A f guard dec s d n)) =
      @Becoming.Viability.guardedStep S A f guard (fun x => decidableOfDec (dec x))
        (d (dnOfNat (natOfDn n)))
        (@Becoming.Viability.guardedHistory S A f guard (fun x => decidableOfDec (dec x)) s
          (fun k => d (dnOfNat k)) (natOfDn n))
    rw [guardedStep_ofKernel_eq, ih, dnat_roundtrip]

theorem regionStep_iff_guardBoxOp_to {S : Type u} {A : Type v}
    (P : Generative.Process S A) (guard : S → Prop) (X Y : S → Prop)
    (hXY : ∀ s, X s ↔ Y s) (s : S) :
    Becoming.Iteration.regionStep (Generative.Steps P) guard X s ↔
      DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A (procToKernel P))
        guard Y s := by
  constructor
  · intro ⟨hg, hNext⟩
    exact DAnd.conj hg (fun t ⟨a, hSt⟩ => (hXY t).mp (hNext t ⟨a, hSt⟩))
  · intro h
    have hP := dand_iff_and.mp h
    exact ⟨hP.1, fun t ⟨a, hSt⟩ => (hXY t).mpr (hP.2 t (DaoliKernelExport.Exists.mk a hSt))⟩

theorem regionStep_iff_guardBoxOp_from {S : Type u} {A : Type v}
    (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop) (X Y : S → Prop)
    (hXY : ∀ s, X s ↔ Y s) (s : S) :
    DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) guard X s ↔
      Becoming.Iteration.regionStep (Generative.Steps (procOfKernel P)) guard Y s := by
  constructor
  · intro h
    have hP := dand_iff_and.mp h
    exact ⟨hP.1, fun t ⟨a, hSt⟩ => (hXY t).mp (hP.2 t (DaoliKernelExport.Exists.mk a hSt))⟩
  · intro ⟨hg, hNext⟩
    exact DAnd.conj hg (fun t ⟨a, hSt⟩ => (hXY t).mpr (hNext t ⟨a, hSt⟩))

theorem iter_iff_iter_to {S : Type u} {A : Type v}
    (P : Generative.Process S A) (guard : S → Prop) : ∀ (n : Nat) (s : S),
    Becoming.Iteration.iter (Becoming.Iteration.regionStep (Generative.Steps P) guard) guard n s ↔
      DaoliKernelExport.iter.{u} S
        (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A (procToKernel P)) guard)
        guard (dnOfNat n) s
  | 0, s => Iff.rfl
  | n + 1, s =>
    regionStep_iff_guardBoxOp_to P guard _ _ (fun t => iter_iff_iter_to P guard n t) s

theorem iter_iff_iter_from {S : Type u} {A : Type v}
    (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop) : ∀ (n : DNat) (s : S),
    DaoliKernelExport.iter.{u} S
        (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) guard)
        guard n s ↔
      Becoming.Iteration.iter (Becoming.Iteration.regionStep (Generative.Steps (procOfKernel P)) guard)
        guard (natOfDn n) s
  | DNat.zero, s => Iff.rfl
  | DNat.succ n, s =>
    regionStep_iff_guardBoxOp_from P guard _ _ (fun t => iter_iff_iter_from P guard n t) s

noncomputable def runToKernel {S : Type u} {A : Type v} {P : Generative.Process S A}
    (r : Generative.Run P) : DaoliKernelExport.Run.{u, v} S A (procToKernel P) :=
  DaoliKernelExport.Run.mk (fun n => r.state (natOfDn n)) (fun n => r.act (natOfDn n))
    (fun n => r.step (natOfDn n))

noncomputable def runOfKernel {S : Type u} {A : Type v} {P : DaoliKernelExport.Process.{u, v} S A}
    (r : DaoliKernelExport.Run.{u, v} S A P) : Generative.Run (procOfKernel P) :=
  match r with
  | DaoliKernelExport.Run.mk st act step =>
    ⟨fun n => st (dnOfNat n), fun n => act (dnOfNat n), fun n => step (dnOfNat n)⟩

noncomputable def scaleToLean {V : Type u} (M : DaoliKernelExport.OrderedScale.{u} V) :
    Becoming.Viability.OrderedScale V where
  zero := OS_zero V M
  add := OS_add V M
  le := OS_le V M
  le_refl := fun a => OS_le_refl V M a
  le_trans := fun {a b c} h1 h2 => OS_le_trans V M a b c h1 h2
  zero_add := fun a => by cases M with | mk _ _ _ _ _ hz _ _ => exact deq_iff_eq.mp (hz a)
  add_zero := fun a => by cases M with | mk _ _ _ _ _ _ ha _ => exact deq_iff_eq.mp (ha a)
  add_le_add := fun {a b c d} h1 h2 => by
    cases M with | mk _ _ _ _ _ _ _ hadd => exact hadd a b c d h1 h2

def scaleToWen {V : Type u} (M : Becoming.Viability.OrderedScale V) :
    DaoliKernelExport.OrderedScale.{u} V :=
  DaoliKernelExport.OrderedScale.mk M.zero M.add M.le M.le_refl
    (fun _ _ _ h1 h2 => M.le_trans h1 h2)
    (fun a => deq_iff_eq.mpr (M.zero_add a))
    (fun a => deq_iff_eq.mpr (M.add_zero a))
    (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)

noncomputable def qdToLean {V : Type u} {S : Type v} {M : DaoliKernelExport.OrderedScale.{u} V}
    (Q : DaoliKernelExport.QuasiDist.{u, v} V M S) :
    Becoming.Viability.QuasiDist (scaleToLean M) S where
  d := QD_d V M S Q
  refl := fun x => by cases Q with | mk _ hr _ => exact deq_iff_eq.mp (hr x)
  tri := fun x y z => by cases Q with | mk _ _ ht => exact ht x y z

def qdToWen {V : Type u} {S : Type v} {M : Becoming.Viability.OrderedScale V}
    (Q : Becoming.Viability.QuasiDist M S) :
    DaoliKernelExport.QuasiDist.{u, v} V (scaleToWen M) S :=
  DaoliKernelExport.QuasiDist.mk Q.d (fun x => deq_iff_eq.mpr (Q.refl x)) Q.tri

def amToLean {S : Type u} {T : Type v} (f : DaoliKernelExport.AdmissibleMap.{u, v} S T) :
    Becoming.Generative.AdmissibleMap S T :=
  ⟨DaoliKernelExport.AM_apply.{u, v} S T f⟩

def amToWen {S : Type u} {T : Type v} (f : Becoming.Generative.AdmissibleMap S T) :
    DaoliKernelExport.AdmissibleMap.{u, v} S T :=
  DaoliKernelExport.AdmissibleMap.mk f.apply

def p2DnOfNat : Nat → Part2.DaoliKernelExport.DNat
  | 0 => Part2.DaoliKernelExport.DNat.zero
  | n + 1 => Part2.DaoliKernelExport.DNat.succ (p2DnOfNat n)

def p2NatOfDn : Part2.DaoliKernelExport.DNat → Nat
  | Part2.DaoliKernelExport.DNat.zero => 0
  | Part2.DaoliKernelExport.DNat.succ n => p2NatOfDn n + 1

theorem p2Nat_roundtrip (n : Nat) : p2NatOfDn (p2DnOfNat n) = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem p2Dnat_roundtrip (n : Part2.DaoliKernelExport.DNat) : p2DnOfNat (p2NatOfDn n) = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Part2.DaoliKernelExport.DNat.succ ih

theorem p2NatLe_of_dnatLe {a b : Part2.DaoliKernelExport.DNat}
    (h : Part2.DaoliKernelExport.Le a b) : p2NatOfDn a ≤ p2NatOfDn b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_step ih

theorem p2DnatLe_of_natLe {a b : Nat} (h : a ≤ b) :
    Part2.DaoliKernelExport.Le (p2DnOfNat a) (p2DnOfNat b) := by
  induction h with
  | refl => exact Part2.DaoliKernelExport.Le.refl
  | step _ ih => exact Part2.DaoliKernelExport.Le.step _ ih

theorem p2NatOfDn_dadd (a b : Part2.DaoliKernelExport.DNat) :
    p2NatOfDn (Part2.DaoliKernelExport.dadd a b) = p2NatOfDn a + p2NatOfDn b := by
  induction a with
  | zero => exact (Nat.zero_add (p2NatOfDn b)).symm
  | succ k ih =>
    change p2NatOfDn (Part2.DaoliKernelExport.dadd k b) + 1 = (p2NatOfDn k + 1) + p2NatOfDn b
    rw [ih, Nat.succ_add]

theorem p2NatOfDn_pred (a : Part2.DaoliKernelExport.DNat) :
    p2NatOfDn (Part2.DaoliKernelExport.pred a) = Nat.pred (p2NatOfDn a) := by
  cases a with
  | zero => rfl
  | succ k => rfl

theorem p2NatOfDn_sub (a b : Part2.DaoliKernelExport.DNat) :
    p2NatOfDn (Part2.DaoliKernelExport.sub a b) = p2NatOfDn a - p2NatOfDn b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change p2NatOfDn (Part2.DaoliKernelExport.pred (Part2.DaoliKernelExport.sub a k)) =
      p2NatOfDn a - (p2NatOfDn k + 1)
    rw [p2NatOfDn_pred, ih, Nat.sub_succ]

theorem p2Deq_iff_eq {α : Sort _} {a b : α} :
    Part2.DaoliKernelExport.DEq α a b ↔ a = b :=
  ⟨fun h => match h with | Part2.DaoliKernelExport.DEq.refl => rfl,
   fun h => h ▸ Part2.DaoliKernelExport.DEq.refl⟩

theorem p2Dand_iff_and {P Q : Prop} :
    Part2.DaoliKernelExport.DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => match h with | Part2.DaoliKernelExport.DAnd.conj hp hq => ⟨hp, hq⟩,
   fun ⟨hp, hq⟩ => Part2.DaoliKernelExport.DAnd.conj hp hq⟩

theorem p2Dexists_iff_exists {α : Sort _} {P : α → Prop} :
    Part2.DaoliKernelExport.Exists α P ↔ ∃ x, P x :=
  ⟨fun h => match h with | Part2.DaoliKernelExport.Exists.mk x hx => ⟨x, hx⟩,
   fun ⟨x, hx⟩ => Part2.DaoliKernelExport.Exists.mk x hx⟩

def p2UnitToKernel : _root_.Unit → Part2.DaoliKernelExport.Unit
  | () => Part2.DaoliKernelExport.Unit.star

def p2UnitOfKernel : Part2.DaoliKernelExport.Unit → _root_.Unit
  | Part2.DaoliKernelExport.Unit.star => ()

def p2ListToKernel {α : Type v} : _root_.List α → Part2.DaoliKernelExport.List.{v} α
  | [] => Part2.DaoliKernelExport.List.nil
  | a :: rest => Part2.DaoliKernelExport.List.cons a (p2ListToKernel rest)

def p2ListOfKernel {α : Type v} : Part2.DaoliKernelExport.List.{v} α → _root_.List α
  | Part2.DaoliKernelExport.List.nil => []
  | Part2.DaoliKernelExport.List.cons a rest => a :: p2ListOfKernel rest

theorem p2List_toKernel_ofKernel {α : Type v} (xs : Part2.DaoliKernelExport.List.{v} α) :
    p2ListToKernel (p2ListOfKernel xs) = xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg (Part2.DaoliKernelExport.List.cons _) ih

theorem p2List_ofKernel_toKernel {α : Type v} (xs : _root_.List α) :
    p2ListOfKernel (p2ListToKernel xs) = xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

theorem p2Length_toKernel {α : Type v} (xs : _root_.List α) :
    Part2.DaoliKernelExport.length.{v} α (p2ListToKernel xs) = p2DnOfNat xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Part2.DaoliKernelExport.DNat.succ ih

theorem p2Length_ofKernel {α : Type v} (xs : Part2.DaoliKernelExport.List.{v} α) :
    (p2ListOfKernel xs).length = p2NatOfDn (Part2.DaoliKernelExport.length.{v} α xs) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem p2Append_toKernel {α : Type v} (w1 w2 : _root_.List α) :
    Part2.DaoliKernelExport.append.{v} α (p2ListToKernel w1) (p2ListToKernel w2) =
      p2ListToKernel (w1 ++ w2) := by
  induction w1 with
  | nil => rfl
  | cons _ _ ih => exact congrArg (Part2.DaoliKernelExport.List.cons _) ih

theorem p2Append_ofKernel {α : Type v} (w1 w2 : Part2.DaoliKernelExport.List.{v} α) :
    p2ListOfKernel w1 ++ p2ListOfKernel w2 =
      p2ListOfKernel (Part2.DaoliKernelExport.append.{v} α w1 w2) := by
  induction w1 with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

theorem p2IterMap_toKernel {S : Type q} (g : S → S) :
    ∀ (n : Nat) (x : S),
      Part2.DaoliKernelExport.iterMap.{q} S g (p2DnOfNat n) x = Becoming.Viability.iterMap g n x
  | 0, _ => rfl
  | n + 1, x => p2IterMap_toKernel g n (g x)

theorem p2IterMap_ofKernel {S : Type q} (g : S → S) :
    ∀ (n : Part2.DaoliKernelExport.DNat) (x : S),
      Part2.DaoliKernelExport.iterMap.{q} S g n x = Becoming.Viability.iterMap g (p2NatOfDn n) x
  | Part2.DaoliKernelExport.DNat.zero, _ => rfl
  | Part2.DaoliKernelExport.DNat.succ n, x => p2IterMap_ofKernel g n (g x)

noncomputable def p2ProcToKernel {S : Type u} {A : Type v} (P : Generative.Process S A) :
    Part2.DaoliKernelExport.Process.{u, v} S A :=
  Part2.DaoliKernelExport.Process.mk P.step

noncomputable def p2ProcOfKernel {S : Type u} {A : Type v} (P : Part2.DaoliKernelExport.Process.{u, v} S A) :
    Generative.Process S A :=
  ⟨fun s a t => Part2.DaoliKernelExport.Process.step.{u, v} S A P s a t⟩

theorem p2TraceToKernel {S : Type u} {A : Type v}
    {P : Generative.Process S A} {PK : Part2.DaoliKernelExport.Process.{u, v} S A}
    (hStep : ∀ s a t, P.step s a t → Part2.DaoliKernelExport.Process.step.{u, v} S A PK s a t) :
    ∀ {s t : S} {as : _root_.List A},
      Generative.Trace P s as t → Part2.DaoliKernelExport.Trace.{u, v} S A PK s (p2ListToKernel as) t
  | _, _, _, .nil s0 => Part2.DaoliKernelExport.Trace.nil s0
  | _, _, _, .cons hSt hRest =>
    Part2.DaoliKernelExport.Trace.cons _ _ _ _ _ (hStep _ _ _ hSt) (p2TraceToKernel hStep hRest)

theorem p2TraceOfKernel {S : Type u} {A : Type v}
    {PK : Part2.DaoliKernelExport.Process.{u, v} S A} {P : Generative.Process S A}
    (hStep : ∀ s a t, Part2.DaoliKernelExport.Process.step.{u, v} S A PK s a t → P.step s a t) :
    ∀ {s t : S} {as : Part2.DaoliKernelExport.List.{v} A},
      Part2.DaoliKernelExport.Trace.{u, v} S A PK s as t → Generative.Trace P s (p2ListOfKernel as) t
  | _, _, _, Part2.DaoliKernelExport.Trace.nil s0 => .nil s0
  | _, _, _, Part2.DaoliKernelExport.Trace.cons _ _ _ _ _ hSt hRest =>
    .cons (hStep _ _ _ hSt) (p2TraceOfKernel hStep hRest)

theorem p2Gfp_iff_held {S : Type v}
    (PK : Part2.DaoliKernelExport.Process.{v, 0} S Part2.DaoliKernelExport.Unit)
    (P : Generative.Process S _root_.Unit)
    (hRel : ∀ s t, (∃ a, Part2.DaoliKernelExport.Process.step.{v, 0} S Part2.DaoliKernelExport.Unit PK s a t) ↔
      (∃ a, P.step s a t))
    (guard : S → Prop) (s : S) :
    Part2.DaoliKernelExport.Gfp.{v} S
      (Part2.DaoliKernelExport.guardBoxOp.{v} S
        (Part2.DaoliKernelExport.procStepRel.{v, 0} S Part2.DaoliKernelExport.Unit PK) guard) s ↔
      Becoming.Viability.Kernel P guard s := by
  constructor
  · intro ⟨K, hPF, hKs⟩ t ⟨w, tr⟩
    have hKinv : ∀ x y, K x → Generative.Trace P x y t → K t := fun x y hKx hTr => by
      clear hKs s
      induction hTr with
      | nil _ => exact hKx
      | @cons x0 m0 t0 a0 ws hSt _ ih =>
        have hPfX := p2Dand_iff_and.mp (hPF x0 hKx)
        obtain ⟨aK, hStK⟩ := (hRel x0 m0).mpr ⟨a0, hSt⟩
        exact ih (hPfX.2 m0 (Part2.DaoliKernelExport.Exists.mk aK hStK))
    have hKt := hKinv s w hKs tr
    exact (p2Dand_iff_and.mp (hPF t hKt)).1
  · intro hKern
    refine ⟨Becoming.Viability.Kernel P guard, ?_, hKern⟩
    intro x hKx
    refine Part2.DaoliKernelExport.DAnd.conj (hKx x ⟨[], .nil x⟩) (fun y ⟨aK, hStK⟩ z ⟨ws, hTr⟩ => ?_)
    obtain ⟨a, hSt⟩ := (hRel x y).mp ⟨aK, hStK⟩
    exact hKx z ⟨a :: ws, .cons hSt hTr⟩

noncomputable def p2ScaleToLean {V : Type u} (M : Part2.DaoliKernelExport.OrderedScale.{u} V) :
    Becoming.Viability.OrderedScale V where
  zero := Part2.DaoliKernelExport.OS_zero V M
  add := Part2.DaoliKernelExport.OS_add V M
  le := Part2.DaoliKernelExport.OS_le V M
  le_refl := fun a => Part2.DaoliKernelExport.OS_le_refl V M a
  le_trans := fun {a b c} h1 h2 => Part2.DaoliKernelExport.OS_le_trans V M a b c h1 h2
  zero_add := fun a => by cases M with | mk _ _ _ _ _ hz _ _ => exact p2Deq_iff_eq.mp (hz a)
  add_zero := fun a => by cases M with | mk _ _ _ _ _ _ ha _ => exact p2Deq_iff_eq.mp (ha a)
  add_le_add := fun {a b c d} h1 h2 => by
    cases M with | mk _ _ _ _ _ _ _ hadd => exact hadd a b c d h1 h2

def p2ScaleToWen {V : Type u} (M : Becoming.Viability.OrderedScale V) :
    Part2.DaoliKernelExport.OrderedScale.{u} V :=
  Part2.DaoliKernelExport.OrderedScale.mk M.zero M.add M.le M.le_refl
    (fun _ _ _ h1 h2 => M.le_trans h1 h2)
    (fun a => p2Deq_iff_eq.mpr (M.zero_add a))
    (fun a => p2Deq_iff_eq.mpr (M.add_zero a))
    (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)

noncomputable def p2StToLean {V : Type u} {M : Part2.DaoliKernelExport.OrderedScale.{u} V}
    {S : Type v} (T : Part2.DaoliKernelExport.ScaleTube.{u, v} V M S) :
    Becoming.Viability.ScaleTube (p2ScaleToLean M) S :=
  match T with
  | Part2.DaoliKernelExport.ScaleTube.mk d qr qt st rf vb gn ep rd gm rc sc ts =>
    { metric := ⟨d, fun x => p2Deq_iff_eq.mp (qr x), qt⟩
      step := st
      ref := rf
      viable := vb
      gain := gn
      ε := ep
      radius := rd
      gain_mono := fun {r1 r2} h => gm r1 r2 h
      radius_closed := rc
      step_contract := sc
      tube_sound := ts }

def p2StToWen {V : Type u} {M : Becoming.Viability.OrderedScale V}
    {S : Type v} (T : Becoming.Viability.ScaleTube M S) :
    Part2.DaoliKernelExport.ScaleTube.{u, v} V (p2ScaleToWen M) S :=
  Part2.DaoliKernelExport.ScaleTube.mk
    T.metric.d (fun x => p2Deq_iff_eq.mpr (T.metric.refl x)) T.metric.tri
    T.step T.ref T.viable T.gain T.ε T.radius
    (fun _ _ h => T.gain_mono h) T.radius_closed T.step_contract T.tube_sound

theorem p2St_tubeSet_iff {V : Type u} {M : Part2.DaoliKernelExport.OrderedScale.{u} V}
    {S : Type v} (T : Part2.DaoliKernelExport.ScaleTube.{u, v} V M S) (s : S) :
    Part2.DaoliKernelExport.ScaleTube.tubeSet.{u, v} V M S T s ↔ (p2StToLean T).tubeSet s := by
  cases T; exact Iff.rfl

theorem p2St_viable_iff {V : Type u} {M : Part2.DaoliKernelExport.OrderedScale.{u} V}
    {S : Type v} (T : Part2.DaoliKernelExport.ScaleTube.{u, v} V M S) (s : S) :
    Part2.DaoliKernelExport.ST_viable.{u, v} V M S T s ↔ (p2StToLean T).viable s := by
  cases T; exact Iff.rfl

theorem p2St_step_eq {V : Type u} {M : Part2.DaoliKernelExport.OrderedScale.{u} V}
    {S : Type v} (T : Part2.DaoliKernelExport.ScaleTube.{u, v} V M S) (s : S) :
    Part2.DaoliKernelExport.ST_step.{u, v} V M S T s = (p2StToLean T).step s := by
  cases T; rfl

theorem p2BlockStep_toKernel {S : Type u} {A : Type v} {Q : Type w} {B : Type z} {V : Type q}
    {P : Generative.Process S A} {R : Generative.Process Q B}
    {σ : Nat → Nat} {E : Nat → S → Prop} {F : Nat → Q → Prop}
    {near : S → Q → V → Prop} {gain : V → V}
    (hBlock : Becoming.Viability.BlockStep P R σ E F near gain) :
    Part2.DaoliKernelExport.BlockStep.{u, v, w, z, q} S A Q B V
      (p2ProcToKernel P) (p2ProcToKernel R) (fun k => p2DnOfNat (σ (p2NatOfDn k)))
      (fun k s => E (p2NatOfDn k) s) (fun k q => F (p2NatOfDn k) q) near gain := by
  intro k s q r w u hE hF hNear hLen hTr
  have hLen' : (p2ListOfKernel w).length = σ (p2NatOfDn k + 1) - σ (p2NatOfDn k) := by
    rw [p2Length_ofKernel, p2Deq_iff_eq.mp hLen, p2NatOfDn_sub, p2Nat_roundtrip, p2Nat_roundtrip]
    rfl
  obtain ⟨b, q', hStR, hF', hNear'⟩ := hBlock (p2NatOfDn k) s q r (p2ListOfKernel w) u
    ((p2Nat_roundtrip (σ (p2NatOfDn k))) ▸ hE) hF hNear hLen'
    (p2TraceOfKernel (fun _ _ _ h => h) hTr)
  exact Part2.DaoliKernelExport.Exists.mk b (Part2.DaoliKernelExport.Exists.mk q'
    (Part2.DaoliKernelExport.DAnd.conj hStR (Part2.DaoliKernelExport.DAnd.conj hF' hNear')))

theorem p2BlockStep_ofKernel {S : Type u} {A : Type v} {Q : Type w} {B : Type z} {V : Type q}
    {PK : Part2.DaoliKernelExport.Process.{u, v} S A}
    {RK : Part2.DaoliKernelExport.Process.{w, z} Q B}
    {σ : Part2.DaoliKernelExport.DNat → Part2.DaoliKernelExport.DNat}
    {E : Part2.DaoliKernelExport.DNat → S → Prop}
    {F : Part2.DaoliKernelExport.DNat → Q → Prop}
    {near : S → Q → V → Prop} {gain : V → V}
    (hBlock : Part2.DaoliKernelExport.BlockStep.{u, v, w, z, q} S A Q B V PK RK σ E F near gain) :
    Becoming.Viability.BlockStep (p2ProcOfKernel PK) (p2ProcOfKernel RK)
      (fun k => p2NatOfDn (σ (p2DnOfNat k)))
      (fun k s => E (p2DnOfNat k) s) (fun k q => F (p2DnOfNat k) q) near gain := by
  intro k s q r w u hE hF hNear hLen hTr
  have hLen' : Part2.DaoliKernelExport.DEq.{1} Part2.DaoliKernelExport.DNat
      (Part2.DaoliKernelExport.length.{v} A (p2ListToKernel w))
      (Part2.DaoliKernelExport.sub (σ (Part2.DaoliKernelExport.DNat.succ (p2DnOfNat k)))
        (σ (p2DnOfNat k))) := by
    rw [p2Length_toKernel]
    apply p2Deq_iff_eq.mpr
    have hNat : w.length = p2NatOfDn (Part2.DaoliKernelExport.sub
        (σ (Part2.DaoliKernelExport.DNat.succ (p2DnOfNat k))) (σ (p2DnOfNat k))) := by
      rw [p2NatOfDn_sub]
      exact hLen
    have hDn := congrArg p2DnOfNat hNat
    rw [p2Dnat_roundtrip] at hDn
    exact hDn
  obtain ⟨b, hEx⟩ := hBlock (p2DnOfNat k) s q r (p2ListToKernel w) u
    ((p2Dnat_roundtrip (σ (p2DnOfNat k))) ▸ hE) hF hNear hLen'
    (p2TraceToKernel (fun _ _ _ h => h) hTr)
  obtain ⟨q', hPair⟩ := p2Dexists_iff_exists.mp hEx
  have hPair1 := p2Dand_iff_and.mp hPair
  have hPair2 := p2Dand_iff_and.mp hPair1.2
  exact ⟨b, q', hPair1.1, hPair2.1, hPair2.2⟩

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
-- 2. Viability Equivalence Proofs (49/49 Exported Viability Theorems)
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

-- (2) kernel_iff_gfp
def kernel_iff_gfp_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A)
    (guard : S → Prop) (s : S),
    DAnd
      (DaoliKernelExport.Kernel.{u, v} S A P guard s →
        DaoliKernelExport.Gfp.{u} S
          (DaoliKernelExport.guardBoxOp.{u} S
            (DaoliKernelExport.procStepRel.{u, v} S A P) guard) s)
      (DaoliKernelExport.Gfp.{u} S
        (DaoliKernelExport.guardBoxOp.{u} S
          (DaoliKernelExport.procStepRel.{u, v} S A P) guard) s →
        DaoliKernelExport.Kernel.{u, v} S A P guard s)

def kernel_iff_gfp_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard : S → Prop} {s : S},
    Becoming.Viability.Kernel P guard s ↔
      Becoming.Kernel.Modal.Gfp
        (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) s

theorem kernel_iff_gfp_wen_witness : kernel_iff_gfp_wen_stmt.{u, v} :=
  DaoliKernelExport.kernel_iff_gfp.{u, v}

theorem kernel_iff_gfp_becoming_witness : kernel_iff_gfp_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} => Becoming.Viability.kernel_iff_gfp

theorem kernel_iff_gfp_equiv :
    kernel_iff_gfp_wen_stmt.{u, v} ↔ kernel_iff_gfp_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ P guard s} =>
    ⟨fun hK =>
      have hG := (dand_iff_and.mp (hWen _ _ (procToKernel P) guard s)).1
        ((gfp_iff_held_struct (procToKernel P) guard s).mpr
          ((held_toKernel_iff_kernel P guard s).mpr hK))
      match hG with
      | ⟨K, hPF, hKs⟩ => ⟨K, fun x hKx =>
          have hP := dand_iff_and.mp (hPF x hKx)
          ⟨hP.1, fun y ⟨a, hSt⟩ => hP.2 y (DaoliKernelExport.Exists.mk a hSt)⟩, hKs⟩,
     fun ⟨K, hPF, hKs⟩ =>
      have hG : DaoliKernelExport.Gfp.{u} _
          (DaoliKernelExport.guardBoxOp.{u} _ (DaoliKernelExport.procStepRel.{u, v} _ _ (procToKernel P)) guard) s :=
        ⟨K, fun x hKx => DAnd.conj (hPF x hKx).1 (fun y ⟨a, hSt⟩ => (hPF x hKx).2 y ⟨a, hSt⟩), hKs⟩
      (held_toKernel_iff_kernel P guard s).mp
        ((gfp_iff_held_struct (procToKernel P) guard s).mp
          ((dand_iff_and.mp (hWen _ _ (procToKernel P) guard s)).2 hG))⟩,
   fun hBec _ _ P guard s =>
    DAnd.conj
      (fun hK =>
        have ⟨K, hPF, hKs⟩ := (hBec (P := procOfKernel P) (guard := guard) (s := s)).mp
          ((held_ofKernel_iff_kernel P guard s).mp ((gfp_iff_held_struct P guard s).mp hK))
        ⟨K, fun x hKx => DAnd.conj (hPF x hKx).1 (fun y ⟨a, hSt⟩ => (hPF x hKx).2 y ⟨a, hSt⟩), hKs⟩)
      (fun hG =>
        have hB := (hBec (P := procOfKernel P) (guard := guard) (s := s)).mpr
          (match hG with
           | ⟨K, hPF, hKs⟩ => ⟨K, fun x hKx =>
               have hP := dand_iff_and.mp (hPF x hKx)
               ⟨hP.1, fun y ⟨a, hSt⟩ => hP.2 y (DaoliKernelExport.Exists.mk a hSt)⟩, hKs⟩)
        (gfp_iff_held_struct P guard s).mpr ((held_ofKernel_iff_kernel P guard s).mpr hB))⟩

-- (3) kernel_iff_iter
def kernel_iff_iter_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A)
    (guard : S → Prop) (all : DaoliKernelExport.List.{u} S)
    (_ : ∀ x, guard x → DaoliKernelExport.Mem.{u} S x all) (s : S),
    DAnd
      (DaoliKernelExport.Kernel.{u, v} S A P guard s →
        DaoliKernelExport.iter.{u} S
          (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) guard)
          guard (DaoliKernelExport.length.{u} S all) s)
      (DaoliKernelExport.iter.{u} S
          (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) guard)
          guard (DaoliKernelExport.length.{u} S all) s →
        DaoliKernelExport.Kernel.{u, v} S A P guard s)

def kernel_iff_iter_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard : S → Prop}
    {all : _root_.List S}, (∀ x, guard x → x ∈ all) → ∀ {s : S},
    Becoming.Viability.Kernel P guard s ↔
      Becoming.Iteration.iter (Becoming.Iteration.regionStep (Generative.Steps P) guard) guard all.length s

theorem kernel_iff_iter_wen_witness : kernel_iff_iter_wen_stmt.{u, v} :=
  DaoliKernelExport.kernel_iff_iter.{u, v}

theorem kernel_iff_iter_becoming_witness : kernel_iff_iter_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} hW {_} => Becoming.Viability.kernel_iff_iter hW

theorem kernel_iff_iter_equiv :
    kernel_iff_iter_wen_stmt.{u, v} ↔ kernel_iff_iter_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ P guard all} within {s} =>
    have hPair := dand_iff_and.mp (hWen _ _ (procToKernel P) guard (listToKernel all)
      (fun x hx => (dmem_iff_mem_toKernel x all).mpr (within x hx)) s)
    ⟨fun hK =>
      have hIt := hPair.1 ((gfp_iff_held_struct (procToKernel P) guard s).mpr
        ((held_toKernel_iff_kernel P guard s).mpr hK))
      (iter_iff_iter_to P guard all.length s).mpr ((length_toKernel all) ▸ hIt),
     fun hIt =>
      (held_toKernel_iff_kernel P guard s).mp
        ((gfp_iff_held_struct (procToKernel P) guard s).mp
          (hPair.2 ((length_toKernel all).symm ▸ ((iter_iff_iter_to P guard all.length s).mp hIt))))⟩,
   fun hBec _ _ P guard all within s =>
    have hIff := hBec (P := procOfKernel P) (guard := guard) (all := listOfKernel all)
      (fun x hx => (dmem_iff_mem_ofKernel x all).mpr (within x hx)) (s := s)
    DAnd.conj
      (fun hK =>
        have hIt := hIff.mp ((held_ofKernel_iff_kernel P guard s).mp ((gfp_iff_held_struct P guard s).mp hK))
        (iter_iff_iter_from P guard (DaoliKernelExport.length _ all) s).mpr ((length_ofKernel all) ▸ hIt))
      (fun hIt =>
        (gfp_iff_held_struct P guard s).mpr
          ((held_ofKernel_iff_kernel P guard s).mpr
            (hIff.mpr ((length_ofKernel all).symm ▸
              ((iter_iff_iter_from P guard (DaoliKernelExport.length _ all) s).mp hIt)))))⟩

-- (4) kernel_iff_iter_pred_length
def kernel_iff_iter_pred_length_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A)
    (guard : S → Prop) (all : DaoliKernelExport.List.{u} S)
    (_ : ∀ x, DaoliKernelExport.Mem.{u} S x all) (n : DNat)
    (_ : DEq.{1} DNat (DaoliKernelExport.length.{u} S all) (DNat.succ n)) (s : S),
    DAnd
      (DaoliKernelExport.Kernel.{u, v} S A P guard s →
        DaoliKernelExport.iter.{u} S
          (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) guard)
          guard n s)
      (DaoliKernelExport.iter.{u} S
          (DaoliKernelExport.guardBoxOp.{u} S (DaoliKernelExport.procStepRel.{u, v} S A P) guard)
          guard n s →
        DaoliKernelExport.Kernel.{u, v} S A P guard s)

def kernel_iff_iter_pred_length_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard : S → Prop}
    {all : _root_.List S}, (∀ x, x ∈ all) → ∀ {n : Nat}, all.length = n + 1 → ∀ {s : S},
    Becoming.Viability.Kernel P guard s ↔
      Becoming.Iteration.iter (Becoming.Iteration.regionStep (Generative.Steps P) guard) guard n s

theorem kernel_iff_iter_pred_length_wen_witness : kernel_iff_iter_pred_length_wen_stmt.{u, v} :=
  DaoliKernelExport.kernel_iff_iter_pred_length.{u, v}

theorem kernel_iff_iter_pred_length_becoming_witness : kernel_iff_iter_pred_length_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} hE {_} hLen {_} => Becoming.Viability.kernel_iff_iter_pred_length hE hLen

theorem kernel_iff_iter_pred_length_equiv :
    kernel_iff_iter_pred_length_wen_stmt.{u, v} ↔ kernel_iff_iter_pred_length_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ P guard all} every {n} len {s} =>
    have hLenK : DEq.{1} DNat (DaoliKernelExport.length.{u} _ (listToKernel all)) (DNat.succ (dnOfNat n)) :=
      deq_iff_eq.mpr ((length_toKernel all).trans (congrArg dnOfNat len))
    have hPair := dand_iff_and.mp (hWen _ _ (procToKernel P) guard (listToKernel all)
      (fun x => (dmem_iff_mem_toKernel x all).mpr (every x)) (dnOfNat n) hLenK s)
    ⟨fun hK => (iter_iff_iter_to P guard n s).mpr (hPair.1 ((gfp_iff_held_struct (procToKernel P) guard s).mpr
        ((held_toKernel_iff_kernel P guard s).mpr hK))),
     fun hIt => (held_toKernel_iff_kernel P guard s).mp
        ((gfp_iff_held_struct (procToKernel P) guard s).mp
          (hPair.2 ((iter_iff_iter_to P guard n s).mp hIt)))⟩,
   fun hBec _ _ P guard all every n len s =>
    have hLenB : (listOfKernel all).length = natOfDn n + 1 :=
      (length_ofKernel all).trans (congrArg natOfDn (deq_iff_eq.mp len))
    have hIff := hBec (P := procOfKernel P) (guard := guard) (all := listOfKernel all)
      (fun x => (dmem_iff_mem_ofKernel x all).mpr (every x)) hLenB (s := s)
    DAnd.conj
      (fun hK => (iter_iff_iter_from P guard n s).mpr
        (hIff.mp ((held_ofKernel_iff_kernel P guard s).mp ((gfp_iff_held_struct P guard s).mp hK))))
      (fun hIt => (gfp_iff_held_struct P guard s).mpr
        ((held_ofKernel_iff_kernel P guard s).mpr
          (hIff.mpr ((iter_iff_iter_from P guard n s).mp hIt))))⟩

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
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (guard : S → Prop),
    DAnd
      (DaoliKernelExport.Certificate.{u, v} S A P guard (DaoliKernelExport.Kernel.{u, v} S A P guard))
      (∀ K : S → Prop, DaoliKernelExport.Certificate.{u, v} S A P guard K →
        ∀ s : S, K s → DaoliKernelExport.Kernel.{u, v} S A P guard s)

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
    have hPair := dand_iff_and.mp (hWen _ _ (procToKernel P) guard)
    have hCertB := (cert_toKernel_iff P guard (DaoliKernelExport.Kernel.{u, v} _ _ (procToKernel P) guard)).mp hPair.1
    ⟨⟨fun s hs => hCertB.within s ((gfp_iff_held_struct (procToKernel P) guard s).mpr
        ((held_toKernel_iff_kernel P guard s).mpr hs)),
      fun _ _ _ hSt hs => (held_toKernel_iff_kernel P guard _).mp
        ((gfp_iff_held_struct (procToKernel P) guard _).mp
          (hCertB.closed hSt ((gfp_iff_held_struct (procToKernel P) guard _).mpr
            ((held_toKernel_iff_kernel P guard _).mpr hs))))⟩,
     fun K cert s hs =>
      (held_toKernel_iff_kernel P guard s).mp
        ((gfp_iff_held_struct (procToKernel P) guard s).mp
          (hPair.2 K ((cert_toKernel_iff P guard K).mpr cert) s hs))⟩,
   fun hBec _ _ P guard =>
    have ⟨hCertB, hMaxB⟩ := hBec (P := procOfKernel P) (guard := guard)
    have hCertK := (cert_ofKernel_iff P guard (Becoming.Viability.Kernel (procOfKernel P) guard)).mpr hCertB
    DAnd.conj
      (DAnd.conj
        (fun x hx => hCertB.within x ((held_ofKernel_iff_kernel P guard x).mp ((gfp_iff_held_struct P guard x).mp hx)))
        (fun x hx y ⟨a, hSt⟩ =>
          (gfp_iff_held_struct P guard y).mpr
            ((held_ofKernel_iff_kernel P guard y).mpr
              (hCertB.closed (s := x) (a := a) (t := y) hSt
                ((held_ofKernel_iff_kernel P guard x).mp ((gfp_iff_held_struct P guard x).mp hx))))))
      (fun K cert s hs =>
        (gfp_iff_held_struct P guard s).mpr
          ((held_ofKernel_iff_kernel P guard s).mpr
            (hMaxB K ((cert_ofKernel_iff P guard K).mp cert) s hs)))⟩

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

-- (10b) Kernel.run
def Kernel_run_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A)
    (guard : S → Prop) (r : DaoliKernelExport.Run.{u, v} S A P),
    DaoliKernelExport.Kernel.{u, v} S A P guard
      (DaoliKernelExport.Run_state.{u, v} S A P r DNat.zero) →
    ∀ n : DNat, guard (DaoliKernelExport.Run_state.{u, v} S A P r n)

def Kernel_run_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {guard : S → Prop}
    (r : Generative.Run P),
    Becoming.Viability.Kernel P guard (r.state 0) →
    ∀ n : Nat, guard (r.state n)

theorem Kernel_run_wen_witness : Kernel_run_wen_stmt.{u, v} :=
  DaoliKernelExport.Kernel.run.{u, v}

theorem Kernel_run_becoming_witness : Kernel_run_becoming_stmt.{u, v} :=
  fun {_ _ _ _} r hK n => Becoming.Viability.Kernel.run r hK n

theorem Kernel_run_equiv :
    Kernel_run_wen_stmt.{u, v} ↔ Kernel_run_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ P guard} r hK n =>
    have hK0 : DaoliKernelExport.Kernel.{u, v} _ _ (procToKernel P) guard
        (DaoliKernelExport.Run_state.{u, v} _ _ (procToKernel P) (runToKernel r) DNat.zero) :=
      (gfp_iff_held_struct (procToKernel P) guard (r.state 0)).mpr
        ((held_toKernel_iff_kernel P guard (r.state 0)).mpr hK)
    (nat_roundtrip n) ▸ hWen _ _ (procToKernel P) guard (runToKernel r) hK0 (dnOfNat n),
   fun hBec _ _ P guard r hK n => by
    cases r with
    | mk st act step =>
      have hK0 : Becoming.Viability.Kernel (procOfKernel P) guard (st DNat.zero) :=
        (held_ofKernel_iff_kernel P guard (st DNat.zero)).mp
          ((gfp_iff_held_struct P guard (st DNat.zero)).mp hK)
      have hG := hBec (P := procOfKernel P) ⟨fun m => st (dnOfNat m), fun m => act (dnOfNat m), fun m => step (dnOfNat m)⟩ hK0 (natOfDn n)
      rw [dnat_roundtrip] at hG
      exact hG⟩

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

-- (20b) below_closed
def below_closed_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (rel : S → S → Prop)
    (_ : ∀ a b c, rel a b → rel b c → rel a c)
    (f : S → A → S) (adm : A → Prop) (e : A)
    (_ : ∀ p a b, rel a b → rel (f a p) (f b p))
    (_ : ∀ p x, adm p → rel (f x p) (f x e))
    (a : S) (_ : rel (f a e) a)
    (x : S) (p : A), adm p → rel x a → rel (f x p) a

def below_closed_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {rel : S → S → Prop},
    (∀ a b c, rel a b → rel b c → rel a c) →
    ∀ {f : S → A → S} {adm : A → Prop} {e : A},
    (∀ p a b, rel a b → rel (f a p) (f b p)) →
    (∀ p x, adm p → rel (f x p) (f x e)) →
    ∀ {a : S}, rel (f a e) a →
    ∀ x p, adm p → rel x a → rel (f x p) a

theorem below_closed_wen_witness : below_closed_wen_stmt.{u, v} :=
  DaoliKernelExport.below_closed.{u, v}

theorem below_closed_becoming_witness : below_closed_becoming_stmt.{u, v} :=
  fun {_ _ _} hTr {_ _ _} hM hD {_} hE x p hp hx =>
    Becoming.Viability.below_closed hTr hM hD hE x p hp hx

theorem below_closed_equiv :
    below_closed_wen_stmt.{u, v} ↔ below_closed_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ rel} hTr {f adm e} hM hD {a} hE x p hp hx =>
    hWen _ _ rel hTr f adm e hM hD a hE x p hp hx,
   fun hBec _ _ rel hTr f adm e hM hD a hE x p hp hx =>
    hBec hTr hM hD hE x p hp hx⟩

-- (20c) kept_below_iff
def kept_below_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (rel : S → S → Prop)
    (_ : ∀ a b c, rel a b → rel b c → rel a c)
    (f : S → A → S) (adm : A → Prop) (e : A) (_ : adm e)
    (_ : ∀ p a b, rel a b → rel (f a p) (f b p))
    (_ : ∀ p x, adm p → rel (f x p) (f x e))
    (a : S),
    DAnd
      (DaoliKernelExport.Kernel.{u, v} S A (DaoliKernelExport.disturbedProcess.{u, v} S A f adm)
        (fun x => rel x a) a → DAnd (rel a a) (rel (f a e) a))
      (DAnd (rel a a) (rel (f a e) a) →
        DaoliKernelExport.Kernel.{u, v} S A (DaoliKernelExport.disturbedProcess.{u, v} S A f adm)
          (fun x => rel x a) a)

def kept_below_iff_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {rel : S → S → Prop},
    (∀ a b c, rel a b → rel b c → rel a c) →
    ∀ {f : S → A → S} {adm : A → Prop} {e : A},
    adm e →
    (∀ p a b, rel a b → rel (f a p) (f b p)) →
    (∀ p x, adm p → rel (f x p) (f x e)) →
    ∀ {a : S},
    Becoming.Viability.Kernel (Becoming.Viability.disturbed f adm) (fun x => rel x a) a ↔
      rel a a ∧ rel (f a e) a

theorem kept_below_iff_wen_witness : kept_below_iff_wen_stmt.{u, v} :=
  DaoliKernelExport.kept_below_iff.{u, v}

theorem kept_below_iff_becoming_witness : kept_below_iff_becoming_stmt.{u, v} :=
  fun {_ _ _} hTr {_ _ _} hE hM hD {_} => Becoming.Viability.kept_below_iff hTr hE hM hD

theorem kept_below_iff_equiv :
    kept_below_iff_wen_stmt.{u, v} ↔ kept_below_iff_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ rel} hTr {f adm e} hE hM hD {a} =>
    have hPair := dand_iff_and.mp (hWen _ _ rel hTr f adm e hE hM hD a)
    have hG : DaoliKernelExport.Kernel.{u, v} _ _
        (DaoliKernelExport.disturbedProcess.{u, v} _ _ f adm) (fun x => rel x a) a ↔
        Becoming.Viability.Kernel (Becoming.Viability.disturbed f adm) (fun x => rel x a) a :=
      ⟨fun hK t ⟨w, tr⟩ =>
        (gfp_iff_held_struct (DaoliKernelExport.disturbedProcess.{u, v} _ _ f adm) (fun x => rel x a) a).mp hK t
          (traceToKernel (fun _ _ _ ⟨ha, he⟩ => DAnd.conj ha (deq_iff_eq.mpr he)) tr),
       fun hK =>
        (gfp_iff_held_struct (DaoliKernelExport.disturbedProcess.{u, v} _ _ f adm) (fun x => rel x a) a).mpr
          (fun t tr => hK t ⟨_, traceOfKernel
            (fun _ _ _ h => ⟨(dand_iff_and.mp h).1, deq_iff_eq.mp (dand_iff_and.mp h).2⟩) tr⟩)⟩
    ⟨fun hK => dand_iff_and.mp (hPair.1 (hG.mpr hK)),
     fun hR => hG.mp (hPair.2 (dand_iff_and.mpr hR))⟩,
   fun hBec _ _ rel hTr f adm e hE hM hD a =>
    have hIff := hBec hTr hE hM hD (a := a)
    have hG : DaoliKernelExport.Kernel.{u, v} _ _
        (DaoliKernelExport.disturbedProcess.{u, v} _ _ f adm) (fun x => rel x a) a ↔
        Becoming.Viability.Kernel (Becoming.Viability.disturbed f adm) (fun x => rel x a) a :=
      ⟨fun hK t ⟨w, tr⟩ =>
        (gfp_iff_held_struct (DaoliKernelExport.disturbedProcess.{u, v} _ _ f adm) (fun x => rel x a) a).mp hK t
          (traceToKernel (fun _ _ _ ⟨ha, he⟩ => DAnd.conj ha (deq_iff_eq.mpr he)) tr),
       fun hK =>
        (gfp_iff_held_struct (DaoliKernelExport.disturbedProcess.{u, v} _ _ f adm) (fun x => rel x a) a).mpr
          (fun t tr => hK t ⟨_, traceOfKernel
            (fun _ _ _ h => ⟨(dand_iff_and.mp h).1, deq_iff_eq.mp (dand_iff_and.mp h).2⟩) tr⟩)⟩
    DAnd.conj (fun hK => dand_iff_and.mpr (hIff.mp (hG.mp hK)))
      (fun hR => hG.mpr (hIff.mpr (dand_iff_and.mp hR)))⟩

-- (20d) needs_admissible
def needs_admissible_wen_stmt : Prop :=
  DAnd
    ((_ : DNat → DaoliKernelExport.Unit) → (∀ _ : DNat, DFalse) → ∀ _ : DNat, DFalse)
    (DaoliKernelExport.Exists.{1} (DaoliKernelExport.Unit → Prop) (fun K =>
      DAnd (K DaoliKernelExport.Unit.star)
        (DAnd (∀ x : DaoliKernelExport.Unit, K x → DFalse)
          (∀ x _ : DaoliKernelExport.Unit, DFalse → K x → K x))) → DFalse)

def needs_admissible_becoming_stmt : Prop :=
  (∀ d : Nat → _root_.Unit, (∀ n, (fun _ : _root_.Unit => False) (d n)) →
    ∀ n, (fun _ : _root_.Unit => False) (Becoming.Viability.history (fun s _ => s) () d n)) ∧
  ¬ ∃ K : _root_.Unit → Prop, K () ∧ (∀ x, K x → False) ∧
    ∀ x a, (fun _ : _root_.Unit => False) a → K x → K ((fun s _ => s) x a)

theorem needs_admissible_wen_witness : needs_admissible_wen_stmt :=
  DaoliKernelExport.needs_admissible

theorem needs_admissible_becoming_witness : needs_admissible_becoming_stmt :=
  Becoming.Viability.needs_admissible

theorem needs_admissible_equiv :
    needs_admissible_wen_stmt ↔ needs_admissible_becoming_stmt :=
  ⟨fun hWen =>
    have hP := dand_iff_and.mp hWen
    ⟨fun _ hAdm n => False.elim (hP.1 (fun _ => DaoliKernelExport.Unit.star)
        (fun m => hAdm (natOfDn m)) (dnOfNat n)),
     fun ⟨K, hKs, hKw, _⟩ => hP.2 (DaoliKernelExport.Exists.mk (fun u => K (unitOfKernel u))
       (DAnd.conj hKs (DAnd.conj (fun x hx => hKw (unitOfKernel x) hx)
         (fun _ _ hf => False.elim hf))))⟩,
   fun hBec =>
    DAnd.conj
      (fun d hAdm n => False.elim (hBec.1 (fun k => unitOfKernel (d (dnOfNat k)))
        (fun k => hAdm (dnOfNat k)) (natOfDn n)))
      (fun ⟨K, hP⟩ =>
        have hP1 := dand_iff_and.mp hP
        have hP2 := dand_iff_and.mp hP1.2
        hBec.2 ⟨fun u => K (unitToKernel u), hP1.1, fun x hx => hP2.1 (unitToKernel x) hx,
          fun _ _ hf => False.elim hf⟩)⟩

-- (20e) guardedStep_none
def guardedStep_none_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (guard : S → Prop)
    (dec : ∀ s, DaoliKernelExport.Dec (guard s)) (a : A),
    DEq.{u + 1} (DaoliKernelExport.Option.{u} S)
      (DaoliKernelExport.guardedStep.{u, v} S A f guard dec a DaoliKernelExport.Option.none)
      DaoliKernelExport.Option.none

def guardedStep_none_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} (f : S → A → S) (guard : S → Prop)
    [DecidablePred guard] (a : A),
    Becoming.Viability.guardedStep f guard a none = none

theorem guardedStep_none_wen_witness : guardedStep_none_wen_stmt.{u, v} :=
  DaoliKernelExport.guardedStep_none.{u, v}

theorem guardedStep_none_becoming_witness : guardedStep_none_becoming_stmt.{u, v} :=
  fun f guard _ a => Becoming.Viability.guardedStep_none f guard a

theorem guardedStep_none_equiv :
    guardedStep_none_wen_stmt.{u, v} ↔ guardedStep_none_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _} f guard dec a =>
    have hK := deq_iff_eq.mp (hWen _ _ f guard (fun s => decOfDecidable (dec s)) a)
    congrArg optionOfKernel ((guardedStep_toKernel_eq f guard dec a none).trans hK),
   fun hBec _ _ f guard dec a =>
    have hB := @hBec _ _ f guard (fun s => decidableOfDec (dec s)) a
    deq_iff_eq.mpr (congrArg optionToKernel
      ((guardedStep_ofKernel_eq f guard dec a DaoliKernelExport.Option.none).trans hB)
      |>.trans (option_toKernel_ofKernel _) |> fun h =>
        (option_toKernel_ofKernel _).symm.trans h)⟩

-- (20f) ready_of_step
def ready_of_step_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (guard : S → Prop)
    (dec : ∀ s, DaoliKernelExport.Dec (guard s)) (a : A) (s t : S),
    DEq.{u + 1} (DaoliKernelExport.Option.{u} S)
      (DaoliKernelExport.guardedStep.{u, v} S A f guard dec a (DaoliKernelExport.Option.some s))
      (DaoliKernelExport.Option.some t) →
    DAnd (guard s) (guard (f s a))

def ready_of_step_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {f : S → A → S} {guard : S → Prop}
    [DecidablePred guard] {a : A} {s t : S},
    Becoming.Viability.guardedStep f guard a (some s) = some t →
    guard s ∧ guard (f s a)

theorem ready_of_step_wen_witness : ready_of_step_wen_stmt.{u, v} :=
  DaoliKernelExport.ready_of_step.{u, v}

theorem ready_of_step_becoming_witness : ready_of_step_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _ _ _ _} h => Becoming.Viability.ready_of_step h

theorem ready_of_step_equiv :
    ready_of_step_wen_stmt.{u, v} ↔ ready_of_step_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ f guard dec a s t} hStep =>
    have hK := (guardedStep_toKernel_eq f guard dec a (some s)).symm.trans (congrArg optionToKernel hStep)
    dand_iff_and.mp (hWen _ _ f guard (fun x => decOfDecidable (dec x)) a s t (deq_iff_eq.mpr hK)),
   fun hBec _ _ f guard dec a s t hStep =>
    have hB := (guardedStep_ofKernel_eq f guard dec a (DaoliKernelExport.Option.some s)).symm.trans
      (congrArg optionOfKernel (deq_iff_eq.mp hStep))
    dand_iff_and.mpr (@hBec _ _ f guard (fun x => decidableOfDec (dec x)) a s t hB)⟩

-- (20g) step_of_ready
def step_of_ready_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (guard : S → Prop)
    (dec : ∀ s, DaoliKernelExport.Dec (guard s)) (a : A) (s : S),
    DAnd (guard s) (guard (f s a)) →
    DEq.{u + 1} (DaoliKernelExport.Option.{u} S)
      (DaoliKernelExport.guardedStep.{u, v} S A f guard dec a (DaoliKernelExport.Option.some s))
      (DaoliKernelExport.Option.some (f s a))

def step_of_ready_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {f : S → A → S} {guard : S → Prop}
    [DecidablePred guard] {a : A} {s : S},
    guard s ∧ guard (f s a) →
    Becoming.Viability.guardedStep f guard a (some s) = some (f s a)

theorem step_of_ready_wen_witness : step_of_ready_wen_stmt.{u, v} :=
  DaoliKernelExport.step_of_ready.{u, v}

theorem step_of_ready_becoming_witness : step_of_ready_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _ _ _} h => Becoming.Viability.step_of_ready h

theorem step_of_ready_equiv :
    step_of_ready_wen_stmt.{u, v} ↔ step_of_ready_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ f guard dec a s} hR =>
    have hK := deq_iff_eq.mp (hWen _ _ f guard (fun x => decOfDecidable (dec x)) a s (dand_iff_and.mpr hR))
    congrArg optionOfKernel ((guardedStep_toKernel_eq f guard dec a (some s)).trans hK),
   fun hBec _ _ f guard dec a s hR =>
    have hB := @hBec _ _ f guard (fun x => decidableOfDec (dec x)) a s (dand_iff_and.mp hR)
    have hK := (option_toKernel_ofKernel _).symm.trans
      (congrArg optionToKernel ((guardedStep_ofKernel_eq f guard dec a (DaoliKernelExport.Option.some s)).trans hB))
    deq_iff_eq.mpr hK⟩

-- (20h) agrees_of_within
def agrees_of_within_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (guard : S → Prop)
    (dec : ∀ s, DaoliKernelExport.Dec (guard s)) (s : S) (d : DNat → A),
    (∀ n : DNat, guard (DaoliKernelExport.history.{u, v} S A f s d n)) →
    ∀ n : DNat, DEq.{u + 1} (DaoliKernelExport.Option.{u} S)
      (DaoliKernelExport.guardedHistory.{u, v} S A f guard dec s d n)
      (DaoliKernelExport.Option.some (DaoliKernelExport.history.{u, v} S A f s d n))

def agrees_of_within_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {f : S → A → S} {guard : S → Prop}
    [DecidablePred guard] {s : S} {d : Nat → A},
    (∀ n, guard (Becoming.Viability.history f s d n)) →
    ∀ n, Becoming.Viability.guardedHistory f guard s d n = some (Becoming.Viability.history f s d n)

theorem agrees_of_within_wen_witness : agrees_of_within_wen_stmt.{u, v} :=
  DaoliKernelExport.agrees_of_within.{u, v}

theorem agrees_of_within_becoming_witness : agrees_of_within_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _ _ _} hW n => Becoming.Viability.agrees_of_within hW n

theorem agrees_of_within_equiv :
    agrees_of_within_wen_stmt.{u, v} ↔ agrees_of_within_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ f guard dec s d} hW n => by
    have hK := deq_iff_eq.mp (hWen _ _ f guard (fun x => decOfDecidable (dec x)) s
      (fun k => d (natOfDn k)) (fun k => by rw [← history_ofKernel]; exact hW (natOfDn k)) (dnOfNat n))
    rw [← guardedHistory_toKernel f guard dec s d n, ← history_toKernel] at hK
    exact congrArg optionOfKernel hK,
   fun hBec _ _ f guard dec s d hW n => by
    have hB := @hBec _ _ f guard (fun x => decidableOfDec (dec x)) s
      (fun k => d (dnOfNat k)) (fun k => by rw [history_toKernel]; exact hW (dnOfNat k)) (natOfDn n)
    rw [← guardedHistory_ofKernel f guard dec s d n, ← history_ofKernel] at hB
    have hK := (option_toKernel_ofKernel _).symm.trans (congrArg optionToKernel hB)
    exact deq_iff_eq.mpr hK⟩

-- (20i) guarded_iff
def guarded_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (guard : S → Prop)
    (dec : ∀ s, DaoliKernelExport.Dec (guard s)) (s : S) (d : DNat → A),
    DAnd
      ((∀ n : DNat, DEq.{u + 1} (DaoliKernelExport.Option.{u} S)
          (DaoliKernelExport.guardedHistory.{u, v} S A f guard dec s d n)
          (DaoliKernelExport.Option.some (DaoliKernelExport.history.{u, v} S A f s d n))) →
        ∀ n : DNat, guard (DaoliKernelExport.history.{u, v} S A f s d n))
      ((∀ n : DNat, guard (DaoliKernelExport.history.{u, v} S A f s d n)) →
        ∀ n : DNat, DEq.{u + 1} (DaoliKernelExport.Option.{u} S)
          (DaoliKernelExport.guardedHistory.{u, v} S A f guard dec s d n)
          (DaoliKernelExport.Option.some (DaoliKernelExport.history.{u, v} S A f s d n)))

def guarded_iff_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {f : S → A → S} {guard : S → Prop}
    [DecidablePred guard] {s : S} {d : Nat → A},
    (∀ n, Becoming.Viability.guardedHistory f guard s d n = some (Becoming.Viability.history f s d n)) ↔
      ∀ n, guard (Becoming.Viability.history f s d n)

theorem guarded_iff_wen_witness : guarded_iff_wen_stmt.{u, v} :=
  DaoliKernelExport.guarded_iff.{u, v}

theorem guarded_iff_becoming_witness : guarded_iff_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _ _ _} => Becoming.Viability.guarded_iff

theorem history_congr {S : Type u} {A : Type v} (f : S → A → S) (s : S)
    {d1 d2 : Nat → A} (hd : ∀ k, d1 k = d2 k) : ∀ n,
    Becoming.Viability.history f s d1 n = Becoming.Viability.history f s d2 n
  | 0 => rfl
  | n + 1 => by
    change f (Becoming.Viability.history f s d1 n) (d1 n) =
      f (Becoming.Viability.history f s d2 n) (d2 n)
    rw [history_congr f s hd n, hd n]

theorem dhistory_congr {S : Type u} {A : Type v} (f : S → A → S) (s : S)
    {d1 d2 : DNat → A} (hd : ∀ k, d1 k = d2 k) : ∀ n,
    DaoliKernelExport.history.{u, v} S A f s d1 n = DaoliKernelExport.history.{u, v} S A f s d2 n
  | DNat.zero => rfl
  | DNat.succ n => by
    change f (DaoliKernelExport.history.{u, v} S A f s d1 n) (d1 n) =
      f (DaoliKernelExport.history.{u, v} S A f s d2 n) (d2 n)
    rw [dhistory_congr f s hd n, hd n]

theorem guardedHistory_congr {S : Type u} {A : Type v} (f : S → A → S) (guard : S → Prop)
    (dec : ∀ x, Decidable (guard x)) (s : S) {d1 d2 : Nat → A} (hd : ∀ k, d1 k = d2 k) : ∀ n,
    @Becoming.Viability.guardedHistory S A f guard dec s d1 n =
      @Becoming.Viability.guardedHistory S A f guard dec s d2 n
  | 0 => rfl
  | n + 1 => by
    change @Becoming.Viability.guardedStep S A f guard dec (d1 n)
        (@Becoming.Viability.guardedHistory S A f guard dec s d1 n) =
      @Becoming.Viability.guardedStep S A f guard dec (d2 n)
        (@Becoming.Viability.guardedHistory S A f guard dec s d2 n)
    rw [guardedHistory_congr f guard dec s hd n, hd n]

theorem guarded_iff_equiv :
    guarded_iff_wen_stmt.{u, v} ↔ guarded_iff_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ f guard dec s d} =>
    have hPair := dand_iff_and.mp (hWen _ _ f guard (fun x => decOfDecidable (dec x)) s
      (fun k => d (natOfDn k)))
    ⟨fun hAg n => by
      have hK := hPair.1 (fun k => by
        have hB := hAg (natOfDn k)
        have hEq := congrArg optionToKernel hB
        rw [guardedHistory_toKernel f guard dec s d (natOfDn k), dnat_roundtrip,
            history_toKernel, dnat_roundtrip] at hEq
        exact deq_iff_eq.mpr hEq) (dnOfNat n)
      rw [← history_toKernel] at hK
      exact hK,
     fun hW n => by
      have hK := deq_iff_eq.mp (hPair.2 (fun k => by rw [← history_ofKernel]; exact hW (natOfDn k)) (dnOfNat n))
      rw [← guardedHistory_toKernel f guard dec s d n, ← history_toKernel] at hK
      exact congrArg optionOfKernel hK⟩,
   fun hBec _ _ f guard dec s d =>
    have hIff := @hBec _ _ f guard (fun x => decidableOfDec (dec x)) s (fun k => d (dnOfNat k))
    DAnd.conj
      (fun hAg n => by
        have hB := hIff.mp (fun k => by
          have hK := congrArg optionOfKernel (deq_iff_eq.mp (hAg (dnOfNat k)))
          rw [guardedHistory_ofKernel f guard dec s d (dnOfNat k), nat_roundtrip] at hK
          have hH : Becoming.Viability.history f s (fun j => d (dnOfNat j)) k =
              DaoliKernelExport.history.{u, v} _ _ f s d (dnOfNat k) := by
            rw [← history_toKernel]
            exact (dhistory_congr f s (fun x => congrArg d (dnat_roundtrip x)) (dnOfNat k)).symm
          rw [← hH] at hK
          exact hK) (natOfDn n)
        rw [← history_ofKernel] at hB
        exact hB)
      (fun hW n => by
        have hB := hIff.mpr (fun k => by
          have hH : Becoming.Viability.history f s (fun j => d (dnOfNat j)) k =
              DaoliKernelExport.history.{u, v} _ _ f s d (dnOfNat k) := by
            rw [← history_toKernel]
            exact (dhistory_congr f s (fun x => congrArg d (dnat_roundtrip x)) (dnOfNat k)).symm
          rw [hH]
          exact hW (dnOfNat k)) (natOfDn n)
        rw [← guardedHistory_ofKernel f guard dec s d n, ← history_ofKernel] at hB
        exact deq_iff_eq.mpr ((option_toKernel_ofKernel _).symm.trans (congrArg optionToKernel hB)))⟩

-- (20j) guarded_never_fails_iff
def guarded_never_fails_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (f : S → A → S) (adm : A → Prop) (guard : S → Prop)
    (dec : ∀ s, DaoliKernelExport.Dec (guard s)) (s : S) (a0 : A) (_ : adm a0),
    DAnd
      ((∀ d : DNat → A, (∀ n : DNat, adm (d n)) →
          ∀ n : DNat, DEq.{u + 1} (DaoliKernelExport.Option.{u} S)
            (DaoliKernelExport.guardedHistory.{u, v} S A f guard dec s d n)
            (DaoliKernelExport.Option.some (DaoliKernelExport.history.{u, v} S A f s d n))) →
        DaoliKernelExport.Exists.{u + 1} (S → Prop) (fun K =>
          DAnd (K s) (DAnd (∀ x, K x → guard x) (∀ x a, adm a → K x → K (f x a)))))
      (DaoliKernelExport.Exists.{u + 1} (S → Prop) (fun K =>
          DAnd (K s) (DAnd (∀ x, K x → guard x) (∀ x a, adm a → K x → K (f x a)))) →
        ∀ d : DNat → A, (∀ n : DNat, adm (d n)) →
          ∀ n : DNat, DEq.{u + 1} (DaoliKernelExport.Option.{u} S)
            (DaoliKernelExport.guardedHistory.{u, v} S A f guard dec s d n)
            (DaoliKernelExport.Option.some (DaoliKernelExport.history.{u, v} S A f s d n)))

def guarded_never_fails_iff_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {f : S → A → S} {adm : A → Prop} {guard : S → Prop}
    [DecidablePred guard] {s : S} {a0 : A}, adm a0 →
    ((∀ d : Nat → A, (∀ n, adm (d n)) →
        ∀ n, Becoming.Viability.guardedHistory f guard s d n = some (Becoming.Viability.history f s d n)) ↔
      ∃ K : S → Prop, K s ∧ (∀ x, K x → guard x) ∧ ∀ x a, adm a → K x → K (f x a))

theorem guarded_never_fails_iff_wen_witness : guarded_never_fails_iff_wen_stmt.{u, v} :=
  DaoliKernelExport.guarded_never_fails_iff.{u, v}

theorem guarded_never_fails_iff_becoming_witness : guarded_never_fails_iff_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _ _ _ _} h0 => Becoming.Viability.guarded_never_fails_iff h0

theorem guarded_never_fails_iff_equiv :
    guarded_never_fails_iff_wen_stmt.{u, v} ↔ guarded_never_fails_iff_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ f adm guard dec s a0} h0 =>
    have hPair := dand_iff_and.mp (hWen _ _ f adm guard (fun x => decOfDecidable (dec x)) s a0 h0)
    ⟨fun hAg => by
      have ⟨K, hP⟩ := hPair.1 (fun d hAdm k => by
        have hB := congrArg optionToKernel (hAg (fun m => d (dnOfNat m)) (fun m => hAdm (dnOfNat m)) (natOfDn k))
        rw [guardedHistory_toKernel f guard dec s (fun m => d (dnOfNat m)) (natOfDn k), dnat_roundtrip,
            history_toKernel, dnat_roundtrip] at hB
        have hG : DaoliKernelExport.guardedHistory.{u, v} _ _ f guard (fun x => decOfDecidable (dec x)) s
              (fun j => d (dnOfNat (natOfDn j))) k =
            DaoliKernelExport.guardedHistory.{u, v} _ _ f guard (fun x => decOfDecidable (dec x)) s d k := by
          clear hB
          induction k with
          | zero => rfl
          | succ m ih =>
            change DaoliKernelExport.guardedStep.{u, v} _ _ f guard _ (d (dnOfNat (natOfDn m))) _ =
              DaoliKernelExport.guardedStep.{u, v} _ _ f guard _ (d m) _
            rw [ih, dnat_roundtrip]
        rw [hG, dhistory_congr f s (fun x => congrArg d (dnat_roundtrip x)) k] at hB
        exact deq_iff_eq.mpr hB)
      have hP1 := dand_iff_and.mp hP
      have hP2 := dand_iff_and.mp hP1.2
      exact ⟨K, hP1.1, hP2.1, hP2.2⟩,
     fun ⟨K, hKs, hKw, hKc⟩ d hAdm n => by
      have hK := deq_iff_eq.mp (hPair.2 (DaoliKernelExport.Exists.mk K (DAnd.conj hKs (DAnd.conj hKw hKc)))
        (fun k => d (natOfDn k)) (fun k => hAdm (natOfDn k)) (dnOfNat n))
      rw [← guardedHistory_toKernel f guard dec s d n, ← history_toKernel] at hK
      exact congrArg optionOfKernel hK⟩,
   fun hBec _ _ f adm guard dec s a0 h0 =>
    have hIff := @hBec _ _ f adm guard (fun x => decidableOfDec (dec x)) s a0 h0
    DAnd.conj
      (fun hAg => by
        have ⟨K, hKs, hKw, hKc⟩ := hIff.mp (fun d hAdm n => by
          have hK := deq_iff_eq.mp (hAg (fun k => d (natOfDn k)) (fun k => hAdm (natOfDn k)) (dnOfNat n))
          have hB := congrArg optionOfKernel hK
          rw [guardedHistory_ofKernel f guard dec s (fun k => d (natOfDn k)) (dnOfNat n),
              nat_roundtrip, history_ofKernel, nat_roundtrip,
              guardedHistory_congr f guard (fun x => decidableOfDec (dec x)) s
                (fun x => congrArg d (nat_roundtrip x)) n,
              history_congr f s (fun x => congrArg d (nat_roundtrip x)) n] at hB
          exact hB)
        exact DaoliKernelExport.Exists.mk K (DAnd.conj hKs (DAnd.conj hKw hKc)))
      (fun ⟨K, hP⟩ d hAdm n => by
        have hP1 := dand_iff_and.mp hP
        have hP2 := dand_iff_and.mp hP1.2
        have hB := hIff.mpr ⟨K, hP1.1, hP2.1, hP2.2⟩ (fun m => d (dnOfNat m)) (fun m => hAdm (dnOfNat m)) (natOfDn n)
        rw [← guardedHistory_ofKernel f guard dec s d n, ← history_ofKernel] at hB
        exact deq_iff_eq.mpr ((option_toKernel_ofKernel _).symm.trans (congrArg optionToKernel hB)))⟩

-- (20k) dpi_scale_id
def dpi_scale_id_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V) (S : Type v)
    (dS : DaoliKernelExport.QuasiDist.{u, v} V M S),
    DaoliKernelExport.IsScaleDPI.{u, v, v} V M S S dS dS (DaoliKernelExport.AM_id.{v} S)

def dpi_scale_id_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Viability.OrderedScale V} {S : Type v}
    (dS : Becoming.Viability.QuasiDist M S),
    Becoming.Viability.IsScaleDPI dS dS (Becoming.Generative.AdmissibleMap.id S)

theorem dpi_scale_id_wen_witness : dpi_scale_id_wen_stmt.{u, v} :=
  DaoliKernelExport.dpi_scale_id.{u, v}

theorem dpi_scale_id_becoming_witness : dpi_scale_id_becoming_stmt.{u, v} :=
  fun {_ _ _} dS => Becoming.Viability.dpi_scale_id dS

theorem dpi_scale_id_equiv :
    dpi_scale_id_wen_stmt.{u, v} ↔ dpi_scale_id_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ M _} dS x y => by
    have hK := hWen _ (scaleToWen M) _ (qdToWen dS) x y
    exact hK,
   fun hBec _ M _ dS x y => by
    have hB := hBec (qdToLean dS) x y
    cases dS
    exact hB⟩

-- (20l) dpi_scale_comp
def dpi_scale_comp_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V)
    (S : Type v) (T : Type w) (W : Type z)
    (dS : DaoliKernelExport.QuasiDist.{u, v} V M S)
    (dT : DaoliKernelExport.QuasiDist.{u, w} V M T)
    (dW : DaoliKernelExport.QuasiDist.{u, z} V M W)
    (g : DaoliKernelExport.AdmissibleMap.{w, z} T W)
    (f : DaoliKernelExport.AdmissibleMap.{v, w} S T),
    DaoliKernelExport.IsScaleDPI.{u, w, z} V M T W dT dW g →
    DaoliKernelExport.IsScaleDPI.{u, v, w} V M S T dS dT f →
    DaoliKernelExport.IsScaleDPI.{u, v, z} V M S W dS dW
      (DaoliKernelExport.AM_comp.{v, w, z} S T W g f)

def dpi_scale_comp_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Viability.OrderedScale V}
    {S : Type v} {T : Type w} {W : Type z}
    {dS : Becoming.Viability.QuasiDist M S}
    {dT : Becoming.Viability.QuasiDist M T}
    {dW : Becoming.Viability.QuasiDist M W}
    {g : Becoming.Generative.AdmissibleMap T W}
    {f : Becoming.Generative.AdmissibleMap S T},
    Becoming.Viability.IsScaleDPI dT dW g →
    Becoming.Viability.IsScaleDPI dS dT f →
    Becoming.Viability.IsScaleDPI dS dW (g.comp f)

theorem dpi_scale_comp_wen_witness : dpi_scale_comp_wen_stmt.{u, v, w, z} :=
  DaoliKernelExport.dpi_scale_comp.{u, v, w, z}

theorem dpi_scale_comp_becoming_witness : dpi_scale_comp_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _ _ _ _ _ _} hg hf => Becoming.Viability.dpi_scale_comp hg hf

theorem dpi_scale_comp_equiv :
    dpi_scale_comp_wen_stmt.{u, v, w, z} ↔ dpi_scale_comp_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen {_ M _ _ _ dS dT dW g f} hg hf x y =>
    hWen _ (scaleToWen M) _ _ _ (qdToWen dS) (qdToWen dT) (qdToWen dW)
      (amToWen g) (amToWen f) hg hf x y,
   fun hBec _ M _ _ _ dS dT dW g f hg hf x y => by
    have hB := hBec (dS := qdToLean dS) (dT := qdToLean dT) (dW := qdToLean dW)
      (g := amToLean g) (f := amToLean f)
      (fun a b => by cases dT; cases dW; exact hg a b)
      (fun a b => by cases dS; cases dT; exact hf a b) x y
    cases dS; cases dW
    exact hB⟩

-- (20m) dpi_scale_iter
def dpi_scale_iter_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V) (S : Type v)
    (dS : DaoliKernelExport.QuasiDist.{u, v} V M S)
    (f : DaoliKernelExport.AdmissibleMap.{v, v} S S),
    DaoliKernelExport.IsScaleDPI.{u, v, v} V M S S dS dS f →
    ∀ (n : DNat) (x y : S),
      DaoliKernelExport.OS_le.{u} V M
        (DaoliKernelExport.QD_d.{u, v} V M S dS
          (DaoliKernelExport.iterMap.{v} S (DaoliKernelExport.AM_apply.{v, v} S S f) n x)
          (DaoliKernelExport.iterMap.{v} S (DaoliKernelExport.AM_apply.{v, v} S S f) n y))
        (DaoliKernelExport.QD_d.{u, v} V M S dS x y)

def dpi_scale_iter_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Viability.OrderedScale V} {S : Type v}
    {dS : Becoming.Viability.QuasiDist M S} {f : Becoming.Generative.AdmissibleMap S S},
    Becoming.Viability.IsScaleDPI dS dS f →
    ∀ (n : Nat) (x y : S),
      M.le (dS.d (Becoming.Viability.iterMap f.apply n x)
                 (Becoming.Viability.iterMap f.apply n y))
           (dS.d x y)

theorem dpi_scale_iter_wen_witness : dpi_scale_iter_wen_stmt.{u, v} :=
  DaoliKernelExport.dpi_scale_iter.{u, v}

theorem dpi_scale_iter_becoming_witness : dpi_scale_iter_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} hf => Becoming.Viability.dpi_scale_iter hf

theorem dpi_scale_iter_equiv :
    dpi_scale_iter_wen_stmt.{u, v} ↔ dpi_scale_iter_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ M _ dS f} hf n x y => by
    have hK := hWen _ (scaleToWen M) _ (qdToWen dS) (amToWen f) hf (dnOfNat n) x y
    change M.le (dS.d (DaoliKernelExport.iterMap _ f.apply (dnOfNat n) x)
                      (DaoliKernelExport.iterMap _ f.apply (dnOfNat n) y)) (dS.d x y) at hK
    rw [iterMap_toKernel, iterMap_toKernel] at hK
    exact hK,
   fun hBec _ M _ dS f hf n x y => by
    have hB := hBec (dS := qdToLean dS) (f := amToLean f)
      (fun a b => by cases dS; exact hf a b) (natOfDn n) x y
    cases dS with
    | mk d _ _ =>
      change DaoliKernelExport.OS_le V M
        (d (Becoming.Viability.iterMap (DaoliKernelExport.AM_apply _ _ f) (natOfDn n) x)
           (Becoming.Viability.iterMap (DaoliKernelExport.AM_apply _ _ f) (natOfDn n) y))
        (d x y) at hB
      rw [← iterMap_ofKernel, ← iterMap_ofKernel] at hB
      exact hB⟩

-- (20n) OrderedScale.iterMap_mono
def OrderedScale_iterMap_mono_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V) (g : V → V),
    (∀ a b : V, DaoliKernelExport.OS_le.{u} V M a b → DaoliKernelExport.OS_le.{u} V M (g a) (g b)) →
    ∀ (n : DNat) (x y : V),
      DaoliKernelExport.OS_le.{u} V M x y →
      DaoliKernelExport.OS_le.{u} V M
        (DaoliKernelExport.iterMap.{u} V g n x)
        (DaoliKernelExport.iterMap.{u} V g n y)

def OrderedScale_iterMap_mono_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Viability.OrderedScale V) {g : V → V},
    (∀ {a b : V}, M.le a b → M.le (g a) (g b)) →
    ∀ (n : Nat) {x y : V}, M.le x y →
      M.le (Becoming.Viability.iterMap g n x) (Becoming.Viability.iterMap g n y)

theorem OrderedScale_iterMap_mono_wen_witness : OrderedScale_iterMap_mono_wen_stmt.{u} :=
  DaoliKernelExport.OrderedScale.iterMap_mono.{u}

theorem OrderedScale_iterMap_mono_becoming_witness : OrderedScale_iterMap_mono_becoming_stmt.{u} :=
  fun {_} M {_} hM n {_ _} h => Becoming.Viability.OrderedScale.iterMap_mono M hM n h

theorem OrderedScale_iterMap_mono_equiv :
    OrderedScale_iterMap_mono_wen_stmt.{u} ↔ OrderedScale_iterMap_mono_becoming_stmt.{u} :=
  ⟨fun hWen {_} M {g} hM n {x y} h => by
    have hK := hWen _ (scaleToWen M) g (fun _ _ hab => hM hab) (dnOfNat n) x y h
    rw [iterMap_toKernel, iterMap_toKernel] at hK
    exact hK,
   fun hBec _ M g hM n x y h => by
    have hB := hBec (scaleToLean M) (fun {_ _} hab => hM _ _ hab) (natOfDn n) h
    change DaoliKernelExport.OS_le _ M
      (Becoming.Viability.iterMap g (natOfDn n) x)
      (Becoming.Viability.iterMap g (natOfDn n) y) at hB
    rw [← iterMap_ofKernel, ← iterMap_ofKernel] at hB
    exact hB⟩

-- (20o) OrderedScale.iterMap_le_of_absorb
def OrderedScale_iterMap_le_of_absorb_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V) (g : V → V) (Δ : V),
    (∀ a : V, DaoliKernelExport.OS_le.{u} V M a Δ → DaoliKernelExport.OS_le.{u} V M (g a) Δ) →
    ∀ (n : DNat) (r : V),
      DaoliKernelExport.OS_le.{u} V M r Δ →
      DaoliKernelExport.OS_le.{u} V M (DaoliKernelExport.iterMap.{u} V g n r) Δ

def OrderedScale_iterMap_le_of_absorb_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Viability.OrderedScale V) {g : V → V} {Δ : V},
    (∀ {a : V}, M.le a Δ → M.le (g a) Δ) →
    ∀ (n : Nat) {r : V}, M.le r Δ →
      M.le (Becoming.Viability.iterMap g n r) Δ

theorem OrderedScale_iterMap_le_of_absorb_wen_witness : OrderedScale_iterMap_le_of_absorb_wen_stmt.{u} :=
  DaoliKernelExport.OrderedScale.iterMap_le_of_absorb.{u}

theorem OrderedScale_iterMap_le_of_absorb_becoming_witness : OrderedScale_iterMap_le_of_absorb_becoming_stmt.{u} :=
  fun {_} M {_ _} hA n {_} h => Becoming.Viability.OrderedScale.iterMap_le_of_absorb M hA n h

theorem OrderedScale_iterMap_le_of_absorb_equiv :
    OrderedScale_iterMap_le_of_absorb_wen_stmt.{u} ↔ OrderedScale_iterMap_le_of_absorb_becoming_stmt.{u} :=
  ⟨fun hWen {_} M {g Δ} hA n {r} h => by
    have hK := hWen _ (scaleToWen M) g Δ (fun _ ha => hA ha) (dnOfNat n) r h
    rw [iterMap_toKernel] at hK
    exact hK,
   fun hBec _ M g Δ hA n r h => by
    have hB := hBec (scaleToLean M) (fun {_} ha => hA _ ha) (natOfDn n) h
    change DaoliKernelExport.OS_le _ M (Becoming.Viability.iterMap g (natOfDn n) r) Δ at hB
    rw [← iterMap_ofKernel] at hB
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

-- (26) trace_split (Part2)
def trace_split_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : Part2.DaoliKernelExport.Process.{u, v} S A)
    (m : Part2.DaoliKernelExport.DNat) (s t : S) (w : Part2.DaoliKernelExport.List.{v} A),
    Part2.DaoliKernelExport.Le m (Part2.DaoliKernelExport.length.{v} A w) →
    Part2.DaoliKernelExport.Trace.{u, v} S A P s w t →
    Part2.DaoliKernelExport.Exists.{u + 1} S (fun u0 =>
      Part2.DaoliKernelExport.Exists.{v + 1} (Part2.DaoliKernelExport.List.{v} A) (fun w1 =>
        Part2.DaoliKernelExport.Exists.{v + 1} (Part2.DaoliKernelExport.List.{v} A) (fun w2 =>
          Part2.DaoliKernelExport.DAnd
            (Part2.DaoliKernelExport.DEq.{v + 1} (Part2.DaoliKernelExport.List.{v} A)
              (Part2.DaoliKernelExport.append.{v} A w1 w2) w)
            (Part2.DaoliKernelExport.DAnd
              (Part2.DaoliKernelExport.DEq.{1} Part2.DaoliKernelExport.DNat
                (Part2.DaoliKernelExport.length.{v} A w1) m)
              (Part2.DaoliKernelExport.DAnd
                (Part2.DaoliKernelExport.Trace.{u, v} S A P s w1 u0)
                (Part2.DaoliKernelExport.Trace.{u, v} S A P u0 w2 t))))))

def trace_split_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A}
    (m : Nat) {s t : S} {w : _root_.List A},
    m ≤ w.length →
    Generative.Trace P s w t →
    ∃ u w1 w2, w = w1 ++ w2 ∧ w1.length = m ∧
      Generative.Trace P s w1 u ∧ Generative.Trace P u w2 t

theorem trace_split_wen_witness : trace_split_wen_stmt.{u, v} :=
  Part2.DaoliKernelExport.trace_split.{u, v}

theorem trace_split_becoming_witness : trace_split_becoming_stmt.{u, v} :=
  fun {_ _ _} m {_ _ _} hle tr => Becoming.Viability.trace_split m hle tr

theorem trace_split_equiv :
    trace_split_wen_stmt.{u, v} ↔ trace_split_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ P} m {s t w} hle hTr => by
    have hLeK : Part2.DaoliKernelExport.Le (p2DnOfNat m)
        (Part2.DaoliKernelExport.length.{v} _ (p2ListToKernel w)) := by
      rw [p2Length_toKernel]
      exact p2DnatLe_of_natLe hle
    obtain ⟨u0, hEx1⟩ := hWen _ _ (p2ProcToKernel P) (p2DnOfNat m) s t (p2ListToKernel w)
      hLeK (p2TraceToKernel (fun _ _ _ h => h) hTr)
    obtain ⟨w1K, hEx2⟩ := p2Dexists_iff_exists.mp hEx1
    obtain ⟨w2K, hP⟩ := p2Dexists_iff_exists.mp hEx2
    have hP1 := p2Dand_iff_and.mp hP
    have hP2 := p2Dand_iff_and.mp hP1.2
    have hP3 := p2Dand_iff_and.mp hP2.2
    have hEqW : w = p2ListOfKernel w1K ++ p2ListOfKernel w2K := by
      rw [p2Append_ofKernel, p2Deq_iff_eq.mp hP1.1, p2List_ofKernel_toKernel]
    have hLen1 : (p2ListOfKernel w1K).length = m := by
      rw [p2Length_ofKernel, p2Deq_iff_eq.mp hP2.1, p2Nat_roundtrip]
    exact ⟨u0, p2ListOfKernel w1K, p2ListOfKernel w2K, hEqW, hLen1,
      p2TraceOfKernel (fun _ _ _ h => h) hP3.1, p2TraceOfKernel (fun _ _ _ h => h) hP3.2⟩,
   fun hBec _ _ P m s t w hle hTr => by
    have hLeB : p2NatOfDn m ≤ (p2ListOfKernel w).length := by
      rw [p2Length_ofKernel]
      exact p2NatLe_of_dnatLe hle
    obtain ⟨u0, w1, w2, hEq, hLen, tr1, tr2⟩ :=
      hBec (p2NatOfDn m) hLeB (p2TraceOfKernel (fun _ _ _ h => h) hTr)
    have hApp : Part2.DaoliKernelExport.DEq.{v + 1} (Part2.DaoliKernelExport.List.{v} _)
        (Part2.DaoliKernelExport.append.{v} _ (p2ListToKernel w1) (p2ListToKernel w2)) w := by
      apply p2Deq_iff_eq.mpr
      rw [p2Append_toKernel, ← hEq, p2List_toKernel_ofKernel]
    have hLenK : Part2.DaoliKernelExport.DEq.{1} Part2.DaoliKernelExport.DNat
        (Part2.DaoliKernelExport.length.{v} _ (p2ListToKernel w1)) m := by
      apply p2Deq_iff_eq.mpr
      rw [p2Length_toKernel, hLen, p2Dnat_roundtrip]
    exact Part2.DaoliKernelExport.Exists.mk u0
      (Part2.DaoliKernelExport.Exists.mk (p2ListToKernel w1)
        (Part2.DaoliKernelExport.Exists.mk (p2ListToKernel w2)
          (Part2.DaoliKernelExport.DAnd.conj hApp
            (Part2.DaoliKernelExport.DAnd.conj hLenK
              (Part2.DaoliKernelExport.DAnd.conj (p2TraceToKernel (fun _ _ _ h => h) tr1)
                (p2TraceToKernel (fun _ _ _ h => h) tr2))))))⟩

-- (27) strict_lt_of_lt
def strict_lt_of_lt_wen_stmt : Prop :=
  ∀ (σ : DNat → DNat),
    (∀ k : DNat, DaoliKernelExport.Le (DNat.succ (σ k)) (σ (DNat.succ k))) →
    ∀ a b : DNat, DaoliKernelExport.Le (DNat.succ (σ a)) (σ b) →
    DaoliKernelExport.Le (DNat.succ a) b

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
  ⟨fun hWen {σ} hS {a b} hLt => by
    have hS' : ∀ k : DNat, DaoliKernelExport.Le (DNat.succ (dnOfNat (σ (natOfDn k))))
        (dnOfNat (σ (natOfDn (DNat.succ k)))) := fun k => by
      exact dnatLe_of_natLe (hS (natOfDn k))
    have hLt' : DaoliKernelExport.Le (DNat.succ (dnOfNat (σ (natOfDn (dnOfNat a)))))
        (dnOfNat (σ (natOfDn (dnOfNat b)))) := by
      rw [nat_roundtrip, nat_roundtrip]
      exact dnatLe_of_natLe hLt
    have hK := natLe_of_dnatLe (hWen (fun k => dnOfNat (σ (natOfDn k))) hS' (dnOfNat a) (dnOfNat b) hLt')
    rw [nat_roundtrip, nat_roundtrip] at hK
    exact hK,
   fun hBec σ hS a b hLt => by
    have hS' : ∀ k : Nat, natOfDn (σ (dnOfNat k)) < natOfDn (σ (dnOfNat (k + 1))) := fun k =>
      natLe_of_dnatLe (hS (dnOfNat k))
    have hLt' : natOfDn (σ (dnOfNat (natOfDn a))) < natOfDn (σ (dnOfNat (natOfDn b))) := by
      rw [dnat_roundtrip, dnat_roundtrip]
      exact natLe_of_dnatLe hLt
    have hB := dnatLe_of_natLe (hBec hS' hLt')
    rw [dnat_roundtrip, dnat_roundtrip] at hB
    exact hB⟩

-- (28) block_of_strict
def block_of_strict_wen_stmt : Prop :=
  ∀ (σ : DNat → DNat),
    (∀ k : DNat, DaoliKernelExport.Le (DNat.succ (σ k)) (σ (DNat.succ k))) →
    ∀ t : DNat, DaoliKernelExport.Le (σ DNat.zero) t →
    DaoliKernelExport.Exists.{1} DNat (fun k =>
      DAnd (DaoliKernelExport.Le (σ k) t) (DaoliKernelExport.Le (DNat.succ t) (σ (DNat.succ k))))

def block_of_strict_becoming_stmt : Prop :=
  ∀ {σ : Nat → Nat},
    (∀ k, σ k < σ (k + 1)) →
    ∀ {t : Nat}, σ 0 ≤ t → ∃ k, σ k ≤ t ∧ t < σ (k + 1)

theorem block_of_strict_wen_witness : block_of_strict_wen_stmt :=
  DaoliKernelExport.block_of_strict

theorem block_of_strict_becoming_witness : block_of_strict_becoming_stmt :=
  fun {_} hS {_} ht => Becoming.Viability.block_of_strict hS ht

theorem block_of_strict_equiv :
    block_of_strict_wen_stmt ↔ block_of_strict_becoming_stmt :=
  ⟨fun hWen {σ} hS {t} h0 => by
    have hK := hWen (fun k => dnOfNat (σ (natOfDn k)))
      (fun k => dnatLe_of_natLe (hS (natOfDn k))) (dnOfNat t) (dnatLe_of_natLe h0)
    match hK with
    | ⟨k, hP⟩ =>
      have hP1 := dand_iff_and.mp hP
      have hLo := natLe_of_dnatLe hP1.1
      have hHi := natLe_of_dnatLe hP1.2
      rw [nat_roundtrip] at hLo hHi
      exact ⟨natOfDn k, hLo, hHi⟩,
   fun hBec σ hS t h0 => by
    have hB := hBec (σ := fun k => natOfDn (σ (dnOfNat k)))
      (fun k => natLe_of_dnatLe (hS (dnOfNat k))) (natLe_of_dnatLe h0)
    obtain ⟨k, hLo, hHi⟩ := hB
    have hLo' := dnatLe_of_natLe hLo
    have hHi' := dnatLe_of_natLe hHi
    rw [dnat_roundtrip, dnat_roundtrip] at hLo' hHi'
    exact DaoliKernelExport.Exists.mk (dnOfNat k) (DAnd.conj hLo' hHi')⟩

-- (29) ScaleTube.toViabilityInvariant (Part2)
def ScaleTube_toViabilityInvariant_wen_stmt : Prop :=
  ∀ (V : Type u) (M : Part2.DaoliKernelExport.OrderedScale.{u} V) (S : Type v)
    (T : Part2.DaoliKernelExport.ScaleTube.{u, v} V M S),
    Part2.DaoliKernelExport.Invariant.{v, 0} S Part2.DaoliKernelExport.Unit
      (Part2.DaoliKernelExport.detProcess.{v} S (Part2.DaoliKernelExport.ST_step.{u, v} V M S T))
      (Part2.DaoliKernelExport.ScaleTube.tubeSet.{u, v} V M S T)

def ScaleTube_toViabilityInvariant_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Viability.OrderedScale V} {S : Type v}
    (T : Becoming.Viability.ScaleTube M S),
    Becoming.Generative.Invariant (Becoming.Generative.detProcess T.step) T.tubeSet

theorem ScaleTube_toViabilityInvariant_wen_witness :
    ScaleTube_toViabilityInvariant_wen_stmt.{u, v} :=
  Part2.DaoliKernelExport.ScaleTube.toViabilityInvariant.{u, v}

theorem ScaleTube_toViabilityInvariant_becoming_witness :
    ScaleTube_toViabilityInvariant_becoming_stmt.{u, v} :=
  fun {_ _ _} T => Becoming.Viability.ScaleTube.toViabilityInvariant T

theorem ScaleTube_toViabilityInvariant_equiv :
    ScaleTube_toViabilityInvariant_wen_stmt.{u, v} ↔
      ScaleTube_toViabilityInvariant_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ M _} T s _ t hSt hs => by
    have hStK : Part2.DaoliKernelExport.Process.step.{v, 0} _ Part2.DaoliKernelExport.Unit
        (Part2.DaoliKernelExport.detProcess.{v} _
          (Part2.DaoliKernelExport.ST_step.{u, v} V (p2ScaleToWen M) _ (p2StToWen T)))
        s Part2.DaoliKernelExport.Unit.star t :=
      p2Deq_iff_eq.mpr hSt
    exact hWen V (p2ScaleToWen M) _ (p2StToWen T) s Part2.DaoliKernelExport.Unit.star t hStK hs,
   fun hBec V M _ T s _ t hSt hs =>
    (p2St_tubeSet_iff T t).mpr
      (hBec (p2StToLean T) ((p2Deq_iff_eq.mp hSt).trans (p2St_step_eq T s))
        ((p2St_tubeSet_iff T s).mp hs))⟩

-- (30) ScaleTube.toViabilityCertificate (Part2)
def ScaleTube_toViabilityCertificate_wen_stmt : Prop :=
  ∀ (V : Type u) (M : Part2.DaoliKernelExport.OrderedScale.{u} V) (S : Type v)
    (T : Part2.DaoliKernelExport.ScaleTube.{u, v} V M S),
    Part2.DaoliKernelExport.Certificate.{v, 0} S Part2.DaoliKernelExport.Unit
      (Part2.DaoliKernelExport.detProcess.{v} S (Part2.DaoliKernelExport.ST_step.{u, v} V M S T))
      (Part2.DaoliKernelExport.ST_viable.{u, v} V M S T)
      (Part2.DaoliKernelExport.ScaleTube.tubeSet.{u, v} V M S T)

def ScaleTube_toViabilityCertificate_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Viability.OrderedScale V} {S : Type v}
    (T : Becoming.Viability.ScaleTube M S),
    Becoming.Viability.Certificate (Becoming.Generative.detProcess T.step) T.viable T.tubeSet

theorem ScaleTube_toViabilityCertificate_wen_witness :
    ScaleTube_toViabilityCertificate_wen_stmt.{u, v} :=
  Part2.DaoliKernelExport.ScaleTube.toViabilityCertificate.{u, v}

theorem ScaleTube_toViabilityCertificate_becoming_witness :
    ScaleTube_toViabilityCertificate_becoming_stmt.{u, v} :=
  fun {_ _ _} T => Becoming.Viability.ScaleTube.toViabilityCertificate T

theorem ScaleTube_toViabilityCertificate_equiv :
    ScaleTube_toViabilityCertificate_wen_stmt.{u, v} ↔
      ScaleTube_toViabilityCertificate_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ M _} T =>
    have hC := p2Dand_iff_and.mp (hWen V (p2ScaleToWen M) _ (p2StToWen T))
    ⟨hC.1, fun {s _ t} hSt hs =>
      hC.2 s hs t (Part2.DaoliKernelExport.Exists.mk Part2.DaoliKernelExport.Unit.star
        (p2Deq_iff_eq.mpr hSt))⟩,
   fun hBec V M _ T =>
    have hC := hBec (p2StToLean T)
    Part2.DaoliKernelExport.DAnd.conj
      (fun x hx => (p2St_viable_iff T x).mpr (hC.within x ((p2St_tubeSet_iff T x).mp hx)))
      (fun x hx y hEx =>
        have ⟨_, hSt⟩ := p2Dexists_iff_exists.mp hEx
        (p2St_tubeSet_iff T y).mpr
          (hC.closed ((p2Deq_iff_eq.mp hSt).trans (p2St_step_eq T x))
            ((p2St_tubeSet_iff T x).mp hx)))⟩

-- (31) ScaleTube.certifies_kernel (Part2)
def ScaleTube_certifies_kernel_wen_stmt : Prop :=
  ∀ (V : Type u) (M : Part2.DaoliKernelExport.OrderedScale.{u} V) (S : Type v)
    (T : Part2.DaoliKernelExport.ScaleTube.{u, v} V M S) (s : S),
    Part2.DaoliKernelExport.ScaleTube.tubeSet.{u, v} V M S T s →
    Part2.DaoliKernelExport.Kernel.{v, 0} S Part2.DaoliKernelExport.Unit
      (Part2.DaoliKernelExport.detProcess.{v} S (Part2.DaoliKernelExport.ST_step.{u, v} V M S T))
      (Part2.DaoliKernelExport.ST_viable.{u, v} V M S T) s

def ScaleTube_certifies_kernel_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Viability.OrderedScale V} {S : Type v}
    (T : Becoming.Viability.ScaleTube M S) {s : S},
    T.tubeSet s → Becoming.Viability.Kernel (Becoming.Generative.detProcess T.step) T.viable s

theorem ScaleTube_certifies_kernel_wen_witness :
    ScaleTube_certifies_kernel_wen_stmt.{u, v} :=
  Part2.DaoliKernelExport.ScaleTube.certifies_kernel.{u, v}

theorem ScaleTube_certifies_kernel_becoming_witness :
    ScaleTube_certifies_kernel_becoming_stmt.{u, v} :=
  fun {_ _ _} T {_} hs => Becoming.Viability.ScaleTube.certifies_kernel T hs

theorem ScaleTube_certifies_kernel_equiv :
    ScaleTube_certifies_kernel_wen_stmt.{u, v} ↔
      ScaleTube_certifies_kernel_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ M _} T {s} hs =>
    have hK := hWen V (p2ScaleToWen M) _ (p2StToWen T) s hs
    (p2Gfp_iff_held
      (Part2.DaoliKernelExport.detProcess.{v} _
        (Part2.DaoliKernelExport.ST_step.{u, v} V (p2ScaleToWen M) _ (p2StToWen T)))
      (Becoming.Generative.detProcess T.step)
      (fun x y =>
        ⟨fun ⟨_, h⟩ => ⟨(), p2Deq_iff_eq.mp h⟩,
         fun ⟨_, h⟩ => ⟨Part2.DaoliKernelExport.Unit.star, p2Deq_iff_eq.mpr h⟩⟩)
      T.viable s).mp hK,
   fun hBec V M _ T s hs =>
    have hK := hBec (p2StToLean T) ((p2St_tubeSet_iff T s).mp hs)
    (p2Gfp_iff_held
      (Part2.DaoliKernelExport.detProcess.{v} _ (Part2.DaoliKernelExport.ST_step.{u, v} V M _ T))
      (Becoming.Generative.detProcess (p2StToLean T).step)
      (fun x y =>
        ⟨fun ⟨_, h⟩ => ⟨(), (p2Deq_iff_eq.mp h).trans (p2St_step_eq T x)⟩,
         fun ⟨_, h⟩ => ⟨Part2.DaoliKernelExport.Unit.star, p2Deq_iff_eq.mpr (h.trans (p2St_step_eq T x).symm)⟩⟩)
      (Part2.DaoliKernelExport.ST_viable.{u, v} V M _ T) s).mpr
      (fun t hReach => (p2St_viable_iff T t).mpr (hK t hReach))⟩

-- (32) epochTrace (Part2)
def epochTrace_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : Part2.DaoliKernelExport.Process.{u, v} S A)
    (E : Part2.DaoliKernelExport.DNat → S → Prop),
    (∀ (t : Part2.DaoliKernelExport.DNat) (s : S) (a : A) (u0 : S),
      E t s → Part2.DaoliKernelExport.Process.step.{u, v} S A P s a u0 →
      E (Part2.DaoliKernelExport.DNat.succ t) u0) →
    ∀ (n : Part2.DaoliKernelExport.DNat) (s t : S) (w : Part2.DaoliKernelExport.List.{v} A),
      E n s → Part2.DaoliKernelExport.Trace.{u, v} S A P s w t →
      E (Part2.DaoliKernelExport.dadd n (Part2.DaoliKernelExport.length.{v} A w)) t

def epochTrace_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {P : Generative.Process S A} {E : Nat → S → Prop},
    (∀ {t : Nat} {s : S} {a : A} {u0 : S}, E t s → P.step s a u0 → E (t + 1) u0) →
    ∀ {n : Nat} {s t : S} {w : _root_.List A},
      E n s → Generative.Trace P s w t → E (n + w.length) t

theorem epochTrace_wen_witness : epochTrace_wen_stmt.{u, v} :=
  Part2.DaoliKernelExport.epochTrace.{u, v}

theorem epochTrace_becoming_witness : epochTrace_becoming_stmt.{u, v} :=
  fun {_ _ _ _} hE {_ _ _ _} hEn hTr => Becoming.Viability.epochTrace hE hEn hTr

theorem epochTrace_equiv :
    epochTrace_wen_stmt.{u, v} ↔ epochTrace_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _ P E} estep {n s t w} ep tr => by
    have hK := hWen _ _ (p2ProcToKernel P) (fun k x => E (p2NatOfDn k) x)
      (fun _ _ _ _ h1 h2 => estep h1 h2)
      (p2DnOfNat n) s t (p2ListToKernel w)
      ((p2Nat_roundtrip n).symm ▸ ep)
      (p2TraceToKernel (fun _ _ _ h => h) tr)
    rw [p2NatOfDn_dadd, p2Length_toKernel, p2Nat_roundtrip, p2Nat_roundtrip] at hK
    exact hK,
   fun hBec _ _ P E estep n s t w ep tr => by
    have hB := hBec (P := p2ProcOfKernel P) (E := fun k x => E (p2DnOfNat k) x)
      (fun {_ _ _ _} h1 h2 => estep _ _ _ _ h1 h2)
      ((p2Dnat_roundtrip n).symm ▸ ep)
      (p2TraceOfKernel (fun _ _ _ h => h) tr)
    have hEq : p2DnOfNat (p2NatOfDn n + (p2ListOfKernel w).length) =
        Part2.DaoliKernelExport.dadd n (Part2.DaoliKernelExport.length.{v} _ w) := by
      have hNat : p2NatOfDn (Part2.DaoliKernelExport.dadd n (Part2.DaoliKernelExport.length.{v} _ w)) =
          p2NatOfDn n + (p2ListOfKernel w).length := by
        rw [p2NatOfDn_dadd, p2Length_ofKernel]
      have hDn := congrArg p2DnOfNat hNat.symm
      rw [p2Dnat_roundtrip] at hDn
      exact hDn
    rw [hEq] at hB
    exact hB⟩

-- (33) blockAdvance (Part2)
def blockAdvance_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (Q : Type w) (B : Type z) (V : Type q)
    (P : Part2.DaoliKernelExport.Process.{u, v} S A)
    (R : Part2.DaoliKernelExport.Process.{w, z} Q B)
    (σ : Part2.DaoliKernelExport.DNat → Part2.DaoliKernelExport.DNat)
    (E : Part2.DaoliKernelExport.DNat → S → Prop)
    (F : Part2.DaoliKernelExport.DNat → Q → Prop)
    (near : S → Q → V → Prop) (gain : V → V),
    (∀ i j : Part2.DaoliKernelExport.DNat, Part2.DaoliKernelExport.Le i j →
      Part2.DaoliKernelExport.Le (σ i) (σ j)) →
    (∀ (t : Part2.DaoliKernelExport.DNat) (s : S) (a : A) (u0 : S),
      E t s → Part2.DaoliKernelExport.Process.step.{u, v} S A P s a u0 →
      E (Part2.DaoliKernelExport.DNat.succ t) u0) →
    Part2.DaoliKernelExport.BlockStep.{u, v, w, z, q} S A Q B V P R σ E F near gain →
    ∀ (m j : Part2.DaoliKernelExport.DNat) (s : S) (q : Q) (r : V)
      (wL : Part2.DaoliKernelExport.List.{v} A) (t : S),
      E (σ j) s → F j q → near s q r →
      Part2.DaoliKernelExport.Le
        (Part2.DaoliKernelExport.sub (σ (Part2.DaoliKernelExport.dadd j m)) (σ j))
        (Part2.DaoliKernelExport.length.{v} A wL) →
      Part2.DaoliKernelExport.Trace.{u, v} S A P s wL t →
      Part2.DaoliKernelExport.Exists.{u + 1} S (fun u0 =>
        Part2.DaoliKernelExport.Exists.{v + 1} (Part2.DaoliKernelExport.List.{v} A) (fun wr =>
          Part2.DaoliKernelExport.Exists.{z + 1} (Part2.DaoliKernelExport.List.{z} B) (fun bs =>
            Part2.DaoliKernelExport.Exists.{w + 1} Q (fun q' =>
              Part2.DaoliKernelExport.DAnd
                (Part2.DaoliKernelExport.DEq.{1} Part2.DaoliKernelExport.DNat
                  (Part2.DaoliKernelExport.dadd (Part2.DaoliKernelExport.length.{v} A wr)
                    (Part2.DaoliKernelExport.sub (σ (Part2.DaoliKernelExport.dadd j m)) (σ j)))
                  (Part2.DaoliKernelExport.length.{v} A wL))
                (Part2.DaoliKernelExport.DAnd
                  (Part2.DaoliKernelExport.DEq.{1} Part2.DaoliKernelExport.DNat
                    (Part2.DaoliKernelExport.length.{z} B bs) m)
                  (Part2.DaoliKernelExport.DAnd
                    (Part2.DaoliKernelExport.Trace.{w, z} Q B R q bs q')
                    (Part2.DaoliKernelExport.DAnd
                      (Part2.DaoliKernelExport.Trace.{u, v} S A P u0 wr t)
                      (Part2.DaoliKernelExport.DAnd
                        (E (σ (Part2.DaoliKernelExport.dadd j m)) u0)
                        (Part2.DaoliKernelExport.DAnd
                          (F (Part2.DaoliKernelExport.dadd j m) q')
                          (near u0 q' (Part2.DaoliKernelExport.iterMap.{q} V gain m r)))))))))))

def blockAdvance_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {Q : Type w} {B : Type z} {V : Type q}
    {P : Generative.Process S A} {R : Generative.Process Q B}
    {σ : Nat → Nat} {E : Nat → S → Prop} {F : Nat → Q → Prop}
    {near : S → Q → V → Prop} {gain : V → V},
    (∀ {i j : Nat}, i ≤ j → σ i ≤ σ j) →
    (∀ {t : Nat} {s : S} {a : A} {u0 : S}, E t s → P.step s a u0 → E (t + 1) u0) →
    Becoming.Viability.BlockStep P R σ E F near gain →
    ∀ (m j : Nat) {s : S} {q : Q} {r : V} {wL : _root_.List A} {t : S},
      E (σ j) s → F j q → near s q r →
      σ (j + m) - σ j ≤ wL.length → Generative.Trace P s wL t →
      ∃ u0 wr bs q',
        wr.length + (σ (j + m) - σ j) = wL.length ∧
        bs.length = m ∧ Generative.Trace R q bs q' ∧ Generative.Trace P u0 wr t ∧
        E (σ (j + m)) u0 ∧ F (j + m) q' ∧
        near u0 q' (Becoming.Viability.iterMap gain m r)

theorem blockAdvance_wen_witness : blockAdvance_wen_stmt.{u, v, w, z, q} :=
  Part2.DaoliKernelExport.blockAdvance.{u, v, w, z, q}

theorem blockAdvance_becoming_witness : blockAdvance_becoming_stmt.{u, v, w, z, q} :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _} hM hE hB m j {_ _ _ _ _} he hf hn hlen htr =>
    Becoming.Viability.blockAdvance hM hE hB m j he hf hn hlen htr

theorem blockAdvance_equiv :
    blockAdvance_wen_stmt.{u, v, w, z, q} ↔ blockAdvance_becoming_stmt.{u, v, w, z, q} :=
  ⟨fun hWen {_ _ _ _ _ P R σ E F near gain} hMono hEstep hBlock m j {s q r wL t} he hf hn hlen htr => by
    have hMonoK : ∀ i j : Part2.DaoliKernelExport.DNat, Part2.DaoliKernelExport.Le i j →
        Part2.DaoliKernelExport.Le (p2DnOfNat (σ (p2NatOfDn i))) (p2DnOfNat (σ (p2NatOfDn j))) :=
      fun _ _ h => p2DnatLe_of_natLe (hMono (p2NatLe_of_dnatLe h))
    have hLenK : Part2.DaoliKernelExport.Le
        (Part2.DaoliKernelExport.sub
          (p2DnOfNat (σ (p2NatOfDn (Part2.DaoliKernelExport.dadd (p2DnOfNat j) (p2DnOfNat m)))))
          (p2DnOfNat (σ (p2NatOfDn (p2DnOfNat j)))))
        (Part2.DaoliKernelExport.length.{v} _ (p2ListToKernel wL)) := by
      rw [p2Length_toKernel]
      apply p2DnatLe_of_natLe
      rw [p2NatOfDn_sub, p2NatOfDn_dadd, p2Nat_roundtrip, p2Nat_roundtrip, p2Nat_roundtrip, p2Nat_roundtrip]
      exact hlen
    have heK : E (p2NatOfDn (p2DnOfNat (σ (p2NatOfDn (p2DnOfNat j))))) s := by
      rw [p2Nat_roundtrip, p2Nat_roundtrip]; exact he
    have hfK : F (p2NatOfDn (p2DnOfNat j)) q := by
      rw [p2Nat_roundtrip]; exact hf
    obtain ⟨u0, hEx1⟩ := hWen _ _ _ _ _ (p2ProcToKernel P) (p2ProcToKernel R)
      (fun k => p2DnOfNat (σ (p2NatOfDn k)))
      (fun k x => E (p2NatOfDn k) x) (fun k x => F (p2NatOfDn k) x) near gain
      hMonoK (fun _ _ _ _ h1 h2 => hEstep h1 h2) (p2BlockStep_toKernel hBlock)
      (p2DnOfNat m) (p2DnOfNat j) s q r (p2ListToKernel wL) t heK hfK hn hLenK
      (p2TraceToKernel (fun _ _ _ h => h) htr)
    obtain ⟨wrK, hEx2⟩ := p2Dexists_iff_exists.mp hEx1
    obtain ⟨bsK, hEx3⟩ := p2Dexists_iff_exists.mp hEx2
    obtain ⟨q', hP⟩ := p2Dexists_iff_exists.mp hEx3
    have h1 := p2Dand_iff_and.mp hP
    have h2 := p2Dand_iff_and.mp h1.2
    have h3 := p2Dand_iff_and.mp h2.2
    have h4 := p2Dand_iff_and.mp h3.2
    have h5 := p2Dand_iff_and.mp h4.2
    have h6 := p2Dand_iff_and.mp h5.2
    have hWrEq : (p2ListOfKernel wrK).length + (σ (j + m) - σ j) = wL.length := by
      have hNat := congrArg p2NatOfDn (p2Deq_iff_eq.mp h1.1)
      rw [p2NatOfDn_dadd, p2NatOfDn_sub, p2NatOfDn_dadd, p2Length_toKernel,
          p2Nat_roundtrip, p2Nat_roundtrip, p2Nat_roundtrip, p2Nat_roundtrip,
          p2Nat_roundtrip] at hNat
      rw [p2Length_ofKernel]
      exact hNat
    have hBsLen : (p2ListOfKernel bsK).length = m := by
      rw [p2Length_ofKernel, p2Deq_iff_eq.mp h2.1, p2Nat_roundtrip]
    have hEu0 : E (σ (j + m)) u0 := by
      have hE' := h5.1
      rw [p2NatOfDn_dadd, p2Nat_roundtrip, p2Nat_roundtrip, p2Nat_roundtrip] at hE'
      exact hE'
    have hFq' : F (j + m) q' := by
      have hF' := h6.1
      rw [p2NatOfDn_dadd, p2Nat_roundtrip, p2Nat_roundtrip] at hF'
      exact hF'
    have hNear' : near u0 q' (Becoming.Viability.iterMap gain m r) := by
      rw [← p2IterMap_toKernel gain m r]
      exact h6.2
    exact ⟨u0, p2ListOfKernel wrK, p2ListOfKernel bsK, q', hWrEq, hBsLen,
      p2TraceOfKernel (fun _ _ _ h => h) h3.1, p2TraceOfKernel (fun _ _ _ h => h) h4.1,
      hEu0, hFq', hNear'⟩,
   fun hBec _ _ _ _ _ P R σ E F near gain hMono hEstep hBlock m j s q r wL t he hf hn hlen htr => by
    have hMonoB : ∀ {i j : Nat}, i ≤ j →
        p2NatOfDn (σ (p2DnOfNat i)) ≤ p2NatOfDn (σ (p2DnOfNat j)) :=
      fun h => p2NatLe_of_dnatLe (hMono _ _ (p2DnatLe_of_natLe h))
    have hLenB : p2NatOfDn (σ (p2DnOfNat (p2NatOfDn j + p2NatOfDn m))) -
        p2NatOfDn (σ (p2DnOfNat (p2NatOfDn j))) ≤ (p2ListOfKernel wL).length := by
      rw [p2Length_ofKernel]
      have hEqAdd : p2DnOfNat (p2NatOfDn j + p2NatOfDn m) = Part2.DaoliKernelExport.dadd j m := by
        have hDn := congrArg p2DnOfNat (p2NatOfDn_dadd j m).symm
        rw [p2Dnat_roundtrip] at hDn
        exact hDn
      rw [hEqAdd, p2Dnat_roundtrip, ← p2NatOfDn_sub]
      exact p2NatLe_of_dnatLe hlen
    have heB : E (p2DnOfNat (p2NatOfDn (σ (p2DnOfNat (p2NatOfDn j))))) s := by
      rw [p2Dnat_roundtrip, p2Dnat_roundtrip]; exact he
    have hfB : F (p2DnOfNat (p2NatOfDn j)) q := by
      rw [p2Dnat_roundtrip]; exact hf
    obtain ⟨u0, wr, bs, q', hWrEq, hBsLen, hTrR, hTrP, hEu0, hFq', hNear'⟩ :=
      hBec (P := p2ProcOfKernel P) (R := p2ProcOfKernel R) hMonoB
        (fun {_ _ _ _} h1 h2 => hEstep _ _ _ _ h1 h2) (p2BlockStep_ofKernel hBlock)
        (p2NatOfDn m) (p2NatOfDn j) heB hfB hn hLenB (p2TraceOfKernel (fun _ _ _ h => h) htr)
    have hEqAdd : p2DnOfNat (p2NatOfDn j + p2NatOfDn m) = Part2.DaoliKernelExport.dadd j m := by
      have hDn := congrArg p2DnOfNat (p2NatOfDn_dadd j m).symm
      rw [p2Dnat_roundtrip] at hDn
      exact hDn
    have hWrK : Part2.DaoliKernelExport.DEq.{1} Part2.DaoliKernelExport.DNat
        (Part2.DaoliKernelExport.dadd (Part2.DaoliKernelExport.length.{v} _ (p2ListToKernel wr))
          (Part2.DaoliKernelExport.sub (σ (Part2.DaoliKernelExport.dadd j m)) (σ j)))
        (Part2.DaoliKernelExport.length.{v} _ wL) := by
      apply p2Deq_iff_eq.mpr
      have hNat : p2NatOfDn (Part2.DaoliKernelExport.dadd
          (Part2.DaoliKernelExport.length.{v} _ (p2ListToKernel wr))
          (Part2.DaoliKernelExport.sub (σ (Part2.DaoliKernelExport.dadd j m)) (σ j))) =
          p2NatOfDn (Part2.DaoliKernelExport.length.{v} _ wL) := by
        rw [p2NatOfDn_dadd, p2Length_toKernel, p2Nat_roundtrip, p2NatOfDn_sub, ← p2Length_ofKernel,
            ← hEqAdd, p2Dnat_roundtrip]
        exact hWrEq
      have hDn := congrArg p2DnOfNat hNat
      rw [p2Dnat_roundtrip, p2Dnat_roundtrip] at hDn
      exact hDn
    have hBsK : Part2.DaoliKernelExport.DEq.{1} Part2.DaoliKernelExport.DNat
        (Part2.DaoliKernelExport.length.{z} _ (p2ListToKernel bs)) m := by
      apply p2Deq_iff_eq.mpr
      rw [p2Length_toKernel, hBsLen, p2Dnat_roundtrip]
    have hEu0K : E (σ (Part2.DaoliKernelExport.dadd j m)) u0 := by
      rw [← hEqAdd, ← p2Dnat_roundtrip (σ _)]
      exact hEu0
    have hFqK : F (Part2.DaoliKernelExport.dadd j m) q' := by
      rw [← hEqAdd]
      exact hFq'
    have hNearK : near u0 q' (Part2.DaoliKernelExport.iterMap.{q} V gain m r) := by
      rw [p2IterMap_ofKernel]
      exact hNear'
    exact Part2.DaoliKernelExport.Exists.mk u0
      (Part2.DaoliKernelExport.Exists.mk (p2ListToKernel wr)
        (Part2.DaoliKernelExport.Exists.mk (p2ListToKernel bs)
          (Part2.DaoliKernelExport.Exists.mk q'
            (Part2.DaoliKernelExport.DAnd.conj hWrK
              (Part2.DaoliKernelExport.DAnd.conj hBsK
                (Part2.DaoliKernelExport.DAnd.conj (p2TraceToKernel (fun _ _ _ h => h) hTrR)
                  (Part2.DaoliKernelExport.DAnd.conj (p2TraceToKernel (fun _ _ _ h => h) hTrP)
                    (Part2.DaoliKernelExport.DAnd.conj hEu0K
                      (Part2.DaoliKernelExport.DAnd.conj hFqK hNearK)))))))))⟩

-- (34) blockTraceBound (Part2)
def blockTraceBound_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (Q : Type w) (B : Type z) (V : Type q)
    (P : Part2.DaoliKernelExport.Process.{u, v} S A)
    (R : Part2.DaoliKernelExport.Process.{w, z} Q B)
    (σ : Part2.DaoliKernelExport.DNat → Part2.DaoliKernelExport.DNat)
    (E : Part2.DaoliKernelExport.DNat → S → Prop)
    (F : Part2.DaoliKernelExport.DNat → Q → Prop)
    (near : S → Q → V → Prop) (gain : V → V) (after : S → Q → V → Prop),
    (∀ i j : Part2.DaoliKernelExport.DNat, Part2.DaoliKernelExport.Le i j →
      Part2.DaoliKernelExport.Le (σ i) (σ j)) →
    (∀ n : Part2.DaoliKernelExport.DNat, Part2.DaoliKernelExport.Exists.{1} Part2.DaoliKernelExport.DNat
      (fun k => Part2.DaoliKernelExport.DAnd
        (Part2.DaoliKernelExport.Le (σ k) (Part2.DaoliKernelExport.dadd (σ Part2.DaoliKernelExport.DNat.zero) n))
        (Part2.DaoliKernelExport.Le (Part2.DaoliKernelExport.DNat.succ
          (Part2.DaoliKernelExport.dadd (σ Part2.DaoliKernelExport.DNat.zero) n))
          (σ (Part2.DaoliKernelExport.DNat.succ k))))) →
    (∀ (t : Part2.DaoliKernelExport.DNat) (s : S) (a : A) (u0 : S),
      E t s → Part2.DaoliKernelExport.Process.step.{u, v} S A P s a u0 →
      E (Part2.DaoliKernelExport.DNat.succ t) u0) →
    Part2.DaoliKernelExport.BlockStep.{u, v, w, z, q} S A Q B V P R σ E F near gain →
    (∀ (k : Part2.DaoliKernelExport.DNat) (s : S) (q : Q) (r : V)
       (wL : Part2.DaoliKernelExport.List.{v} A) (u0 : S),
      E (σ k) s → F k q → near s q r →
      Part2.DaoliKernelExport.Le (Part2.DaoliKernelExport.DNat.succ (Part2.DaoliKernelExport.length.{v} A wL))
        (Part2.DaoliKernelExport.sub (σ (Part2.DaoliKernelExport.DNat.succ k)) (σ k)) →
      Part2.DaoliKernelExport.Trace.{u, v} S A P s wL u0 → after u0 q r) →
    ∀ (s0 t : S) (q0 : Q) (r0 : V) (wL : Part2.DaoliKernelExport.List.{v} A),
      E (σ Part2.DaoliKernelExport.DNat.zero) s0 → F Part2.DaoliKernelExport.DNat.zero q0 →
      near s0 q0 r0 → Part2.DaoliKernelExport.Trace.{u, v} S A P s0 wL t →
      Part2.DaoliKernelExport.Exists.{1} Part2.DaoliKernelExport.DNat (fun k =>
        Part2.DaoliKernelExport.Exists.{w + 1} Q (fun q =>
          Part2.DaoliKernelExport.Exists.{z + 1} (Part2.DaoliKernelExport.List.{z} B) (fun bs =>
            Part2.DaoliKernelExport.DAnd
              (Part2.DaoliKernelExport.DEq.{1} Part2.DaoliKernelExport.DNat
                (Part2.DaoliKernelExport.length.{z} B bs) k)
              (Part2.DaoliKernelExport.DAnd
                (Part2.DaoliKernelExport.Le (σ k)
                  (Part2.DaoliKernelExport.dadd (σ Part2.DaoliKernelExport.DNat.zero)
                    (Part2.DaoliKernelExport.length.{v} A wL)))
                (Part2.DaoliKernelExport.DAnd
                  (Part2.DaoliKernelExport.Le (Part2.DaoliKernelExport.DNat.succ
                    (Part2.DaoliKernelExport.dadd (σ Part2.DaoliKernelExport.DNat.zero)
                      (Part2.DaoliKernelExport.length.{v} A wL)))
                    (σ (Part2.DaoliKernelExport.DNat.succ k)))
                  (Part2.DaoliKernelExport.DAnd (F k q)
                    (Part2.DaoliKernelExport.DAnd
                      (Part2.DaoliKernelExport.Trace.{w, z} Q B R q0 bs q)
                      (after t q (Part2.DaoliKernelExport.iterMap.{q} V gain k r0)))))))))

def blockTraceBound_becoming_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {Q : Type w} {B : Type z} {V : Type q}
    {P : Generative.Process S A} {R : Generative.Process Q B}
    {σ : Nat → Nat} {E : Nat → S → Prop} {F : Nat → Q → Prop}
    {near : S → Q → V → Prop} {gain : V → V},
    (∀ {i j : Nat}, i ≤ j → σ i ≤ σ j) →
    (∀ n : Nat, ∃ k : Nat, σ k ≤ σ 0 + n ∧ σ 0 + n < σ (k + 1)) →
    (∀ {t : Nat} {s : S} {a : A} {u0 : S}, E t s → P.step s a u0 → E (t + 1) u0) →
    Becoming.Viability.BlockStep P R σ E F near gain →
    ∀ {after : S → Q → V → Prop},
    (∀ k s q r wL u0, E (σ k) s → F k q → near s q r →
      wL.length < σ (k + 1) - σ k → Generative.Trace P s wL u0 → after u0 q r) →
    ∀ {s0 t : S} {q0 : Q} {r0 : V} {wL : _root_.List A},
      E (σ 0) s0 → F 0 q0 → near s0 q0 r0 → Generative.Trace P s0 wL t →
      ∃ (k : Nat) (q : Q) (bs : _root_.List B), bs.length = k ∧
        σ k ≤ σ 0 + wL.length ∧ σ 0 + wL.length < σ (k + 1) ∧
        F k q ∧ Generative.Trace R q0 bs q ∧ after t q (Becoming.Viability.iterMap gain k r0)

theorem blockTraceBound_wen_witness : blockTraceBound_wen_stmt.{u, v, w, z, q} :=
  Part2.DaoliKernelExport.blockTraceBound.{u, v, w, z, q}

theorem blockTraceBound_becoming_witness : blockTraceBound_becoming_stmt.{u, v, w, z, q} :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _} hM hC hE hB {_} hExc {_ _ _ _ _} he hf hn htr =>
    Becoming.Viability.blockTraceBound hM hC hE hB hExc he hf hn htr

theorem blockTraceBound_equiv :
    blockTraceBound_wen_stmt.{u, v, w, z, q} ↔ blockTraceBound_becoming_stmt.{u, v, w, z, q} :=
  ⟨fun hWen {_ _ _ _ _ P R σ E F near gain} hMono hCover hEstep hBlock {after} hExc
      {s0 t q0 r0 wL} he hf hn htr => by
    have hMonoK : ∀ i j : Part2.DaoliKernelExport.DNat, Part2.DaoliKernelExport.Le i j →
        Part2.DaoliKernelExport.Le (p2DnOfNat (σ (p2NatOfDn i))) (p2DnOfNat (σ (p2NatOfDn j))) :=
      fun _ _ h => p2DnatLe_of_natLe (hMono (p2NatLe_of_dnatLe h))
    have hCoverK : ∀ n : Part2.DaoliKernelExport.DNat,
        Part2.DaoliKernelExport.Exists.{1} Part2.DaoliKernelExport.DNat (fun k =>
          Part2.DaoliKernelExport.DAnd
            (Part2.DaoliKernelExport.Le (p2DnOfNat (σ (p2NatOfDn k)))
              (Part2.DaoliKernelExport.dadd (p2DnOfNat (σ (p2NatOfDn Part2.DaoliKernelExport.DNat.zero))) n))
            (Part2.DaoliKernelExport.Le (Part2.DaoliKernelExport.DNat.succ
              (Part2.DaoliKernelExport.dadd (p2DnOfNat (σ (p2NatOfDn Part2.DaoliKernelExport.DNat.zero))) n))
              (p2DnOfNat (σ (p2NatOfDn (Part2.DaoliKernelExport.DNat.succ k)))))) := fun n => by
      obtain ⟨k, hLo, hHi⟩ := hCover (p2NatOfDn n)
      have hLoK : Part2.DaoliKernelExport.Le (p2DnOfNat (σ (p2NatOfDn (p2DnOfNat k))))
          (Part2.DaoliKernelExport.dadd (p2DnOfNat (σ 0)) n) := by
        rw [p2Nat_roundtrip]
        have hDn := p2DnatLe_of_natLe hLo
        have hEqAdd : p2DnOfNat (σ 0 + p2NatOfDn n) =
            Part2.DaoliKernelExport.dadd (p2DnOfNat (σ 0)) n := by
          have h := congrArg p2DnOfNat (p2NatOfDn_dadd (p2DnOfNat (σ 0)) n).symm
          rw [p2Nat_roundtrip, p2Dnat_roundtrip] at h
          exact h
        rw [← hEqAdd]
        exact hDn
      have hHiK : Part2.DaoliKernelExport.Le (Part2.DaoliKernelExport.DNat.succ
          (Part2.DaoliKernelExport.dadd (p2DnOfNat (σ 0)) n))
          (p2DnOfNat (σ (p2NatOfDn (Part2.DaoliKernelExport.DNat.succ (p2DnOfNat k))))) := by
        change Part2.DaoliKernelExport.Le _ (p2DnOfNat (σ (p2NatOfDn (p2DnOfNat k) + 1)))
        rw [p2Nat_roundtrip]
        have hDn := p2DnatLe_of_natLe hHi
        have hEqAdd : p2DnOfNat (σ 0 + p2NatOfDn n) =
            Part2.DaoliKernelExport.dadd (p2DnOfNat (σ 0)) n := by
          have h := congrArg p2DnOfNat (p2NatOfDn_dadd (p2DnOfNat (σ 0)) n).symm
          rw [p2Nat_roundtrip, p2Dnat_roundtrip] at h
          exact h
        rw [← hEqAdd]
        exact hDn
      exact Part2.DaoliKernelExport.Exists.mk (p2DnOfNat k) (Part2.DaoliKernelExport.DAnd.conj hLoK hHiK)
    have hExcK : ∀ (k : Part2.DaoliKernelExport.DNat) (s : S) (q : Q) (r : V)
        (wB : Part2.DaoliKernelExport.List.{v} A) (u0 : S),
        E (p2NatOfDn (p2DnOfNat (σ (p2NatOfDn k)))) s → F (p2NatOfDn k) q → near s q r →
        Part2.DaoliKernelExport.Le (Part2.DaoliKernelExport.DNat.succ (Part2.DaoliKernelExport.length.{v} A wB))
          (Part2.DaoliKernelExport.sub (p2DnOfNat (σ (p2NatOfDn (Part2.DaoliKernelExport.DNat.succ k))))
            (p2DnOfNat (σ (p2NatOfDn k)))) →
        Part2.DaoliKernelExport.Trace.{u, v} S A (p2ProcToKernel P) s wB u0 → after u0 q r :=
      fun k s q r wB u0 hE hF hN hLt hTrB => by
        have hLtB : (p2ListOfKernel wB).length < σ (p2NatOfDn k + 1) - σ (p2NatOfDn k) := by
          have hNat := p2NatLe_of_dnatLe hLt
          rw [p2NatOfDn_sub, p2Nat_roundtrip, p2Nat_roundtrip] at hNat
          rw [p2Length_ofKernel]
          exact hNat
        exact hExc (p2NatOfDn k) s q r (p2ListOfKernel wB) u0 (p2Nat_roundtrip _ ▸ hE) hF hN hLtB
          (p2TraceOfKernel (fun _ _ _ h => h) hTrB)
    obtain ⟨kK, hEx1⟩ := hWen _ _ _ _ _ (p2ProcToKernel P) (p2ProcToKernel R)
      (fun k => p2DnOfNat (σ (p2NatOfDn k)))
      (fun k x => E (p2NatOfDn k) x) (fun k x => F (p2NatOfDn k) x) near gain after
      hMonoK hCoverK (fun _ _ _ _ h1 h2 => hEstep h1 h2) (p2BlockStep_toKernel hBlock) hExcK
      s0 t q0 r0 (p2ListToKernel wL) (p2Nat_roundtrip _ ▸ he) hf hn (p2TraceToKernel (fun _ _ _ h => h) htr)
    obtain ⟨q, hEx2⟩ := p2Dexists_iff_exists.mp hEx1
    obtain ⟨bsK, hP⟩ := p2Dexists_iff_exists.mp hEx2
    have h1 := p2Dand_iff_and.mp hP
    have h2 := p2Dand_iff_and.mp h1.2
    have h3 := p2Dand_iff_and.mp h2.2
    have h4 := p2Dand_iff_and.mp h3.2
    have h5 := p2Dand_iff_and.mp h4.2
    have hBsLen : (p2ListOfKernel bsK).length = p2NatOfDn kK := by
      rw [p2Length_ofKernel, p2Deq_iff_eq.mp h1.1]
    have hLoB : σ (p2NatOfDn kK) ≤ σ 0 + wL.length := by
      have hNat := p2NatLe_of_dnatLe h2.1
      rw [p2NatOfDn_dadd, p2Length_toKernel, p2Nat_roundtrip, p2Nat_roundtrip, p2Nat_roundtrip] at hNat
      exact hNat
    have hHiB : σ 0 + wL.length < σ (p2NatOfDn kK + 1) := by
      have hNat := p2NatLe_of_dnatLe h3.1
      rw [p2NatOfDn_dadd, p2Length_toKernel, p2Nat_roundtrip, p2Nat_roundtrip, p2Nat_roundtrip] at hNat
      exact hNat
    have hAfterB : after t q (Becoming.Viability.iterMap gain (p2NatOfDn kK) r0) := by
      rw [← p2IterMap_ofKernel gain kK r0]
      exact h5.2
    exact ⟨p2NatOfDn kK, q, p2ListOfKernel bsK, hBsLen, hLoB, hHiB, h4.1,
      p2TraceOfKernel (fun _ _ _ h => h) h5.1, hAfterB⟩,
   fun hBec _ _ _ _ _ P R σ E F near gain after hMono hCover hEstep hBlock hExc
       s0 t q0 r0 wL he hf hn htr => by
    have hMonoB : ∀ {i j : Nat}, i ≤ j →
        p2NatOfDn (σ (p2DnOfNat i)) ≤ p2NatOfDn (σ (p2DnOfNat j)) :=
      fun h => p2NatLe_of_dnatLe (hMono _ _ (p2DnatLe_of_natLe h))
    have hCoverB : ∀ n : Nat, ∃ k : Nat,
        p2NatOfDn (σ (p2DnOfNat k)) ≤ p2NatOfDn (σ (p2DnOfNat 0)) + n ∧
        p2NatOfDn (σ (p2DnOfNat 0)) + n < p2NatOfDn (σ (p2DnOfNat (k + 1))) := fun n => by
      obtain ⟨kK, hLo, hHi⟩ := p2Dexists_iff_exists.mp (hCover (p2DnOfNat n))
      have hP := p2Dand_iff_and.mp hLo
      have hLoB := p2NatLe_of_dnatLe hP.1
      have hHiB := p2NatLe_of_dnatLe hP.2
      rw [p2NatOfDn_dadd, p2Nat_roundtrip] at hLoB hHiB
      rw [← p2Dnat_roundtrip kK] at hLoB
      rw [← p2Dnat_roundtrip (Part2.DaoliKernelExport.DNat.succ kK)] at hHiB
      change p2NatOfDn (σ (p2DnOfNat (p2NatOfDn kK))) ≤ _ at hLoB
      change _ < p2NatOfDn (σ (p2DnOfNat (p2NatOfDn kK + 1))) at hHiB
      exact ⟨p2NatOfDn kK, hLoB, hHiB⟩
    have hExcB : ∀ k s q r wB u0,
        E (p2DnOfNat (p2NatOfDn (σ (p2DnOfNat k)))) s → F (p2DnOfNat k) q → near s q r →
        wB.length < p2NatOfDn (σ (p2DnOfNat (k + 1))) - p2NatOfDn (σ (p2DnOfNat k)) →
        Generative.Trace (p2ProcOfKernel P) s wB u0 → after u0 q r :=
      fun k s q r wB u0 hE hF hN hLt hTrB => by
        have hLtK : Part2.DaoliKernelExport.Le
            (Part2.DaoliKernelExport.DNat.succ (Part2.DaoliKernelExport.length.{v} _ (p2ListToKernel wB)))
            (Part2.DaoliKernelExport.sub (σ (Part2.DaoliKernelExport.DNat.succ (p2DnOfNat k))) (σ (p2DnOfNat k))) := by
          rw [p2Length_toKernel]
          have hNat : p2NatOfDn (p2DnOfNat (wB.length + 1)) ≤
              p2NatOfDn (Part2.DaoliKernelExport.sub (σ (Part2.DaoliKernelExport.DNat.succ (p2DnOfNat k)))
                (σ (p2DnOfNat k))) := by
            rw [p2Nat_roundtrip, p2NatOfDn_sub]
            exact hLt
          have hDn := p2DnatLe_of_natLe hNat
          rw [p2Nat_roundtrip, p2Dnat_roundtrip] at hDn
          exact hDn
        exact hExc (p2DnOfNat k) s q r (p2ListToKernel wB) u0 (p2Dnat_roundtrip _ ▸ hE) hF hN hLtK
          (p2TraceToKernel (fun _ _ _ h => h) hTrB)
    obtain ⟨k, q, bs, hBsLen, hLoB, hHiB, hFq, hTrR, hAfterB⟩ :=
      hBec (P := p2ProcOfKernel P) (R := p2ProcOfKernel R) hMonoB hCoverB
        (fun {_ _ _ _} h1 h2 => hEstep _ _ _ _ h1 h2) (p2BlockStep_ofKernel hBlock) hExcB
        (p2Dnat_roundtrip _ ▸ he) hf hn (p2TraceOfKernel (fun _ _ _ h => h) htr)
    have hBsK : Part2.DaoliKernelExport.DEq.{1} Part2.DaoliKernelExport.DNat
        (Part2.DaoliKernelExport.length.{z} _ (p2ListToKernel bs)) (p2DnOfNat k) := by
      apply p2Deq_iff_eq.mpr
      rw [p2Length_toKernel, hBsLen]
    have hLoK : Part2.DaoliKernelExport.Le (σ (p2DnOfNat k))
        (Part2.DaoliKernelExport.dadd (σ Part2.DaoliKernelExport.DNat.zero)
          (Part2.DaoliKernelExport.length.{v} _ wL)) := by
      have hDn := p2DnatLe_of_natLe hLoB
      rw [p2Dnat_roundtrip] at hDn
      have hEqAdd : p2DnOfNat (p2NatOfDn (σ Part2.DaoliKernelExport.DNat.zero) + (p2ListOfKernel wL).length) =
          Part2.DaoliKernelExport.dadd (σ Part2.DaoliKernelExport.DNat.zero) (Part2.DaoliKernelExport.length.{v} _ wL) := by
        have h := congrArg p2DnOfNat (p2NatOfDn_dadd (σ Part2.DaoliKernelExport.DNat.zero)
          (Part2.DaoliKernelExport.length.{v} _ wL)).symm
        rw [p2Length_ofKernel, p2Dnat_roundtrip] at h
        exact h
      rw [← hEqAdd]
      exact hDn
    have hHiK : Part2.DaoliKernelExport.Le (Part2.DaoliKernelExport.DNat.succ
        (Part2.DaoliKernelExport.dadd (σ Part2.DaoliKernelExport.DNat.zero)
          (Part2.DaoliKernelExport.length.{v} _ wL)))
        (σ (Part2.DaoliKernelExport.DNat.succ (p2DnOfNat k))) := by
      have hDn := p2DnatLe_of_natLe hHiB
      rw [p2Dnat_roundtrip] at hDn
      have hEqAdd : p2DnOfNat (p2NatOfDn (σ Part2.DaoliKernelExport.DNat.zero) + (p2ListOfKernel wL).length) =
          Part2.DaoliKernelExport.dadd (σ Part2.DaoliKernelExport.DNat.zero) (Part2.DaoliKernelExport.length.{v} _ wL) := by
        have h := congrArg p2DnOfNat (p2NatOfDn_dadd (σ Part2.DaoliKernelExport.DNat.zero)
          (Part2.DaoliKernelExport.length.{v} _ wL)).symm
        rw [p2Length_ofKernel, p2Dnat_roundtrip] at h
        exact h
      rw [← hEqAdd]
      exact hDn
    have hAfterK : after t q (Part2.DaoliKernelExport.iterMap.{q} V gain (p2DnOfNat k) r0) := by
      rw [p2IterMap_toKernel]
      exact hAfterB
    exact Part2.DaoliKernelExport.Exists.mk (p2DnOfNat k)
      (Part2.DaoliKernelExport.Exists.mk q
        (Part2.DaoliKernelExport.Exists.mk (p2ListToKernel bs)
          (Part2.DaoliKernelExport.DAnd.conj hBsK
            (Part2.DaoliKernelExport.DAnd.conj hLoK
              (Part2.DaoliKernelExport.DAnd.conj hHiK
                (Part2.DaoliKernelExport.DAnd.conj hFq
                  (Part2.DaoliKernelExport.DAnd.conj (p2TraceToKernel (fun _ _ _ h => h) hTrR) hAfterK)))))))⟩

-- ============================================================================
-- 3. Axiom-Freedom Checks (Strict 0-Axiom Verification for BO10)
-- ============================================================================

#print axioms kernel_iff_held_equiv
#print axioms kernel_iff_gfp_equiv
#print axioms kernel_iff_iter_equiv
#print axioms kernel_iff_iter_pred_length_equiv
#print axioms Certificate_kernel_equiv
#print axioms kernel_certificate_equiv
#print axioms kernel_iff_certificate_equiv
#print axioms kernel_largest_equiv
#print axioms kernel_step_iff_equiv
#print axioms Kernel_mono_equiv
#print axioms Kernel_run_equiv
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
#print axioms below_closed_equiv
#print axioms kept_below_iff_equiv
#print axioms needs_admissible_equiv
#print axioms guardedStep_none_equiv
#print axioms ready_of_step_equiv
#print axioms step_of_ready_equiv
#print axioms agrees_of_within_equiv
#print axioms guarded_iff_equiv
#print axioms guarded_never_fails_iff_equiv
#print axioms dpi_scale_id_equiv
#print axioms dpi_scale_comp_equiv
#print axioms dpi_scale_iter_equiv
#print axioms ScaleTube_toViabilityInvariant_equiv
#print axioms ScaleTube_toViabilityCertificate_equiv
#print axioms ScaleTube_certifies_kernel_equiv
#print axioms iterMap_succ_apply_equiv
#print axioms OrderedScale_iterMap_mono_equiv
#print axioms OrderedScale_iterMap_le_of_absorb_equiv
#print axioms trace_detProcess_eq_iterMap_equiv
#print axioms reach_detProcess_iterMap_equiv
#print axioms kernel_detProcess_iff_iterMap_equiv
#print axioms strict_mono_le_equiv
#print axioms strict_lt_of_lt_equiv
#print axioms block_of_strict_equiv
#print axioms trace_split_equiv
#print axioms epochTrace_equiv
#print axioms blockAdvance_equiv
#print axioms blockTraceBound_equiv

end WenEquivalence.Viability

