import Becoming.Kernel.Diagonal
import WenIdealExport.DiagonalIdealExport

set_option autoImplicit false

namespace WenIdealEquivalence.Diagonal

open DaoliKernelExport
open Becoming.Kernel.Diagonal

universe u

-- ============================================================================
-- Core Init-only structural bridges (0-axiom, zero extensionality)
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

theorem deq_iff_eq {A : Type u} (a b : A) : DEq.{u + 1} A a b ↔ a = b :=
  ⟨fun h => @DEq.rec.{0, u + 1} A a (fun c _ => a = c) rfl b h,
   fun h => by subst h; exact DEq.refl⟩

theorem dfalse_iff_false : DFalse ↔ False :=
  ⟨fun h => DFalse.rec (fun _ => False) h, fun h => False.elim h⟩

theorem dand_iff_and {P Q : Prop} : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => ⟨fstP P Q h, sndP P Q h⟩, fun ⟨a, b⟩ => DAnd.conj a b⟩

-- ============================================================================
-- Witness & Bidirectional Equivalence Theorems (WenIdeal ↔ Becoming.Kernel.Diagonal)
-- ============================================================================

theorem gap_unsaid_wen_witness {Code : Type u} (says : Code → Code → Prop)
    (d : Code → Code) (c : Code) (hm : Moves.{u} Code says d) :
    says c (d c) → DFalse :=
  DaoliKernelExport.gap_unsaid.{u} Code says d c hm

theorem gap_unsaid_becoming_witness {Code : Type u} (says : Code → Code → Prop)
    (d : Code → Code) (c : Code) (hm : ∀ k : Code, says k (d k) ↔ ¬ says k (d k)) :
    ¬ says c (d c) :=
  fun h => (hm c).mp h h

theorem gap_unsaid_equiv {Code : Type u} (says : Code → Code → Prop)
    (d : Code → Code) (c : Code) :
    (Moves.{u} Code says d → (says c (d c) → DFalse)) ↔
    ((∀ k : Code, says k (d k) ↔ ¬ says k (d k)) → ¬ says c (d c)) := by
  constructor
  · intro hw hm hs
    have hm' : Moves.{u} Code says d := fun k =>
      DAnd.conj (fun a b => False.elim ((hm k).mp a b)) (fun f => (hm k).mpr (fun a => dfalse_iff_false.mp (f a)))
    exact dfalse_iff_false.mp (hw hm' hs)
  · intro hb hm hs
    have hm' : ∀ k : Code, says k (d k) ↔ ¬ says k (d k) := fun k =>
      ⟨fun a b => dfalse_iff_false.mp (fstP _ _ (hm k) a b),
       fun f => sndP _ _ (hm k) (fun a => False.elim (f a))⟩
    exact dfalse_iff_false.mpr (hb hm' hs)

theorem moves_not_wen_witness {Code : Type u} (says : Code → Code → Prop)
    (d : Code → Code) (c : Code)
    (hs : DAnd (says c (d c) → (says c (d c) → DFalse)) ((says c (d c) → DFalse) → says c (d c))) :
    DFalse :=
  DaoliKernelExport.moves_not.{u} Code says d c hs

theorem moves_not_becoming_witness {Code : Type u} (says : Code → Code → Prop)
    (d : Code → Code) (c : Code) (hs : says c (d c) ↔ ¬ says c (d c)) : False :=
  have hna : ¬ says c (d c) := fun h => hs.mp h h
  hna (hs.mpr hna)

theorem moves_not_equiv {Code : Type u} (says : Code → Code → Prop)
    (d : Code → Code) (c : Code) :
    (DAnd (says c (d c) → (says c (d c) → DFalse)) ((says c (d c) → DFalse) → says c (d c)) → DFalse) ↔
    ((says c (d c) ↔ ¬ says c (d c)) → False) := by
  constructor
  · intro hw hs
    have hs' : DAnd (says c (d c) → (says c (d c) → DFalse)) ((says c (d c) → DFalse) → says c (d c)) :=
      DAnd.conj (fun a b => False.elim (hs.mp a b)) (fun f => hs.mpr (fun a => dfalse_iff_false.mp (f a)))
    exact dfalse_iff_false.mp (hw hs')
  · intro hb hs
    have hs' : says c (d c) ↔ ¬ says c (d c) :=
      ⟨fun a b => dfalse_iff_false.mp (fstP _ _ hs a b),
       fun f => sndP _ _ hs (fun a => False.elim (f a))⟩
    exact dfalse_iff_false.mpr (hb hs')

theorem unfolds_never_returns_wen_witness {Code : Type u} (says : Code → Code → Prop)
    (d : Code → Code) (seq : DNat → Code)
    (hu : IsUnfolding.{u} Code says d seq) (hm : Moves.{u} Code says d) (n : DNat) :
    DEq.{u + 1} Code (seq (DNat.succ n)) (seq n) → DFalse :=
  DaoliKernelExport.unfolds_never_returns.{u} Code says d seq hu hm n

theorem unfolds_never_returns_becoming_witness {Code : Type u} (says : Code → Code → Prop)
    (d : Code → Code) (seq : Nat → Code)
    (hu : (∀ k x, says (seq k) x → says (seq (k + 1)) x) ∧ (∀ k, says (seq (k + 1)) (d (seq k))))
    (hm : ∀ k : Code, says k (d k) ↔ ¬ says k (d k)) (n : Nat) :
    seq (n + 1) ≠ seq n := by
  intro heq
  have h1 : says (seq n) (d (seq n)) := Eq.subst (motive := fun z => says z (d (seq n))) heq (hu.2 n)
  exact (hm (seq n)).mp h1 h1

theorem unfolds_never_returns_equiv {Code : Type u} (says : Code → Code → Prop)
    (d : Code → Code) (seq : DNat → Code) (n : DNat) :
    (IsUnfolding.{u} Code says d seq → Moves.{u} Code says d →
      (DEq.{u + 1} Code (seq (DNat.succ n)) (seq n) → DFalse)) ↔
    (((∀ (k : DNat) (x : Code), says (seq k) x → says (seq (DNat.succ k)) x) ∧
      (∀ k : DNat, says (seq (DNat.succ k)) (d (seq k)))) →
     (∀ k : Code, says k (d k) ↔ ¬ says k (d k)) →
     seq (DNat.succ n) ≠ seq n) := by
  constructor
  · intro hw hu hm heq
    have hu' : IsUnfolding.{u} Code says d seq := DAnd.conj hu.1 hu.2
    have hm' : Moves.{u} Code says d := fun k =>
      DAnd.conj (fun a b => False.elim ((hm k).mp a b)) (fun f => (hm k).mpr (fun a => dfalse_iff_false.mp (f a)))
    exact dfalse_iff_false.mp (hw hu' hm' ((deq_iff_eq _ _).mpr heq))
  · intro hb hu hm heq
    have hu' : (∀ (k : DNat) (x : Code), says (seq k) x → says (seq (DNat.succ k)) x) ∧
        (∀ k : DNat, says (seq (DNat.succ k)) (d (seq k))) := ⟨fstP _ _ hu, sndP _ _ hu⟩
    have hm' : ∀ k : Code, says k (d k) ↔ ¬ says k (d k) := fun k =>
      ⟨fun a b => dfalse_iff_false.mp (fstP _ _ (hm k) a b),
       fun f => sndP _ _ (hm k) (fun a => False.elim (f a))⟩
    exact dfalse_iff_false.mpr (hb hu' hm' ((deq_iff_eq _ _).mp heq))

#print axioms gap_unsaid_wen_witness
#print axioms gap_unsaid_equiv
#print axioms moves_not_wen_witness
#print axioms moves_not_equiv
#print axioms unfolds_never_returns_wen_witness
#print axioms unfolds_never_returns_equiv
#print axioms Diagonal_ideal_all

end WenIdealEquivalence.Diagonal
