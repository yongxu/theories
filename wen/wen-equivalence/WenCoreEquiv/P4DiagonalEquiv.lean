import Becoming.Kernel.Diagonal
import WenCoreExport.P4DiagonalExport

set_option autoImplicit false

namespace WenCoreEquiv.P4Diagonal

open DaoliKernelExport

universe u v

/-!
Pure `Init`-only (axiom-free, hole-free, zero propositional/functional extensionality) structural
equivalence bridge between `Becoming.Kernel.Diagonal` and
`WenCoreExport/P4DiagonalExport.lean` (`四展开.wen`, 6/6 irreducible mother theorems).
-/

-- ============================================================================
-- 1. Core Data & Logic Bridges (DNat ↔ Nat, DBool ↔ Bool, DEq ↔ Eq, Le ↔ Nat.le)
-- ============================================================================

def dnOfNat : Nat → DNat
  | 0 => DNat.zero
  | n + 1 => DNat.succ (dnOfNat n)

def natOfDn : DNat → Nat
  | DNat.zero => 0
  | DNat.succ n => natOfDn n + 1

theorem dnat_roundtrip (n : DNat) : dnOfNat (natOfDn n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg DNat.succ ih

theorem nat_roundtrip (n : Nat) : natOfDn (dnOfNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

def dbOfBool : Bool → DBool
  | false => DBool.bfalse
  | true => DBool.btrue

def boolOfDb : DBool → Bool
  | DBool.bfalse => false
  | DBool.btrue => true

theorem dbool_roundtrip (b : DBool) : dbOfBool (boolOfDb b) = b := by
  cases b <;> rfl

theorem bool_roundtrip (b : Bool) : boolOfDb (dbOfBool b) = b := by
  cases b <;> rfl

theorem bnot_bridge (b : DBool) : boolOfDb (bnot b) = !(boolOfDb b) := by
  cases b <;> rfl

theorem bnot_bridge_lean (b : Bool) : bnot (dbOfBool b) = dbOfBool (!b) := by
  cases b <;> rfl

theorem dadd_eq_add (a b : DNat) : natOfDn (dadd a b) = natOfDn a + natOfDn b := by
  induction a with
  | zero =>
    change natOfDn b = 0 + natOfDn b
    exact (Nat.zero_add (natOfDn b)).symm
  | succ a ih =>
    change natOfDn (dadd a b) + 1 = (natOfDn a + 1) + natOfDn b
    rw [ih, Nat.add_right_comm]

theorem dadd_dnOfNat (a b : Nat) : dadd (dnOfNat a) (dnOfNat b) = dnOfNat (a + b) := by
  have h : natOfDn (dadd (dnOfNat a) (dnOfNat b)) = a + b := by
    rw [dadd_eq_add, nat_roundtrip, nat_roundtrip]
  calc
    dadd (dnOfNat a) (dnOfNat b) = dnOfNat (natOfDn (dadd (dnOfNat a) (dnOfNat b))) :=
      (dnat_roundtrip _).symm
    _ = dnOfNat (a + b) := congrArg dnOfNat h

theorem deq_iff_eq {α : Type _} {a b : α} : DEq α a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by subst h; exact DEq.refl⟩

theorem dand_iff_and {P Q : Prop} : DAnd P Q ↔ (P ∧ Q) :=
  ⟨fun h => by cases h with | conj hp hq => exact ⟨hp, hq⟩,
   fun ⟨hp, hq⟩ => DAnd.conj hp hq⟩

theorem dnot_iff_not {P : Prop} : (P → DFalse) ↔ ¬P :=
  ⟨fun h hp => (by cases h hp), fun h hp => False.elim (h hp)⟩

theorem dexists_iff_exists {α : Sort _} {P : α → Prop} :
    DaoliKernelExport.Exists α P ↔ _root_.Exists P :=
  ⟨fun h => by cases h with | mk w hw => exact ⟨w, hw⟩,
   fun ⟨w, hw⟩ => DaoliKernelExport.Exists.mk w hw⟩

theorem dnatLe_of_natLe : ∀ {m n : Nat}, m ≤ n → DaoliKernelExport.Le (dnOfNat m) (dnOfNat n)
  | _, _, Nat.le.refl => DaoliKernelExport.Le.refl
  | _, _, Nat.le.step h => DaoliKernelExport.Le.step _ (dnatLe_of_natLe h)

theorem natLe_of_dnatLe {m n : DNat} (h : DaoliKernelExport.Le m n) : natOfDn m ≤ natOfDn n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ ih => exact Nat.le_succ_of_le ih

theorem dnatLe_iff_natLe {m n : DNat} :
    DaoliKernelExport.Le m n ↔ natOfDn m ≤ natOfDn n :=
  ⟨natLe_of_dnatLe, fun h => by
    have h' := dnatLe_of_natLe h
    rw [dnat_roundtrip, dnat_roundtrip] at h'
    exact h'⟩

def decOfDecidable {P : Prop} : Decidable P → Dec P
  | isTrue h => Dec.isTrue h
  | isFalse h => Dec.isFalse (fun hp => False.elim (h hp))

def decidableOfDec {P : Prop} : Dec P → Decidable P
  | Dec.isTrue h => isTrue h
  | Dec.isFalse h => isFalse (fun hp => by cases h hp)

def decidableEqOfDec {β : Type _} (h : ∀ x y : β, Dec (DEq β x y)) : ∀ x y : β, Decidable (x = y) :=
  fun x y =>
    match decidableOfDec (h x y) with
    | isTrue hx => isTrue ((deq_iff_eq).mp hx)
    | isFalse hx => isFalse (fun hEq => hx (deq_iff_eq.mpr hEq))

def decOfDecidableEq {β : Type _} (h : ∀ x y : β, Decidable (x = y)) : ∀ x y : β, Dec (DEq β x y) :=
  fun x y =>
    match h x y with
    | isTrue hx => Dec.isTrue (deq_iff_eq.mpr hx)
    | isFalse hx => Dec.isFalse (fun hEq => False.elim (by cases hEq; exact hx rfl))

-- ============================================================================
-- 2. unfolding Bridge (Pure Structural Induction)
-- ============================================================================

private theorem condBool_eq_if (c : DBool) (t e : DBool) :
    condBool c t e = if boolOfDb c then t else e := by
  cases c <;> rfl

private theorem natEq_bridge (a b : DNat) :
    boolOfDb (natEq a b) = Nat.beq (natOfDn a) (natOfDn b) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => rfl
    | succ b => exact ih b

private theorem nat_beq_eq_true : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => nat_beq_eq_true a

private theorem nat_beq_eq_false : ∀ {a b : Nat}, a ≠ b → Nat.beq a b = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => @nat_beq_eq_false a b (fun hEq => h (congrArg Nat.succ hEq))

theorem unfolding_bridge (n a x : Nat) :
    boolOfDb (DaoliKernelExport.unfolding (dnOfNat n) (dnOfNat a) (dnOfNat x)) =
      Becoming.Kernel.Diagonal.unfolding n a x := by
  induction n generalizing a x with
  | zero => rfl
  | succ n ih =>
    change boolOfDb (condBool (natEq (dnOfNat a) (dnOfNat (n + 1)))
        (bnot (DaoliKernelExport.unfolding (dnOfNat n) (dnOfNat x) (dnOfNat x)))
        (DaoliKernelExport.unfolding (dnOfNat n) (dnOfNat a) (dnOfNat x))) =
      if a = n + 1 then !Becoming.Kernel.Diagonal.unfolding n x x
      else Becoming.Kernel.Diagonal.unfolding n a x
    rw [condBool_eq_if, natEq_bridge, nat_roundtrip, nat_roundtrip]
    match Nat.decEq a (n + 1) with
    | isTrue h =>
      have hbeq : Nat.beq a (n + 1) = true := by rw [h]; exact nat_beq_eq_true (n + 1)
      rw [if_pos h, hbeq, if_pos rfl, bnot_bridge, ih x x]
    | isFalse h =>
      have hbeq : Nat.beq a (n + 1) = false := nat_beq_eq_false h
      rw [if_neg h, hbeq, if_neg (fun hc => by cases hc), ih a x]

theorem unfolding_dnat_bridge (n a x : DNat) :
    boolOfDb (DaoliKernelExport.unfolding n a x) =
      Becoming.Kernel.Diagonal.unfolding (natOfDn n) (natOfDn a) (natOfDn x) := by
  have h := unfolding_bridge (natOfDn n) (natOfDn a) (natOfDn x)
  rw [dnat_roundtrip, dnat_roundtrip, dnat_roundtrip] at h
  exact h

-- ============================================================================
-- 3. Diagonal Domain Bridges (Says, Moves, Unfolds)
-- ============================================================================

theorem says_iff {α : Type _} {β : Type _} (rel : β → β → Prop)
    (table : α → α → β) (row : α → β) :
    DaoliKernelExport.Says α β rel table row ↔ Becoming.Kernel.Diagonal.Says rel table row :=
  ⟨fun h => by cases h with | mk x hx => exact ⟨x, hx⟩,
   fun ⟨x, hx⟩ => DaoliKernelExport.Exists.mk x hx⟩

theorem moves_iff {β : Type _} (rel : β → β → Prop) (move : β → β) :
    DaoliKernelExport.Moves β rel move ↔ Becoming.Kernel.Diagonal.Moves rel move :=
  ⟨fun h v hv => (dnot_iff_not).mp (h v) hv,
   fun h v hv => (dnot_iff_not).mpr (h v) hv⟩

def seqToLean {α : Type _} {β : Type _} (seq : DNat → α → α → β) : Nat → α → α → β :=
  fun n => seq (dnOfNat n)

def seqToWen {α : Type _} {β : Type _} (seq : Nat → α → α → β) : DNat → α → α → β :=
  fun n => seq (natOfDn n)

theorem unfolds_iff {α : Type _} {β : Type _} (rel : β → β → Prop) (move : β → β)
    (seq : DNat → α → α → β) :
    DaoliKernelExport.Unfolds α β rel move seq ↔
      Becoming.Kernel.Diagonal.Unfolds rel move (seqToLean seq) := by
  constructor
  · intro h
    cases h with
    | mk hKeeps hChases =>
      refine ⟨?_, ?_⟩
      · intro n row hS
        have h' := hKeeps (dnOfNat n) row ((says_iff rel (seq (dnOfNat n)) row).mpr hS)
        have hSucc : DaoliKernelExport.Says α β rel (seq (dnOfNat (n + 1))) row := h'
        exact (says_iff rel (seq (dnOfNat (n + 1))) row).mp hSucc
      · intro n
        have h' : DaoliKernelExport.Says α β rel (seq (dnOfNat (n + 1)))
            (DaoliKernelExport.gap α β move (seq (dnOfNat n))) := hChases (dnOfNat n)
        exact (says_iff rel (seq (dnOfNat (n + 1)))
          (Becoming.Kernel.Diagonal.gap move (seqToLean seq n))).mp h'
  · intro h
    cases h with
    | mk hKeeps hChases =>
      refine DaoliKernelExport.Unfolds.mk ?_ ?_
      · intro n row hS
        have hS' : Becoming.Kernel.Diagonal.Says rel (seqToLean seq (natOfDn n)) row := by
          change Becoming.Kernel.Diagonal.Says rel (seq (dnOfNat (natOfDn n))) row
          rw [dnat_roundtrip]
          exact (says_iff rel (seq n) row).mp hS
        have h' := hKeeps (natOfDn n) row hS'
        have h'2 : DaoliKernelExport.Says α β rel (seq (dnOfNat (natOfDn n + 1))) row :=
          (says_iff rel (seq (dnOfNat (natOfDn n + 1))) row).mpr h'
        change DaoliKernelExport.Says α β rel (seq (DNat.succ (dnOfNat (natOfDn n)))) row at h'2
        rw [dnat_roundtrip] at h'2
        exact h'2
      · intro n
        have h' := hChases (natOfDn n)
        have h'2 : DaoliKernelExport.Says α β rel (seq (dnOfNat (natOfDn n + 1)))
            (DaoliKernelExport.gap α β move (seq (dnOfNat (natOfDn n)))) :=
          (says_iff rel (seq (dnOfNat (natOfDn n + 1)))
            (Becoming.Kernel.Diagonal.gap move (seqToLean seq (natOfDn n)))).mpr h'
        change DaoliKernelExport.Says α β rel (seq (DNat.succ (dnOfNat (natOfDn n))))
            (DaoliKernelExport.gap α β move (seq (dnOfNat (natOfDn n)))) at h'2
        rw [dnat_roundtrip] at h'2
        exact h'2

theorem unfolds_seqToWen_iff {α : Type _} {β : Type _} (rel : β → β → Prop) (move : β → β)
    (seq : Nat → α → α → β) :
    DaoliKernelExport.Unfolds α β rel move (seqToWen seq) ↔
      Becoming.Kernel.Diagonal.Unfolds rel move seq := by
  constructor
  · intro h
    cases h with
    | mk hKeeps hChases =>
      refine ⟨?_, ?_⟩
      · intro n row hS
        have hS' : DaoliKernelExport.Says α β rel (seqToWen seq (dnOfNat n)) row := by
          change DaoliKernelExport.Says α β rel (seq (natOfDn (dnOfNat n))) row
          rw [nat_roundtrip]
          exact (says_iff rel (seq n) row).mpr hS
        have h' : DaoliKernelExport.Says α β rel (seqToWen seq (DNat.succ (dnOfNat n))) row :=
          hKeeps (dnOfNat n) row hS'
        change DaoliKernelExport.Says α β rel (seq (natOfDn (dnOfNat n) + 1)) row at h'
        rw [nat_roundtrip] at h'
        exact (says_iff rel (seq (n + 1)) row).mp h'
      · intro n
        have h' : DaoliKernelExport.Says α β rel (seqToWen seq (DNat.succ (dnOfNat n)))
            (DaoliKernelExport.gap α β move (seqToWen seq (dnOfNat n))) := hChases (dnOfNat n)
        change DaoliKernelExport.Says α β rel (seq (natOfDn (dnOfNat n) + 1))
            (DaoliKernelExport.gap α β move (seq (natOfDn (dnOfNat n)))) at h'
        rw [nat_roundtrip] at h'
        exact (says_iff rel (seq (n + 1)) (Becoming.Kernel.Diagonal.gap move (seq n))).mp h'
  · intro h
    cases h with
    | mk hKeeps hChases =>
      refine DaoliKernelExport.Unfolds.mk ?_ ?_
      · intro n row hS
        have hS' : Becoming.Kernel.Diagonal.Says rel (seq (natOfDn n)) row :=
          (says_iff rel (seq (natOfDn n)) row).mp hS
        exact (says_iff rel (seq (natOfDn n + 1)) row).mpr (hKeeps (natOfDn n) row hS')
      · intro n
        exact (says_iff rel (seq (natOfDn n + 1))
          (Becoming.Kernel.Diagonal.gap move (seq (natOfDn n)))).mpr (hChases (natOfDn n))

-- ============================================================================
-- 4. 6 Irreducible Mother Diagonal Equivalence Theorems (6/6 = 100%)
-- ============================================================================

-- 1. gap_unsaid
def gap_unsaid_wen_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (move : β → β),
    DaoliKernelExport.Moves β rel move →
    ∀ (table : α → α → β),
      DaoliKernelExport.Says α β rel table (DaoliKernelExport.gap α β move table) → DFalse

def gap_unsaid_becoming_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (move : β → β),
    Becoming.Kernel.Diagonal.Moves rel move →
    ∀ (table : α → α → β),
      Becoming.Kernel.Diagonal.Says rel table (Becoming.Kernel.Diagonal.gap move table) → False

theorem gap_unsaid_wen_witness : gap_unsaid_wen_stmt.{u, v} :=
  fun rel move hM table hS => DaoliKernelExport.gap_unsaid _ _ rel move hM table hS

theorem gap_unsaid_becoming_witness : gap_unsaid_becoming_stmt.{u, v} :=
  fun {_ _} _ _ hM table hS => Becoming.Kernel.Diagonal.gap_unsaid hM table hS

theorem gap_unsaid_equiv : gap_unsaid_wen_stmt.{u, v} ↔ gap_unsaid_becoming_stmt.{u, v} := by
  constructor
  · intro h α β rel move hM table hS
    cases (h rel move ((moves_iff rel move).mpr hM) table
      ((says_iff rel table (Becoming.Kernel.Diagonal.gap move table)).mpr hS))
  · intro h α β rel move hM table hS
    exact False.elim (h rel move ((moves_iff rel move).mp hM) table
      ((says_iff rel table (DaoliKernelExport.gap α β move table)).mp hS))

-- 2. fixed_of_complete
def fixed_of_complete_wen_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (table : α → α → β),
    (∀ row : α → β, DaoliKernelExport.Says α β rel table row) →
    ∀ (f : β → β), DaoliKernelExport.Exists β (fun v => rel v (f v))

def fixed_of_complete_becoming_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (table : α → α → β),
    (∀ row : α → β, Becoming.Kernel.Diagonal.Says rel table row) →
    ∀ (f : β → β), _root_.Exists (fun v => rel v (f v))

theorem fixed_of_complete_wen_witness : fixed_of_complete_wen_stmt.{u, v} :=
  fun rel table hC f => DaoliKernelExport.fixed_of_complete _ _ rel table hC f

theorem fixed_of_complete_becoming_witness : fixed_of_complete_becoming_stmt.{u, v} :=
  fun {_ _} _ table hC f => Becoming.Kernel.Diagonal.fixed_of_complete table hC f

theorem fixed_of_complete_equiv : fixed_of_complete_wen_stmt.{u, v} ↔ fixed_of_complete_becoming_stmt.{u, v} := by
  constructor
  · intro h α β rel table hC f
    exact dexists_iff_exists.mp (h rel table (fun row => (says_iff rel table row).mpr (hC row)) f)
  · intro h α β rel table hC f
    exact dexists_iff_exists.mpr (h rel table (fun row => (says_iff rel table row).mp (hC row)) f)

-- 5. claims_incomplete
def claims_incomplete_wen_stmt : Prop :=
  ∀ {α : Type u} (table : α → α → Prop),
    (∀ row : α → Prop, DaoliKernelExport.Says α Prop (fun p q => DAnd (p → q) (q → p)) table row) → DFalse

def claims_incomplete_becoming_stmt : Prop :=
  ∀ {α : Type u} (table : α → α → Prop),
    (∀ row : α → Prop, Becoming.Kernel.Diagonal.Says Iff table row) → False

theorem claims_incomplete_wen_witness : claims_incomplete_wen_stmt.{u} :=
  fun table hC => DaoliKernelExport.claims_incomplete _ table hC

theorem claims_incomplete_becoming_witness : claims_incomplete_becoming_stmt.{u} :=
  fun {_} table hC => Becoming.Kernel.Diagonal.claims_incomplete table hC

theorem claims_incomplete_equiv : claims_incomplete_wen_stmt.{u} ↔ claims_incomplete_becoming_stmt.{u} := by
  constructor
  · intro h α table hC
    cases h table (fun row => by
      have hS := (says_iff Iff table row).mpr (hC row)
      cases hS with | mk x hx => exact DaoliKernelExport.Exists.mk x (fun y => dand_iff_and.mpr ⟨(hx y).mp, (hx y).mpr⟩))
  · intro h α table hC
    exact False.elim (h table (fun row => by
      have hS := (says_iff (fun p q => DAnd (p → q) (q → p)) table row).mp (hC row)
      cases hS with | intro x hx => exact ⟨x, fun y => let hp := dand_iff_and.mp (hx y); ⟨hp.1, hp.2⟩⟩))

-- 9. complete_iff_alike
def complete_iff_alike_wen_stmt : Prop :=
  ∀ {α : Type u} {β : Type v},
    (∀ x y : β, Dec (DEq β x y)) → α → β →
    DAnd
      (DaoliKernelExport.Exists (α → α → β) (fun table =>
        ∀ row : α → β, DaoliKernelExport.Says α β (fun x y => DEq β x y) table row) →
        ∀ x y : β, DEq β x y)
      ((∀ x y : β, DEq β x y) →
        DaoliKernelExport.Exists (α → α → β) (fun table =>
          ∀ row : α → β, DaoliKernelExport.Says α β (fun x y => DEq β x y) table row))

def complete_iff_alike_becoming_stmt : Prop :=
  ∀ {α : Type u} {β : Type v},
    (∀ x y : β, Decidable (x = y)) → α → β →
    ((_root_.Exists fun table : α → α → β =>
        ∀ row : α → β, Becoming.Kernel.Diagonal.Says Eq table row) ↔
      (∀ x y : β, x = y))

theorem complete_iff_alike_wen_witness : complete_iff_alike_wen_stmt.{u, v} :=
  fun hD a0 b0 => DaoliKernelExport.complete_iff_alike _ _ hD a0 b0

theorem complete_iff_alike_becoming_witness : complete_iff_alike_becoming_stmt.{u, v} :=
  fun {_ _} hD a0 b0 => @Becoming.Kernel.Diagonal.complete_iff_alike _ _ hD a0 b0

theorem complete_iff_alike_equiv : complete_iff_alike_wen_stmt.{u, v} ↔ complete_iff_alike_becoming_stmt.{u, v} := by
  constructor
  · intro h α β hD a0 b0
    have hP := dand_iff_and.mp (h (decOfDecidableEq hD) a0 b0)
    constructor
    · intro hEx x y
      have hEx' : DaoliKernelExport.Exists (α → α → β) (fun table =>
          ∀ row : α → β, DaoliKernelExport.Says α β (fun x y => DEq β x y) table row) := by
        cases hEx with
        | intro table hT =>
          refine DaoliKernelExport.Exists.mk table (fun row => ?_)
          cases hT row with
          | intro z hz => exact DaoliKernelExport.Exists.mk z (fun w => deq_iff_eq.mpr (hz w))
      exact deq_iff_eq.mp (hP.1 hEx' x y)
    · intro hA
      cases hP.2 (fun x y => deq_iff_eq.mpr (hA x y)) with
      | mk table hT =>
        refine ⟨table, fun row => ?_⟩
        cases hT row with
        | mk z hz => exact ⟨z, fun w => deq_iff_eq.mp (hz w)⟩
  · intro h α β hD a0 b0
    have hP := h (decidableEqOfDec hD) a0 b0
    refine dand_iff_and.mpr ⟨?_, ?_⟩
    · intro hEx x y
      have hEx' : _root_.Exists (fun table : α → α → β =>
          ∀ row : α → β, Becoming.Kernel.Diagonal.Says Eq table row) := by
        cases hEx with
        | mk table hT =>
          refine ⟨table, fun row => ?_⟩
          cases hT row with
          | mk z hz => exact ⟨z, fun w => deq_iff_eq.mp (hz w)⟩
      exact deq_iff_eq.mpr (hP.mp hEx' x y)
    · intro hA
      cases hP.mpr (fun x y => deq_iff_eq.mp (hA x y)) with
      | intro table hT =>
        refine DaoliKernelExport.Exists.mk table (fun row => ?_)
        cases hT row with
        | intro z hz => exact DaoliKernelExport.Exists.mk z (fun w => deq_iff_eq.mpr (hz w))

-- 14. Unfolds.never_returns
def unfolds_never_returns_wen_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (move : β → β)
    (seq : DNat → α → α → β),
    DaoliKernelExport.Unfolds α β rel move seq →
    DaoliKernelExport.Moves β rel move →
    ∀ (j k : DNat),
      (∀ row : α → β,
        DaoliKernelExport.Says α β rel (seq (dadd (DNat.succ j) k)) row →
        DaoliKernelExport.Says α β rel (seq j) row) → DFalse

def unfolds_never_returns_becoming_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (move : β → β)
    (seq : Nat → α → α → β),
    Becoming.Kernel.Diagonal.Unfolds rel move seq →
    Becoming.Kernel.Diagonal.Moves rel move →
    ∀ (j k : Nat),
      (∀ row : α → β,
        Becoming.Kernel.Diagonal.Says rel (seq (j + 1 + k)) row →
        Becoming.Kernel.Diagonal.Says rel (seq j) row) → False

theorem unfolds_never_returns_wen_witness : unfolds_never_returns_wen_stmt.{u, v} :=
  fun rel move seq hU hM j k hB =>
    DaoliKernelExport.Unfolds.never_returns _ _ rel move seq hU hM j k hB

theorem unfolds_never_returns_becoming_witness : unfolds_never_returns_becoming_stmt.{u, v} :=
  fun {_ _} _ _ _ hU hM j k hB =>
    Becoming.Kernel.Diagonal.Unfolds.never_returns hU hM j k hB

theorem unfolds_never_returns_equiv : unfolds_never_returns_wen_stmt.{u, v} ↔ unfolds_never_returns_becoming_stmt.{u, v} := by
  constructor
  · intro h α β rel move seq hU hM j k hB
    have hU' := (unfolds_seqToWen_iff rel move seq).mpr hU
    have hB' : ∀ row : α → β,
        DaoliKernelExport.Says α β rel (seqToWen seq (dadd (DNat.succ (dnOfNat j)) (dnOfNat k))) row →
        DaoliKernelExport.Says α β rel (seqToWen seq (dnOfNat j)) row := by
      intro row hS
      have hS0 := (says_iff rel (seqToWen seq (dadd (DNat.succ (dnOfNat j)) (dnOfNat k))) row).mp hS
      change Becoming.Kernel.Diagonal.Says rel (seq (natOfDn (dadd (DNat.succ (dnOfNat j)) (dnOfNat k)))) row at hS0
      rw [dadd_eq_add] at hS0
      change Becoming.Kernel.Diagonal.Says rel (seq (natOfDn (dnOfNat j) + 1 + natOfDn (dnOfNat k))) row at hS0
      rw [nat_roundtrip, nat_roundtrip] at hS0
      have hR := (says_iff rel (seq j) row).mpr (hB row hS0)
      change DaoliKernelExport.Says α β rel (seqToWen seq (dnOfNat j)) row
      change DaoliKernelExport.Says α β rel (seq (natOfDn (dnOfNat j))) row
      rw [nat_roundtrip]
      exact hR
    cases h rel move (seqToWen seq) hU' ((moves_iff rel move).mpr hM) (dnOfNat j) (dnOfNat k) hB'
  · intro h α β rel move seq hU hM j k hB
    have hU' := (unfolds_iff rel move seq).mp hU
    have hB' : ∀ row : α → β,
        Becoming.Kernel.Diagonal.Says rel (seqToLean seq (natOfDn j + 1 + natOfDn k)) row →
        Becoming.Kernel.Diagonal.Says rel (seqToLean seq (natOfDn j)) row := by
      intro row hS
      have hS0 := (says_iff rel (seqToLean seq (natOfDn j + 1 + natOfDn k)) row).mpr hS
      change DaoliKernelExport.Says α β rel (seq (dnOfNat (natOfDn (DNat.succ j) + natOfDn k))) row at hS0
      rw [← dadd_eq_add, dnat_roundtrip] at hS0
      have hR := (says_iff rel (seq j) row).mp (hB row hS0)
      change Becoming.Kernel.Diagonal.Says rel (seq (dnOfNat (natOfDn j))) row
      rw [dnat_roundtrip]
      exact hR
    exact False.elim (h rel move (seqToLean seq) hU' ((moves_iff rel move).mp hM) (natOfDn j) (natOfDn k) hB')

-- 18. unfolding_unfolds
def unfolding_unfolds_wen_stmt : Prop :=
  DaoliKernelExport.Unfolds DNat DBool (fun x y => DEq DBool x y) bnot DaoliKernelExport.unfolding

def unfolding_unfolds_becoming_stmt : Prop :=
  Becoming.Kernel.Diagonal.Unfolds Eq Bool.not Becoming.Kernel.Diagonal.unfolding

theorem unfolding_unfolds_wen_witness : unfolding_unfolds_wen_stmt :=
  DaoliKernelExport.unfolding_unfolds

theorem unfolding_unfolds_becoming_witness : unfolding_unfolds_becoming_stmt :=
  Becoming.Kernel.Diagonal.unfolding_unfolds

theorem unfolding_unfolds_equiv : unfolding_unfolds_wen_stmt ↔ unfolding_unfolds_becoming_stmt := by
  constructor
  · intro h
    cases h with
    | mk hK hC =>
      refine ⟨?_, ?_⟩
      · intro n row hS
        have hS' : DaoliKernelExport.Says DNat DBool (fun x y => DEq DBool x y)
            (DaoliKernelExport.unfolding (dnOfNat n)) (fun d => dbOfBool (row (natOfDn d))) := by
          cases hS with
          | intro a ha =>
            refine DaoliKernelExport.Exists.mk (dnOfNat a) (fun d => ?_)
            have ha' : boolOfDb (DaoliKernelExport.unfolding (dnOfNat n) (dnOfNat a) d) = row (natOfDn d) := by
              rw [unfolding_dnat_bridge, nat_roundtrip, nat_roundtrip]
              exact ha (natOfDn d)
            exact deq_iff_eq.mpr (by
              calc DaoliKernelExport.unfolding (dnOfNat n) (dnOfNat a) d
                  = dbOfBool (boolOfDb (DaoliKernelExport.unfolding (dnOfNat n) (dnOfNat a) d)) := (dbool_roundtrip _).symm
                _ = dbOfBool (row (natOfDn d)) := congrArg dbOfBool ha')
        have hR := hK (dnOfNat n) (fun d => dbOfBool (row (natOfDn d))) hS'
        cases hR with
        | mk a ha =>
          refine ⟨natOfDn a, fun x => ?_⟩
          have hx := deq_iff_eq.mp (ha (dnOfNat x))
          have hx' := congrArg boolOfDb hx
          dsimp only at hx'
          rw [unfolding_dnat_bridge (DNat.succ (dnOfNat n)) a (dnOfNat x), natOfDn, nat_roundtrip, nat_roundtrip, bool_roundtrip] at hx'
          exact hx'
      · intro n
        have hC' := hC (dnOfNat n)
        cases hC' with
        | mk a ha =>
          refine ⟨natOfDn a, fun x => ?_⟩
          have hx := deq_iff_eq.mp (ha (dnOfNat x))
          have hx' := congrArg boolOfDb hx
          change boolOfDb (DaoliKernelExport.unfolding (dnOfNat (n + 1)) a (dnOfNat x)) =
              boolOfDb (bnot (DaoliKernelExport.unfolding (dnOfNat n) (dnOfNat x) (dnOfNat x))) at hx'
          rw [unfolding_dnat_bridge (dnOfNat (n + 1)) a (dnOfNat x), bnot_bridge,
              unfolding_bridge n x x, nat_roundtrip, nat_roundtrip] at hx'
          exact hx'
  · intro h
    cases h with
    | mk hK hC =>
      refine DaoliKernelExport.Unfolds.mk ?_ ?_
      · intro n row hS
        have hS' : Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding (natOfDn n)) (fun x => boolOfDb (row (dnOfNat x))) := by
          cases hS with
          | mk a ha =>
            refine ⟨natOfDn a, fun x => ?_⟩
            have hx := congrArg boolOfDb (deq_iff_eq.mp (ha (dnOfNat x)))
            rw [unfolding_dnat_bridge n a (dnOfNat x), nat_roundtrip] at hx
            exact hx
        have hR := hK (natOfDn n) (fun x => boolOfDb (row (dnOfNat x))) hS'
        cases hR with
        | intro a ha =>
          refine DaoliKernelExport.Exists.mk (dnOfNat a) (fun d => ?_)
          have hx := ha (natOfDn d)
          dsimp only at hx
          rw [dnat_roundtrip] at hx
          have hx2 : boolOfDb (DaoliKernelExport.unfolding (DNat.succ n) (dnOfNat a) d) = boolOfDb (row d) := by
            rw [unfolding_dnat_bridge (DNat.succ n) (dnOfNat a) d, nat_roundtrip]
            exact hx
          exact deq_iff_eq.mpr (by
            calc DaoliKernelExport.unfolding (DNat.succ n) (dnOfNat a) d
                = dbOfBool (boolOfDb (DaoliKernelExport.unfolding (DNat.succ n) (dnOfNat a) d)) := (dbool_roundtrip _).symm
              _ = dbOfBool (boolOfDb (row d)) := congrArg dbOfBool hx2
              _ = row d := dbool_roundtrip _)
      · intro n
        have hC' := hC (natOfDn n)
        cases hC' with
        | intro a ha =>
          refine DaoliKernelExport.Exists.mk (dnOfNat a) (fun d => ?_)
          have hx := ha (natOfDn d)
          have hx2 : boolOfDb (DaoliKernelExport.unfolding (DNat.succ n) (dnOfNat a) d) =
              boolOfDb (bnot (DaoliKernelExport.unfolding n d d)) := by
            rw [unfolding_dnat_bridge (DNat.succ n) (dnOfNat a) d, nat_roundtrip, bnot_bridge,
                unfolding_dnat_bridge n d d]
            exact hx
          exact deq_iff_eq.mpr (by
            calc DaoliKernelExport.unfolding (DNat.succ n) (dnOfNat a) d
                = dbOfBool (boolOfDb (DaoliKernelExport.unfolding (DNat.succ n) (dnOfNat a) d)) := (dbool_roundtrip _).symm
              _ = dbOfBool (boolOfDb (bnot (DaoliKernelExport.unfolding n d d))) := congrArg dbOfBool hx2
              _ = bnot (DaoliKernelExport.unfolding n d d) := dbool_roundtrip _)

#print axioms gap_unsaid_wen_witness
#print axioms gap_unsaid_becoming_witness
#print axioms gap_unsaid_equiv
#print axioms fixed_of_complete_wen_witness
#print axioms fixed_of_complete_becoming_witness
#print axioms fixed_of_complete_equiv
#print axioms claims_incomplete_wen_witness
#print axioms claims_incomplete_becoming_witness
#print axioms claims_incomplete_equiv
#print axioms complete_iff_alike_wen_witness
#print axioms complete_iff_alike_becoming_witness
#print axioms complete_iff_alike_equiv
#print axioms unfolds_never_returns_wen_witness
#print axioms unfolds_never_returns_becoming_witness
#print axioms unfolds_never_returns_equiv
#print axioms unfolding_unfolds_wen_witness
#print axioms unfolding_unfolds_becoming_witness
#print axioms unfolding_unfolds_equiv

end WenCoreEquiv.P4Diagonal
