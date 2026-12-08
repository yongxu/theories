import Becoming.Kernel.Diagonal
import WenCoreExport.DeriveDiagonalExport

set_option autoImplicit false

namespace WenCoreEquiv.DeriveDiagonal

open DaoliKernelExport

universe u v

/-!
Pure `Init`-only (axiom-free, hole-free, zero propositional/functional extensionality) structural
equivalence bridge between `Becoming.Kernel.Diagonal` and
`WenCoreExport/DeriveDiagonalExport.lean` (`导/对角导.wen`, 18/18 theorems).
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
-- 4. All 18 Diagonal Equivalence Theorems (18/18 = 100%)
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

-- 3. Says.congr
def says_congr_wen_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop),
    (∀ a b c : β, rel a b → rel b c → rel a c) →
    ∀ (table : α → α → β) (r1 r2 : α → β),
      DaoliKernelExport.Says α β rel table r1 →
      (∀ x : α, rel (r1 x) (r2 x)) →
      DaoliKernelExport.Says α β rel table r2

def says_congr_becoming_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop),
    (∀ {a b c : β}, rel a b → rel b c → rel a c) →
    ∀ (table : α → α → β) (r1 r2 : α → β),
      Becoming.Kernel.Diagonal.Says rel table r1 →
      (∀ x : α, rel (r1 x) (r2 x)) →
      Becoming.Kernel.Diagonal.Says rel table r2

theorem says_congr_wen_witness : says_congr_wen_stmt.{u, v} :=
  fun rel hT table r1 r2 hS hR => DaoliKernelExport.Says.congr _ _ rel hT table r1 r2 hS hR

theorem says_congr_becoming_witness : says_congr_becoming_stmt.{u, v} :=
  fun {_ _} rel hT table r1 r2 hS hR =>
    @Becoming.Kernel.Diagonal.Says.congr _ _ rel (fun _ _ _ h1 h2 => hT h1 h2) table r1 r2 hS hR

theorem says_congr_equiv : says_congr_wen_stmt.{u, v} ↔ says_congr_becoming_stmt.{u, v} := by
  constructor
  · intro h α β rel hT table r1 r2 hS hR
    exact (says_iff rel table r2).mp
      (h rel (fun a b c => hT) table r1 r2 ((says_iff rel table r1).mpr hS) hR)
  · intro h α β rel hT table r1 r2 hS hR
    exact (says_iff rel table r2).mpr
      (h rel (fun {a b c} => hT a b c) table r1 r2 ((says_iff rel table r1).mp hS) hR)

-- 4. moves_not
def moves_not_wen_stmt : Prop :=
  DaoliKernelExport.Moves Prop (fun p q => DAnd (p → q) (q → p)) (fun p => p → DFalse)

def moves_not_becoming_stmt : Prop :=
  Becoming.Kernel.Diagonal.Moves Iff Not

theorem moves_not_wen_witness : moves_not_wen_stmt :=
  DaoliKernelExport.moves_not

theorem moves_not_becoming_witness : moves_not_becoming_stmt :=
  Becoming.Kernel.Diagonal.moves_not

theorem moves_not_equiv : moves_not_wen_stmt ↔ moves_not_becoming_stmt := by
  constructor
  · intro h p hp
    have h1 : DAnd (p → (p → DFalse)) ((p → DFalse) → p) :=
      dand_iff_and.mpr ⟨fun a b => False.elim (hp.mp a b), fun hnp => hp.mpr (fun ha => by cases hnp ha)⟩
    cases h p h1
  · intro h p hp
    have h1 : p ↔ ¬p := ⟨fun ha hna => (by cases hp.1 ha hna), fun hna => hp.2 (fun ha => False.elim (hna ha))⟩
    exact False.elim (h p h1)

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

-- 6. claims_gap
def claims_gap_wen_stmt : Prop :=
  ∀ {α : Type u} (table : α → α → Prop),
    DaoliKernelExport.Says α Prop (fun p q => DAnd (p → q) (q → p)) table (fun x => table x x → DFalse) → DFalse

def claims_gap_becoming_stmt : Prop :=
  ∀ {α : Type u} (table : α → α → Prop),
    Becoming.Kernel.Diagonal.Says Iff table (fun x => ¬table x x) → False

theorem claims_gap_wen_witness : claims_gap_wen_stmt.{u} :=
  fun table hS => DaoliKernelExport.claims_gap _ table hS

theorem claims_gap_becoming_witness : claims_gap_becoming_stmt.{u} :=
  fun {_} table hS => Becoming.Kernel.Diagonal.claims_gap table hS

theorem claims_gap_equiv : claims_gap_wen_stmt.{u} ↔ claims_gap_becoming_stmt.{u} := by
  constructor
  · intro h α table hS
    cases hS with
    | intro x hx =>
      have hF : DFalse := h table (DaoliKernelExport.Exists.mk x (fun y => by
        have hy := hx y
        exact dand_iff_and.mpr ⟨fun ht hnt => False.elim (hy.mp ht hnt), fun hnt => hy.mpr (fun ht => (by cases hnt ht))⟩))
      cases hF
  · intro h α table hS
    cases hS with
    | mk x hx =>
      refine False.elim (h table ⟨x, fun y => ?_⟩)
      have hy := dand_iff_and.mp (hx y)
      exact ⟨fun ht hnt => (by cases hy.left ht hnt), fun hnt => hy.2 (fun ht => False.elim (hnt ht))⟩

-- 7. alike_of_complete
def alike_of_complete_wen_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (table : α → α → β),
    (∀ row : α → β, DaoliKernelExport.Says α β (fun x y => DEq β x y) table row) →
    ∀ a b : β, (∀ z : β, Dec (DEq β z b)) → DEq β a b

def alike_of_complete_becoming_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (table : α → α → β),
    (∀ row : α → β, Becoming.Kernel.Diagonal.Says Eq table row) →
    ∀ a b : β, (∀ x y : β, Decidable (x = y)) → a = b

theorem alike_of_complete_wen_witness : alike_of_complete_wen_stmt.{u, v} :=
  fun table hC a b hD => DaoliKernelExport.alike_of_complete _ _ table hC b a hD

theorem alike_of_complete_becoming_witness : alike_of_complete_becoming_stmt.{u, v} :=
  fun {_ _} table hC a b hD =>
    Becoming.Kernel.Diagonal.alike_of_complete table hC b a (fun x => hD x b)

theorem alike_of_complete_equiv : alike_of_complete_wen_stmt.{u, v} ↔ alike_of_complete_becoming_stmt.{u, v} := by
  constructor
  · intro h α β table hC a b hD
    have hC' : ∀ row : α → β, DaoliKernelExport.Says α β (fun x y => DEq β x y) table row := fun row => by
      cases (says_iff Eq table row).mpr (hC row) with
      | mk x hx => exact DaoliKernelExport.Exists.mk x (fun y => deq_iff_eq.mpr (hx y))
    exact deq_iff_eq.mp (h table hC' a b (fun z => decOfDecidableEq hD z b))
  · intro h α β table hC a b hD
    exact deq_iff_eq.mpr (by
      cases hC (fun y => match decidableOfDec (hD (table y y)) with | isTrue _ => a | isFalse _ => b) with
      | mk x hx =>
        have hxx : DEq β (table x x) (match decidableOfDec (hD (table x x)) with | isTrue _ => a | isFalse _ => b) := hx x
        cases hEq : hD (table x x) with
        | isTrue htb =>
          have hf : (match decidableOfDec (hD (table x x)) with | isTrue _ => a | isFalse _ => b) = a :=
            congrArg (fun d => match decidableOfDec d with | isTrue _ => a | isFalse _ => b) hEq
          have h1 : table x x = b := deq_iff_eq.mp htb
          have h2 : table x x = a := by rw [← hf]; exact deq_iff_eq.mp hxx
          exact h2.symm.trans h1
        | isFalse hntb =>
          have hf : (match decidableOfDec (hD (table x x)) with | isTrue _ => a | isFalse _ => b) = b :=
            congrArg (fun d => match decidableOfDec d with | isTrue _ => a | isFalse _ => b) hEq
          have h2 : table x x = b := by rw [← hf]; exact deq_iff_eq.mp hxx
          cases hntb (deq_iff_eq.mpr h2))

-- 8. complete_of_alike
def complete_of_alike_wen_stmt : Prop :=
  ∀ {α : Type u} {β : Type v}, α → β →
    (∀ x y : β, DEq β x y) →
    DaoliKernelExport.Exists (α → α → β) (fun table =>
      ∀ row : α → β, DaoliKernelExport.Says α β (fun x y => DEq β x y) table row)

def complete_of_alike_becoming_stmt : Prop :=
  ∀ {α : Type u} {β : Type v}, α → β →
    (∀ x y : β, x = y) →
    _root_.Exists (fun table : α → α → β =>
      ∀ row : α → β, Becoming.Kernel.Diagonal.Says Eq table row)

theorem complete_of_alike_wen_witness : complete_of_alike_wen_stmt.{u, v} :=
  fun a0 b0 hA => DaoliKernelExport.complete_of_alike _ _ a0 b0 hA

theorem complete_of_alike_becoming_witness : complete_of_alike_becoming_stmt.{u, v} :=
  fun {_ _} a0 b0 hA => Becoming.Kernel.Diagonal.complete_of_alike a0 b0 hA

theorem complete_of_alike_equiv : complete_of_alike_wen_stmt.{u, v} ↔ complete_of_alike_becoming_stmt.{u, v} := by
  constructor
  · intro h α β a0 b0 hA
    cases h a0 b0 (fun x y => deq_iff_eq.mpr (hA x y)) with
    | mk table hT =>
      refine ⟨table, fun row => ?_⟩
      cases (says_iff (fun x y => DEq β x y) table row).mp (hT row) with
      | intro x hx => exact ⟨x, fun y => deq_iff_eq.mp (hx y)⟩
  · intro h α β a0 b0 hA
    cases h a0 b0 (fun x y => deq_iff_eq.mp (hA x y)) with
    | intro table hT =>
      refine DaoliKernelExport.Exists.mk table (fun row => ?_)
      cases hT row with
      | intro x hx => exact DaoliKernelExport.Exists.mk x (fun y => deq_iff_eq.mpr (hx y))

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

-- 10. Unfolds.keeps_on
def unfolds_keeps_on_wen_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (move : β → β)
    (seq : DNat → α → α → β),
    DaoliKernelExport.Unfolds α β rel move seq →
    ∀ (row : α → β) (j k : DNat),
      DaoliKernelExport.Says α β rel (seq j) row →
      DaoliKernelExport.Says α β rel (seq (dadd j k)) row

def unfolds_keeps_on_becoming_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (move : β → β)
    (seq : Nat → α → α → β),
    Becoming.Kernel.Diagonal.Unfolds rel move seq →
    ∀ (row : α → β) (j k : Nat),
      Becoming.Kernel.Diagonal.Says rel (seq j) row →
      Becoming.Kernel.Diagonal.Says rel (seq (j + k)) row

theorem unfolds_keeps_on_wen_witness : unfolds_keeps_on_wen_stmt.{u, v} :=
  fun rel move seq hU row j k hS => DaoliKernelExport.Unfolds.keeps_on _ _ rel move seq hU row j k hS

theorem unfolds_keeps_on_becoming_witness : unfolds_keeps_on_becoming_stmt.{u, v} :=
  fun {_ _} _ _ _ hU _ j k hS => Becoming.Kernel.Diagonal.Unfolds.keeps_on hU j k hS

theorem unfolds_keeps_on_equiv : unfolds_keeps_on_wen_stmt.{u, v} ↔ unfolds_keeps_on_becoming_stmt.{u, v} := by
  constructor
  · intro h α β rel move seq hU row j k hS
    have hU' : DaoliKernelExport.Unfolds α β rel move (seqToWen seq) :=
      (unfolds_seqToWen_iff rel move seq).mpr hU
    have hS' : DaoliKernelExport.Says α β rel (seqToWen seq (dnOfNat j)) row := by
      change DaoliKernelExport.Says α β rel (seq (natOfDn (dnOfNat j))) row
      rw [nat_roundtrip]
      exact (says_iff rel (seq j) row).mpr hS
    have hR := (says_iff rel (seqToWen seq (dadd (dnOfNat j) (dnOfNat k))) row).mp
      (h rel move (seqToWen seq) hU' row (dnOfNat j) (dnOfNat k) hS')
    change Becoming.Kernel.Diagonal.Says rel (seq (natOfDn (dadd (dnOfNat j) (dnOfNat k)))) row at hR
    rw [dadd_eq_add, nat_roundtrip, nat_roundtrip] at hR
    exact hR
  · intro h α β rel move seq hU row j k hS
    have hU' := (unfolds_iff rel move seq).mp hU
    have hS' : Becoming.Kernel.Diagonal.Says rel (seqToLean seq (natOfDn j)) row := by
      change Becoming.Kernel.Diagonal.Says rel (seq (dnOfNat (natOfDn j))) row
      rw [dnat_roundtrip]
      exact (says_iff rel (seq j) row).mp hS
    have hR := h rel move (seqToLean seq) hU' row (natOfDn j) (natOfDn k) hS'
    have hR' := (says_iff rel (seq (dnOfNat (natOfDn j + natOfDn k))) row).mpr hR
    rw [← dadd_eq_add, dnat_roundtrip] at hR'
    exact hR'

-- 11. Unfolds.incomplete
def unfolds_incomplete_wen_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (move : β → β)
    (seq : DNat → α → α → β),
    DaoliKernelExport.Unfolds α β rel move seq →
    DaoliKernelExport.Moves β rel move →
    ∀ (j : DNat),
      DaoliKernelExport.Says α β rel (seq j) (DaoliKernelExport.gap α β move (seq j)) → DFalse

def unfolds_incomplete_becoming_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (move : β → β)
    (seq : Nat → α → α → β),
    Becoming.Kernel.Diagonal.Unfolds rel move seq →
    Becoming.Kernel.Diagonal.Moves rel move →
    ∀ (j : Nat),
      Becoming.Kernel.Diagonal.Says rel (seq j) (Becoming.Kernel.Diagonal.gap move (seq j)) → False

theorem unfolds_incomplete_wen_witness : unfolds_incomplete_wen_stmt.{u, v} :=
  fun rel move seq hU hM j hS => DaoliKernelExport.Unfolds.incomplete _ _ rel move seq hU hM j hS

theorem unfolds_incomplete_becoming_witness : unfolds_incomplete_becoming_stmt.{u, v} :=
  fun {_ _} _ _ _ hU hM j hS => Becoming.Kernel.Diagonal.Unfolds.incomplete hU hM j hS

theorem unfolds_incomplete_equiv : unfolds_incomplete_wen_stmt.{u, v} ↔ unfolds_incomplete_becoming_stmt.{u, v} := by
  constructor
  · intro h α β rel move seq hU hM j hS
    have hU' := (unfolds_seqToWen_iff rel move seq).mpr hU
    have hS' : DaoliKernelExport.Says α β rel (seqToWen seq (dnOfNat j))
        (DaoliKernelExport.gap α β move (seqToWen seq (dnOfNat j))) := by
      change DaoliKernelExport.Says α β rel (seq (natOfDn (dnOfNat j)))
        (Becoming.Kernel.Diagonal.gap move (seq (natOfDn (dnOfNat j))))
      rw [nat_roundtrip]
      exact (says_iff rel (seq j) (Becoming.Kernel.Diagonal.gap move (seq j))).mpr hS
    cases h rel move (seqToWen seq) hU' ((moves_iff rel move).mpr hM) (dnOfNat j) hS'
  · intro h α β rel move seq hU hM j hS
    have hU' := (unfolds_iff rel move seq).mp hU
    have hS' : Becoming.Kernel.Diagonal.Says rel (seqToLean seq (natOfDn j))
        (Becoming.Kernel.Diagonal.gap move (seqToLean seq (natOfDn j))) := by
      change Becoming.Kernel.Diagonal.Says rel (seq (dnOfNat (natOfDn j)))
        (DaoliKernelExport.gap α β move (seq (dnOfNat (natOfDn j))))
      rw [dnat_roundtrip]
      exact (says_iff rel (seq j) (DaoliKernelExport.gap α β move (seq j))).mp hS
    exact False.elim (h rel move (seqToLean seq) hU' ((moves_iff rel move).mp hM) (natOfDn j) hS')

-- 12. Unfolds.gap_new
def unfolds_gap_new_wen_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (move : β → β)
    (seq : DNat → α → α → β),
    DaoliKernelExport.Unfolds α β rel move seq →
    DaoliKernelExport.Moves β rel move →
    ∀ (j k : DNat),
      DaoliKernelExport.Says α β rel (seq j) (DaoliKernelExport.gap α β move (seq (dadd j k))) → DFalse

def unfolds_gap_new_becoming_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (move : β → β)
    (seq : Nat → α → α → β),
    Becoming.Kernel.Diagonal.Unfolds rel move seq →
    Becoming.Kernel.Diagonal.Moves rel move →
    ∀ (j k : Nat),
      Becoming.Kernel.Diagonal.Says rel (seq j) (Becoming.Kernel.Diagonal.gap move (seq (j + k))) → False

theorem unfolds_gap_new_wen_witness : unfolds_gap_new_wen_stmt.{u, v} :=
  fun rel move seq hU hM j k hS => DaoliKernelExport.Unfolds.gap_new _ _ rel move seq hU hM j k hS

theorem unfolds_gap_new_becoming_witness : unfolds_gap_new_becoming_stmt.{u, v} :=
  fun {_ _} _ _ _ hU hM j k hS => Becoming.Kernel.Diagonal.Unfolds.gap_new hU hM j k hS

theorem unfolds_gap_new_equiv : unfolds_gap_new_wen_stmt.{u, v} ↔ unfolds_gap_new_becoming_stmt.{u, v} := by
  constructor
  · intro h α β rel move seq hU hM j k hS
    have hU' := (unfolds_seqToWen_iff rel move seq).mpr hU
    have hS' : DaoliKernelExport.Says α β rel (seqToWen seq (dnOfNat j))
        (DaoliKernelExport.gap α β move (seqToWen seq (dadd (dnOfNat j) (dnOfNat k)))) := by
      change DaoliKernelExport.Says α β rel (seq (natOfDn (dnOfNat j)))
        (Becoming.Kernel.Diagonal.gap move (seq (natOfDn (dadd (dnOfNat j) (dnOfNat k)))))
      rw [dadd_eq_add, nat_roundtrip, nat_roundtrip]
      exact (says_iff rel (seq j) (Becoming.Kernel.Diagonal.gap move (seq (j + k)))).mpr hS
    cases h rel move (seqToWen seq) hU' ((moves_iff rel move).mpr hM) (dnOfNat j) (dnOfNat k) hS'
  · intro h α β rel move seq hU hM j k hS
    have hU' := (unfolds_iff rel move seq).mp hU
    have hS' : Becoming.Kernel.Diagonal.Says rel (seqToLean seq (natOfDn j))
        (Becoming.Kernel.Diagonal.gap move (seqToLean seq (natOfDn j + natOfDn k))) := by
      change Becoming.Kernel.Diagonal.Says rel (seq (dnOfNat (natOfDn j)))
        (DaoliKernelExport.gap α β move (seq (dnOfNat (natOfDn j + natOfDn k))))
      rw [← dadd_eq_add, dnat_roundtrip, dnat_roundtrip]
      exact (says_iff rel (seq j) (DaoliKernelExport.gap α β move (seq (dadd j k)))).mp hS
    exact False.elim (h rel move (seqToLean seq) hU' ((moves_iff rel move).mp hM) (natOfDn j) (natOfDn k) hS')

-- 13. Unfolds.gaps_differ
def unfolds_gaps_differ_wen_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (move : β → β)
    (seq : DNat → α → α → β),
    DaoliKernelExport.Unfolds α β rel move seq →
    DaoliKernelExport.Moves β rel move →
    (∀ a b c : β, rel a b → rel b c → rel a c) →
    ∀ (j k : DNat),
      (∀ x : α, rel (DaoliKernelExport.gap α β move (seq j) x)
        (DaoliKernelExport.gap α β move (seq (dadd (DNat.succ j) k)) x)) → DFalse

def unfolds_gaps_differ_becoming_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} (rel : β → β → Prop) (move : β → β)
    (seq : Nat → α → α → β),
    Becoming.Kernel.Diagonal.Unfolds rel move seq →
    Becoming.Kernel.Diagonal.Moves rel move →
    (∀ {a b c : β}, rel a b → rel b c → rel a c) →
    ∀ (j k : Nat),
      (∀ x : α, rel (Becoming.Kernel.Diagonal.gap move (seq j) x)
        (Becoming.Kernel.Diagonal.gap move (seq (j + 1 + k)) x)) → False

theorem unfolds_gaps_differ_wen_witness : unfolds_gaps_differ_wen_stmt.{u, v} :=
  fun rel move seq hU hM hT j k hEq =>
    DaoliKernelExport.Unfolds.gaps_differ _ _ rel move seq hU hM hT j k hEq

theorem unfolds_gaps_differ_becoming_witness : unfolds_gaps_differ_becoming_stmt.{u, v} :=
  fun {_ _} _ _ _ hU hM hT j k hEq =>
    Becoming.Kernel.Diagonal.Unfolds.gaps_differ hU hM (fun _ _ _ h1 h2 => hT h1 h2) j k hEq

theorem unfolds_gaps_differ_equiv : unfolds_gaps_differ_wen_stmt.{u, v} ↔ unfolds_gaps_differ_becoming_stmt.{u, v} := by
  constructor
  · intro h α β rel move seq hU hM hT j k hEq
    have hU' := (unfolds_seqToWen_iff rel move seq).mpr hU
    have hEq' : ∀ x : α, rel (DaoliKernelExport.gap α β move (seqToWen seq (dnOfNat j)) x)
        (DaoliKernelExport.gap α β move (seqToWen seq (dadd (DNat.succ (dnOfNat j)) (dnOfNat k))) x) := by
      intro x
      change rel (Becoming.Kernel.Diagonal.gap move (seq (natOfDn (dnOfNat j))) x)
        (Becoming.Kernel.Diagonal.gap move (seq (natOfDn (dadd (DNat.succ (dnOfNat j)) (dnOfNat k)))) x)
      rw [dadd_eq_add]
      change rel (Becoming.Kernel.Diagonal.gap move (seq (natOfDn (dnOfNat j))) x)
        (Becoming.Kernel.Diagonal.gap move (seq (natOfDn (dnOfNat j) + 1 + natOfDn (dnOfNat k))) x)
      rw [nat_roundtrip, nat_roundtrip]
      exact hEq x
    cases h rel move (seqToWen seq) hU' ((moves_iff rel move).mpr hM) (fun a b c => hT) (dnOfNat j) (dnOfNat k) hEq'
  · intro h α β rel move seq hU hM hT j k hEq
    have hU' := (unfolds_iff rel move seq).mp hU
    have hEq' : ∀ x : α, rel (Becoming.Kernel.Diagonal.gap move (seqToLean seq (natOfDn j)) x)
        (Becoming.Kernel.Diagonal.gap move (seqToLean seq (natOfDn j + 1 + natOfDn k)) x) := by
      intro x
      change rel (DaoliKernelExport.gap α β move (seq (dnOfNat (natOfDn j))) x)
        (DaoliKernelExport.gap α β move (seq (dnOfNat (natOfDn (DNat.succ j) + natOfDn k))) x)
      rw [← dadd_eq_add, dnat_roundtrip, dnat_roundtrip]
      exact hEq x
    exact False.elim (h rel move (seqToLean seq) hU' ((moves_iff rel move).mp hM) (fun {a b c} => hT a b c) (natOfDn j) (natOfDn k) hEq')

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

-- 15. unfolding_fresh
def unfolding_fresh_wen_stmt : Prop :=
  ∀ (n a : DNat), DaoliKernelExport.Le (DNat.succ n) a →
    ∀ x : DNat, DEq DBool (DaoliKernelExport.unfolding n a x) DBool.bfalse

def unfolding_fresh_becoming_stmt : Prop :=
  ∀ {n a x : Nat}, n < a → Becoming.Kernel.Diagonal.unfolding n a x = false

theorem unfolding_fresh_wen_witness : unfolding_fresh_wen_stmt :=
  fun n a h x => DaoliKernelExport.unfolding_fresh n a h x

theorem unfolding_fresh_becoming_witness : unfolding_fresh_becoming_stmt :=
  fun {n a x} h => Becoming.Kernel.Diagonal.unfolding_fresh n a h x

theorem unfolding_fresh_equiv : unfolding_fresh_wen_stmt ↔ unfolding_fresh_becoming_stmt := by
  constructor
  · intro h n a x hLt
    have hLe : DaoliKernelExport.Le (DNat.succ (dnOfNat n)) (dnOfNat a) :=
      dnatLe_of_natLe hLt
    have hEq := deq_iff_eq.mp (h (dnOfNat n) (dnOfNat a) hLe (dnOfNat x))
    rw [← unfolding_bridge n a x]
    exact congrArg boolOfDb hEq
  · intro h n a hLe x
    have hLt : natOfDn n < natOfDn a := natLe_of_dnatLe hLe
    have hEq := @h (natOfDn n) (natOfDn a) (natOfDn x) hLt
    rw [← unfolding_dnat_bridge n a x] at hEq
    exact deq_iff_eq.mpr (by
      calc DaoliKernelExport.unfolding n a x = dbOfBool (boolOfDb (DaoliKernelExport.unfolding n a x)) :=
             (dbool_roundtrip _).symm
           _ = dbOfBool false := congrArg dbOfBool hEq)

-- 16. unfolding_zero
def unfolding_zero_wen_stmt : Prop :=
  ∀ (n x : DNat), DEq DBool (DaoliKernelExport.unfolding n DNat.zero x) DBool.bfalse

def unfolding_zero_becoming_stmt : Prop :=
  ∀ {n x : Nat}, Becoming.Kernel.Diagonal.unfolding n 0 x = false

theorem unfolding_zero_wen_witness : unfolding_zero_wen_stmt :=
  fun n x => DaoliKernelExport.unfolding_zero n x

theorem unfolding_zero_becoming_witness : unfolding_zero_becoming_stmt :=
  fun {n x} => Becoming.Kernel.Diagonal.unfolding_zero n x

theorem unfolding_zero_equiv : unfolding_zero_wen_stmt ↔ unfolding_zero_becoming_stmt := by
  constructor
  · intro h n x
    have hEq := deq_iff_eq.mp (h (dnOfNat n) (dnOfNat x))
    rw [← unfolding_bridge n 0 x]
    exact congrArg boolOfDb hEq
  · intro h n x
    have hEq : Becoming.Kernel.Diagonal.unfolding (natOfDn n) (natOfDn DNat.zero) (natOfDn x) = false :=
      @h (natOfDn n) (natOfDn x)
    rw [← unfolding_dnat_bridge n DNat.zero x] at hEq
    exact deq_iff_eq.mpr (by
      calc DaoliKernelExport.unfolding n DNat.zero x =
             dbOfBool (boolOfDb (DaoliKernelExport.unfolding n DNat.zero x)) := (dbool_roundtrip _).symm
           _ = dbOfBool false := congrArg dbOfBool hEq)

-- 17. flip_moves
def flip_moves_wen_stmt : Prop :=
  DaoliKernelExport.Moves DBool (fun x y => DEq DBool x y) bnot

def flip_moves_becoming_stmt : Prop :=
  Becoming.Kernel.Diagonal.Moves Eq Bool.not

theorem flip_moves_wen_witness : flip_moves_wen_stmt :=
  DaoliKernelExport.flip_moves

theorem flip_moves_becoming_witness : flip_moves_becoming_stmt :=
  Becoming.Kernel.Diagonal.flip_moves

theorem flip_moves_equiv : flip_moves_wen_stmt ↔ flip_moves_becoming_stmt := by
  constructor
  · intro h b hEq
    cases b with
    | false =>
      have hf : DEq DBool DBool.bfalse (bnot DBool.bfalse) := deq_iff_eq.mpr (congrArg dbOfBool hEq)
      cases h DBool.bfalse hf
    | true =>
      have ht : DEq DBool DBool.btrue (bnot DBool.btrue) := deq_iff_eq.mpr (congrArg dbOfBool hEq)
      cases h DBool.btrue ht
  · intro h b hEq
    have hEq' := deq_iff_eq.mp hEq
    cases b with
    | bfalse => exact False.elim (h false (congrArg boolOfDb hEq'))
    | btrue => exact False.elim (h true (congrArg boolOfDb hEq'))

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
#print axioms says_congr_wen_witness
#print axioms says_congr_becoming_witness
#print axioms says_congr_equiv
#print axioms moves_not_wen_witness
#print axioms moves_not_becoming_witness
#print axioms moves_not_equiv
#print axioms claims_incomplete_wen_witness
#print axioms claims_incomplete_becoming_witness
#print axioms claims_incomplete_equiv
#print axioms claims_gap_wen_witness
#print axioms claims_gap_becoming_witness
#print axioms claims_gap_equiv
#print axioms alike_of_complete_wen_witness
#print axioms alike_of_complete_becoming_witness
#print axioms alike_of_complete_equiv
#print axioms complete_of_alike_wen_witness
#print axioms complete_of_alike_becoming_witness
#print axioms complete_of_alike_equiv
#print axioms complete_iff_alike_wen_witness
#print axioms complete_iff_alike_becoming_witness
#print axioms complete_iff_alike_equiv
#print axioms unfolds_keeps_on_wen_witness
#print axioms unfolds_keeps_on_becoming_witness
#print axioms unfolds_keeps_on_equiv
#print axioms unfolds_incomplete_wen_witness
#print axioms unfolds_incomplete_becoming_witness
#print axioms unfolds_incomplete_equiv
#print axioms unfolds_gap_new_wen_witness
#print axioms unfolds_gap_new_becoming_witness
#print axioms unfolds_gap_new_equiv
#print axioms unfolds_gaps_differ_wen_witness
#print axioms unfolds_gaps_differ_becoming_witness
#print axioms unfolds_gaps_differ_equiv
#print axioms unfolds_never_returns_wen_witness
#print axioms unfolds_never_returns_becoming_witness
#print axioms unfolds_never_returns_equiv
#print axioms unfolding_fresh_wen_witness
#print axioms unfolding_fresh_becoming_witness
#print axioms unfolding_fresh_equiv
#print axioms unfolding_zero_wen_witness
#print axioms unfolding_zero_becoming_witness
#print axioms unfolding_zero_equiv
#print axioms flip_moves_wen_witness
#print axioms flip_moves_becoming_witness
#print axioms flip_moves_equiv
#print axioms unfolding_unfolds_wen_witness
#print axioms unfolding_unfolds_becoming_witness
#print axioms unfolding_unfolds_equiv

end WenCoreEquiv.DeriveDiagonal
