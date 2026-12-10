import Becoming.Kernel.PredicateIteration
import WenCoreExport.DerivePredIterExport

set_option autoImplicit false

namespace WenCoreEquiv.DerivePredIter

open DaoliKernelExport

universe u

/-!
Pure `Init`-only (axiom-free, hole-free, zero `propext`/`funext`/`simp`) equivalence bridge
between `Becoming.Kernel.PredicateIteration` (`Becoming.Iteration`, `Becoming.remove_mem`,
`Becoming.gather_listed`) and `WenCoreExport/DerivePredIterExport.lean` (`导/迭核导.wen`, 26/26 theorems).
-/

-- ============================================================================
-- 1. Core Data & Structural Bridges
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

theorem dtrue_iff_true : DTrue ↔ True :=
  ⟨fun _ => True.intro, fun _ => DTrue.intro⟩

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

theorem gfp_iff {S : Type u} (Φ : (S → Prop) → S → Prop) (x : S) :
    Gfp.{u} S Φ x ↔ Becoming.Kernel.Modal.Gfp Φ x :=
  ⟨fun h => let ⟨K, hK⟩ := (dexists_iff_exists _).mp h; let ⟨hP, hKx⟩ := (dand_iff_and _ _).mp hK; ⟨K, hP, hKx⟩,
   fun ⟨K, hP, hKx⟩ => DaoliKernelExport.Exists.mk K ((dand_iff_and _ _).mpr ⟨hP, hKx⟩)⟩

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

theorem iter_len_leanToList_iff {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop}
    (hMono : MonotoneStep.{u} S Φ) (xs : _root_.List S) (y : S) :
    iter.{u} S Φ V₀ (length.{u} S (leanToList xs)) y ↔ Becoming.Iteration.iter Φ V₀ xs.length y := by
  rw [length_leanToList_dn]
  exact @iter_dn_iff.{u} S Φ V₀ hMono xs.length y

theorem iter_len_listToLean_iff {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop}
    (hMono : MonotoneStep.{u} S Φ) (xs : DaoliKernelExport.List.{u} S) (y : S) :
    iter.{u} S Φ V₀ (length.{u} S xs) y ↔ Becoming.Iteration.iter Φ V₀ (listToLean xs).length y := by
  rw [← length_listToLean]
  exact @iter_nat_iff.{u} S Φ V₀ hMono (length.{u} S xs) y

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

noncomputable def monoToLean {S : Type u} {Φ : (S → Prop) → S → Prop}
    (h : MonotoneStep.{u} S Φ) : Becoming.Iteration.MonotoneStep Φ :=
  fun {_ _} hxy => h _ _ hxy

noncomputable def monoToWen {S : Type u} {Φ : (S → Prop) → S → Prop}
    (h : Becoming.Iteration.MonotoneStep Φ) : MonotoneStep.{u} S Φ :=
  fun X Y hxy => @h X Y hxy

-- ============================================================================
-- 2. Section 1: Core List & Falling Iteration (14 theorems)
-- ============================================================================

-- (1) remove_mem

def remove_mem_wen_stmt : Prop :=
  ∀ (X : Type u) (l : DaoliKernelExport.List.{u} X) (x : X),
    Mem.{u} X x l → DaoliKernelExport.Exists.{u + 1} (DaoliKernelExport.List.{u} X) fun l' =>
      DAnd (DEq.{1} DNat (DNat.succ (length.{u} X l')) (length.{u} X l))
           (∀ y, Mem.{u} X y l → DOr (DEq.{u + 1} X y x) (Mem.{u} X y l'))

def remove_mem_becoming_stmt : Prop :=
  ∀ {X : Type u} {l : _root_.List X} {x : X},
    x ∈ l → ∃ l' : _root_.List X, l'.length + 1 = l.length ∧ ∀ y, y ∈ l → y = x ∨ y ∈ l'

theorem remove_mem_wen_witness : remove_mem_wen_stmt.{u} :=
  @DaoliKernelExport.remove_mem.{u}

theorem remove_mem_becoming_witness : remove_mem_becoming_stmt.{u} :=
  fun {_ _ _} h => Becoming.remove_mem h

theorem remove_mem_equiv : remove_mem_wen_stmt.{u} ↔ remove_mem_becoming_stmt.{u} := by
  constructor
  · intro hWen X l x hx
    have ⟨l', hl'⟩ := (dexists_iff_exists _).mp (hWen X (leanToList l) x ((mem_leanToList_iff x l).mpr hx))
    have ⟨hLen, hRest⟩ := (dand_iff_and _ _).mp hl'
    have hLen' : (listToLean l').length + 1 = l.length := by
      have h0 := congrArg natOfDn ((deq_iff_eq _ _).mp hLen)
      change natOfDn (length.{u} X l') + 1 = natOfDn (length.{u} X (leanToList l)) at h0
      rw [length_listToLean, length_leanToList] at h0
      exact h0
    refine ⟨listToLean l', hLen', fun y hy => ?_⟩
    cases (dor_iff_or _ _).mp (hRest y ((mem_leanToList_iff y l).mpr hy)) with
    | inl hEq => exact Or.inl ((deq_iff_eq _ _).mp hEq)
    | inr hMem => exact Or.inr ((mem_listToLean_iff y l').mp hMem)
  · intro hBec X l x hx
    have ⟨l', hLen, hRest⟩ := hBec ((mem_listToLean_iff x l).mp hx)
    refine DaoliKernelExport.Exists.mk (leanToList l') ((dand_iff_and _ _).mpr ⟨?_, fun y hy => ?_⟩)
    · apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      change natOfDn (length.{u} X (leanToList l')) + 1 = natOfDn (length.{u} X l)
      rw [length_leanToList, length_listToLean]
      exact hLen
    · apply (dor_iff_or _ _).mpr
      cases hRest y ((mem_listToLean_iff y l).mp hy) with
      | inl hEq => exact Or.inl ((deq_iff_eq _ _).mpr hEq)
      | inr hMem => exact Or.inr ((mem_leanToList_iff y l').mpr hMem)

-- (2) gather_listed

def gather_listed_wen_stmt : Prop :=
  ∀ (A : Type u) (D : A → Prop) (G : Prop) (members : DaoliKernelExport.List.{u} A),
    (∀ a, Mem.{u} A a members → (D a → G) → G) →
    ((∀ a, Mem.{u} A a members → D a) → G) → G

def gather_listed_becoming_stmt : Prop :=
  ∀ {A : Type u} {D : A → Prop} {G : Prop} (members : _root_.List A),
    (∀ a, a ∈ members → (D a → G) → G) → ((∀ a, a ∈ members → D a) → G) → G

theorem gather_listed_wen_witness : gather_listed_wen_stmt.{u} :=
  @DaoliKernelExport.gather_listed.{u}

theorem gather_listed_becoming_witness : gather_listed_becoming_stmt.{u} :=
  fun {_ _ _} members each finish => Becoming.gather_listed members each finish

theorem gather_listed_equiv : gather_listed_wen_stmt.{u} ↔ gather_listed_becoming_stmt.{u} :=
  ⟨fun hWen A D G members each finish =>
    hWen A D G (leanToList members)
      (fun a ha => each a ((mem_leanToList_iff a members).mp ha))
      (fun hAll => finish fun a ha => hAll a ((mem_leanToList_iff a members).mpr ha)),
   fun hBec _ _ _ members each finish =>
    hBec (listToLean members)
      (fun a ha => each a ((mem_listToLean_iff a members).mpr ha))
      (fun hAll => finish fun a ha => hAll a ((mem_listToLean_iff a members).mp ha))⟩

-- (3) iter_iff_stages

def iter_iff_stages_wen_stmt : Prop :=
  ∀ (T : Type u) (Φ : (T → Prop) → T → Prop) (start : T → Prop) (stage : DNat → T → Prop),
    MonotoneStep.{u} T Φ →
    (∀ z, DAnd (start z → stage DNat.zero z) (stage DNat.zero z → start z)) →
    (∀ n z, DAnd (Φ (stage n) z → stage (DNat.succ n) z) (stage (DNat.succ n) z → Φ (stage n) z)) →
    ∀ n z, DAnd (iter.{u} T Φ start n z → stage n z) (stage n z → iter.{u} T Φ start n z)

def iter_iff_stages_becoming_stmt : Prop :=
  ∀ {T : Type u} {Φ : (T → Prop) → T → Prop} {start : T → Prop} {stage : Nat → T → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    (∀ z, start z ↔ stage 0 z) →
    (∀ n z, Φ (stage n) z ↔ stage (n + 1) z) →
    ∀ n z, Becoming.Iteration.iter Φ start n z ↔ stage n z

theorem iter_iff_stages_wen_witness : iter_iff_stages_wen_stmt.{u} :=
  @DaoliKernelExport.iter_iff_stages.{u}

theorem iter_iff_stages_becoming_witness : iter_iff_stages_becoming_stmt.{u} :=
  fun {_ _ _ _} hMono hZ hN n z => Becoming.Iteration.iter_iff_stages hMono hZ hN n z

theorem iter_iff_stages_equiv : iter_iff_stages_wen_stmt.{u} ↔ iter_iff_stages_becoming_stmt.{u} := by
  constructor
  · intro hWen T Φ start stage hMono0 hZ hN n z
    let hMono := monoToWen hMono0
    have hRaw := (dand_iff_and _ _).mp
      (hWen T Φ start (fun k t => stage (natOfDn k) t) hMono
        (fun w => (dand_iff_and _ _).mpr ⟨(hZ w).mp, (hZ w).mpr⟩)
        (fun k w => (dand_iff_and _ _).mpr ⟨(hN (natOfDn k) w).mp, (hN (natOfDn k) w).mpr⟩)
        (dnOfNat n) z)
    have hIt := @iter_dn_iff.{u} T Φ start hMono n z
    rw [nat_roundtrip] at hRaw
    exact ⟨fun h => hRaw.1 (hIt.mpr h), fun h => hIt.mp (hRaw.2 h)⟩
  · intro hBec T Φ start stage hMono hZ hN n z
    have hRaw := @hBec T Φ start (fun k t => stage (dnOfNat k) t) (monoToLean hMono)
      (fun w => ⟨((dand_iff_and _ _).mp (hZ w)).1, ((dand_iff_and _ _).mp (hZ w)).2⟩)
      (fun k w => ⟨((dand_iff_and _ _).mp (hN (dnOfNat k) w)).1, ((dand_iff_and _ _).mp (hN (dnOfNat k) w)).2⟩)
      (natOfDn n) z
    have hIt := @iter_nat_iff.{u} T Φ start hMono n z
    rw [dnat_roundtrip] at hRaw
    exact (dand_iff_and _ _).mpr ⟨fun h => hRaw.mp (hIt.mp h), fun h => hIt.mpr (hRaw.mpr h)⟩

-- (4) iter_pred

def iter_pred_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ n y, iter.{u} S Φ V₀ (DNat.succ n) y → iter.{u} S Φ V₀ n y

def iter_pred_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ n y, Becoming.Iteration.iter Φ V₀ (n + 1) y → Becoming.Iteration.iter Φ V₀ n y

theorem iter_pred_wen_witness : iter_pred_wen_stmt.{u} :=
  @DaoliKernelExport.iter_pred.{u}

theorem iter_pred_becoming_witness : iter_pred_becoming_stmt.{u} :=
  fun {_ _ _} hMono hStart n y h => Becoming.Iteration.iter_pred hMono hStart n y h

theorem iter_pred_equiv : iter_pred_wen_stmt.{u} ↔ iter_pred_becoming_stmt.{u} :=
  ⟨fun hWen S Φ V₀ hMono0 hStart n y h =>
    (iter_dn_iff (monoToWen hMono0) n y).mp (hWen S Φ V₀ (monoToWen hMono0) hStart (dnOfNat n) y ((iter_dn_iff (monoToWen hMono0) (n + 1) y).mpr h)),
   fun hBec _ _ _ hMono hStart n y h =>
    (iter_nat_iff hMono n y).mpr (hBec (monoToLean hMono) hStart (natOfDn n) y ((iter_nat_iff hMono (DNat.succ n) y).mp h))⟩

-- (5) prefixed_above_iter

def prefixed_above_iter_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → ∀ K : S → Prop, (∀ y, V₀ y → K y) → (∀ y, Φ K y → K y) →
    ∀ n y, iter.{u} S Φ V₀ n y → K y

def prefixed_above_iter_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → ∀ {K : S → Prop}, (∀ y, V₀ y → K y) → (∀ y, Φ K y → K y) →
    ∀ n y, Becoming.Iteration.iter Φ V₀ n y → K y

theorem prefixed_above_iter_wen_witness : prefixed_above_iter_wen_stmt.{u} :=
  @DaoliKernelExport.prefixed_above_iter.{u}

theorem prefixed_above_iter_becoming_witness : prefixed_above_iter_becoming_stmt.{u} :=
  fun {_ _ _} hMono {_} hAbv hPre n y h => Becoming.Iteration.prefixed_above_iter hMono hAbv hPre n y h

theorem prefixed_above_iter_equiv :
    prefixed_above_iter_wen_stmt.{u} ↔ prefixed_above_iter_becoming_stmt.{u} :=
  ⟨fun hWen S Φ V₀ hMono0 K hAbv hPre n y h =>
    hWen S Φ V₀ (monoToWen hMono0) K hAbv hPre (dnOfNat n) y ((iter_dn_iff (monoToWen hMono0) n y).mpr h),
   fun hBec _ _ _ hMono _ hAbv hPre n y h =>
    hBec (monoToLean hMono) hAbv hPre (natOfDn n) y ((iter_nat_iff hMono n y).mp h)⟩

-- (6) iter_within

def iter_within_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ n y, iter.{u} S Φ V₀ n y → V₀ y

def iter_within_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ n y, Becoming.Iteration.iter Φ V₀ n y → V₀ y

theorem iter_within_wen_witness : iter_within_wen_stmt.{u} :=
  @DaoliKernelExport.iter_within.{u}

theorem iter_within_becoming_witness : iter_within_becoming_stmt.{u} :=
  fun {_ _ _} hMono hStart n y h => Becoming.Iteration.iter_within hMono hStart n y h

theorem iter_within_equiv : iter_within_wen_stmt.{u} ↔ iter_within_becoming_stmt.{u} :=
  ⟨fun hWen S Φ V₀ hMono0 hStart n y h =>
    hWen S Φ V₀ (monoToWen hMono0) hStart (dnOfNat n) y ((iter_dn_iff (monoToWen hMono0) n y).mpr h),
   fun hBec _ _ _ hMono hStart n y h =>
    hBec (monoToLean hMono) hStart (natOfDn n) y ((iter_nat_iff hMono n y).mp h)⟩

-- (7) extend_at_places

def extend_at_places_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ (n : DNat) (left : DaoliKernelExport.List.{u} S),
      DEq.{1} DNat (length.{u} S left) n →
      (∀ z, V₀ z → DOr (Mem.{u} S z left) (iter.{u} S Φ V₀ (DNat.succ n) z)) →
      ∀ y, iter.{u} S Φ V₀ n y → iter.{u} S Φ V₀ (DNat.succ n) y

def extend_at_places_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ (n : Nat) (left : _root_.List S),
      left.length = n →
      (∀ z, V₀ z → z ∈ left ∨ Becoming.Iteration.iter Φ V₀ (n + 1) z) →
      ∀ y, Becoming.Iteration.iter Φ V₀ n y → Becoming.Iteration.iter Φ V₀ (n + 1) y

theorem extend_at_places_wen_witness : extend_at_places_wen_stmt.{u} :=
  @DaoliKernelExport.extend_at_places.{u}

theorem extend_at_places_becoming_witness : extend_at_places_becoming_stmt.{u} :=
  fun {_ _ _} hMono hStart n left hLen hCov y h =>
    Becoming.Iteration.extend_at_places hMono hStart n left hLen hCov y h

theorem extend_at_places_equiv :
    extend_at_places_wen_stmt.{u} ↔ extend_at_places_becoming_stmt.{u} := by
  constructor
  · intro hWen S Φ V₀ hMono0 hStart n left hLen hCov y h
    let hMono := monoToWen hMono0
    have hLen' : DEq.{1} DNat (length.{u} S (leanToList left)) (dnOfNat n) := by
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      rw [length_leanToList, nat_roundtrip]
      exact hLen
    have hCov' : ∀ z, V₀ z → DOr (Mem.{u} S z (leanToList left)) (iter.{u} S Φ V₀ (DNat.succ (dnOfNat n)) z) := by
      intro z hz
      apply (dor_iff_or _ _).mpr
      cases hCov z hz with
      | inl hm => exact Or.inl ((mem_leanToList_iff z left).mpr hm)
      | inr hi => exact Or.inr ((iter_dn_iff hMono (n + 1) z).mpr hi)
    exact (iter_dn_iff hMono (n + 1) y).mp
      (hWen S Φ V₀ hMono hStart (dnOfNat n) (leanToList left) hLen' hCov' y ((iter_dn_iff hMono n y).mpr h))
  · intro hBec S Φ V₀ hMono hStart n left hLen hCov y h
    have hLen' : (listToLean left).length = natOfDn n := by
      rw [← length_listToLean]
      exact congrArg natOfDn ((deq_iff_eq _ _).mp hLen)
    have hCov' : ∀ z, V₀ z → z ∈ listToLean left ∨ Becoming.Iteration.iter Φ V₀ (natOfDn n + 1) z := by
      intro z hz
      cases (dor_iff_or _ _).mp (hCov z hz) with
      | inl hm => exact Or.inl ((mem_listToLean_iff z left).mp hm)
      | inr hi => exact Or.inr ((iter_nat_iff hMono (DNat.succ n) z).mp hi)
    exact (iter_nat_iff hMono (DNat.succ n) y).mpr
      (hBec (monoToLean hMono) hStart (natOfDn n) (listToLean left) hLen' hCov' y ((iter_nat_iff hMono n y).mp h))

-- (8) iter_persists

def iter_persists_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ all : DaoliKernelExport.List.{u} S, (∀ x, V₀ x → Mem.{u} S x all) →
    ∀ y, iter.{u} S Φ V₀ (length.{u} S all) y → iter.{u} S Φ V₀ (DNat.succ (length.{u} S all)) y

def iter_persists_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) →
    ∀ {y}, Becoming.Iteration.iter Φ V₀ all.length y → Becoming.Iteration.iter Φ V₀ (all.length + 1) y

theorem iter_persists_wen_witness : iter_persists_wen_stmt.{u} :=
  @DaoliKernelExport.iter_persists.{u}

theorem iter_persists_becoming_witness : iter_persists_becoming_stmt.{u} :=
  fun {_ _ _} hMono hStart {_} within {_} h => Becoming.Iteration.iter_persists hMono hStart within h

theorem iter_persists_equiv : iter_persists_wen_stmt.{u} ↔ iter_persists_becoming_stmt.{u} :=
  ⟨fun hWen S Φ V₀ hMono0 hStart all within y h => by
    let hMono := monoToWen hMono0
    have h0 := hWen S Φ V₀ hMono hStart (leanToList all)
      (fun x hx => (mem_leanToList_iff x all).mpr (within x hx)) y
      ((iter_len_leanToList_iff hMono all y).mpr h)
    rw [length_leanToList_dn] at h0
    exact (iter_dn_iff hMono (all.length + 1) y).mp h0,
   fun hBec S _ _ hMono hStart all within y h => by
    have h0 := hBec (monoToLean hMono) hStart (fun x hx => (mem_listToLean_iff x all).mp (within x hx))
      ((iter_len_listToLean_iff hMono all y).mp h)
    rw [← length_listToLean] at h0
    exact (iter_nat_iff hMono (DNat.succ (length.{u} S all)) y).mpr h0⟩

-- (9) iter_postfixed

def iter_postfixed_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ all : DaoliKernelExport.List.{u} S, (∀ x, V₀ x → Mem.{u} S x all) →
    ∀ y, iter.{u} S Φ V₀ (length.{u} S all) y → Φ (iter.{u} S Φ V₀ (length.{u} S all)) y

def iter_postfixed_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) →
    ∀ y, Becoming.Iteration.iter Φ V₀ all.length y → Φ (Becoming.Iteration.iter Φ V₀ all.length) y

theorem iter_postfixed_wen_witness : iter_postfixed_wen_stmt.{u} :=
  @DaoliKernelExport.iter_postfixed.{u}

theorem iter_postfixed_becoming_witness : iter_postfixed_becoming_stmt.{u} :=
  fun {_ _ _} hMono hStart {_} within y h => Becoming.Iteration.iter_postfixed hMono hStart within y h

theorem iter_postfixed_equiv : iter_postfixed_wen_stmt.{u} ↔ iter_postfixed_becoming_stmt.{u} :=
  ⟨fun hWen S Φ V₀ hMono0 hStart all within y h =>
    (monoToWen hMono0) _ _ (fun t ht => (iter_len_leanToList_iff (monoToWen hMono0) all t).mp ht) y
      (hWen S Φ V₀ (monoToWen hMono0) hStart (leanToList all)
        (fun x hx => (mem_leanToList_iff x all).mpr (within x hx)) y
        ((iter_len_leanToList_iff (monoToWen hMono0) all y).mpr h)),
   fun hBec _ _ _ hMono hStart all within y h =>
    hMono _ _ (fun t ht => (iter_len_listToLean_iff hMono all t).mpr ht) y
      (hBec (monoToLean hMono) hStart (fun x hx => (mem_listToLean_iff x all).mp (within x hx)) y
        ((iter_len_listToLean_iff hMono all y).mp h))⟩

-- (10) postfixed_in_iter

def postfixed_in_iter_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → ∀ K : S → Prop, (∀ y, K y → V₀ y) → (∀ y, K y → Φ K y) →
    ∀ n y, K y → iter.{u} S Φ V₀ n y

def postfixed_in_iter_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → ∀ {K : S → Prop}, (∀ y, K y → V₀ y) → (∀ y, K y → Φ K y) →
    ∀ n y, K y → Becoming.Iteration.iter Φ V₀ n y

theorem postfixed_in_iter_wen_witness : postfixed_in_iter_wen_stmt.{u} :=
  @DaoliKernelExport.postfixed_in_iter.{u}

theorem postfixed_in_iter_becoming_witness : postfixed_in_iter_becoming_stmt.{u} :=
  fun {_ _ _} hMono {_} hIn hPost n y h => Becoming.Iteration.postfixed_in_iter hMono hIn hPost n y h

theorem postfixed_in_iter_equiv :
    postfixed_in_iter_wen_stmt.{u} ↔ postfixed_in_iter_becoming_stmt.{u} :=
  ⟨fun hWen S Φ V₀ hMono0 K hIn hPost n y h =>
    (iter_dn_iff (monoToWen hMono0) n y).mp (hWen S Φ V₀ (monoToWen hMono0) K hIn hPost (dnOfNat n) y h),
   fun hBec _ _ _ hMono _ hIn hPost n y h =>
    (iter_nat_iff hMono n y).mpr (hBec (monoToLean hMono) hIn hPost (natOfDn n) y h)⟩

-- (11) iter_iff_all

def iter_iff_all_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ all : DaoliKernelExport.List.{u} S, (∀ x, V₀ x → Mem.{u} S x all) → ∀ y,
      DAnd (iter.{u} S Φ V₀ (length.{u} S all) y → ∀ n, iter.{u} S Φ V₀ n y)
           ((∀ n, iter.{u} S Φ V₀ n y) → iter.{u} S Φ V₀ (length.{u} S all) y)

def iter_iff_all_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) → ∀ {y},
      Becoming.Iteration.iter Φ V₀ all.length y ↔ ∀ n, Becoming.Iteration.iter Φ V₀ n y

theorem iter_iff_all_wen_witness : iter_iff_all_wen_stmt.{u} :=
  @DaoliKernelExport.iter_iff_all.{u}

theorem iter_iff_all_becoming_witness : iter_iff_all_becoming_stmt.{u} :=
  fun {_ _ _} hMono hStart {_} within {_} => Becoming.Iteration.iter_iff_all hMono hStart within

theorem iter_iff_all_equiv : iter_iff_all_wen_stmt.{u} ↔ iter_iff_all_becoming_stmt.{u} := by
  constructor
  · intro hWen S Φ V₀ hMono0 hStart all within y
    let hMono := monoToWen hMono0
    have hRaw := (dand_iff_and _ _).mp
      (hWen S Φ V₀ hMono hStart (leanToList all) (fun x hx => (mem_leanToList_iff x all).mpr (within x hx)) y)
    constructor
    · intro h n
      exact (iter_dn_iff hMono n y).mp (hRaw.1 ((iter_len_leanToList_iff hMono all y).mpr h) (dnOfNat n))
    · intro hAll
      exact (iter_len_leanToList_iff hMono all y).mp (hRaw.2 fun n => (iter_nat_iff hMono n y).mpr (hAll (natOfDn n)))
  · intro hBec S Φ V₀ hMono hStart all within y
    have hRaw := @hBec _ _ _ (monoToLean hMono) hStart _ (fun x hx => (mem_listToLean_iff x all).mp (within x hx)) y
    refine (dand_iff_and _ _).mpr ⟨fun h n => ?_, fun hAll => ?_⟩
    · exact (iter_nat_iff hMono n y).mpr (hRaw.mp ((iter_len_listToLean_iff hMono all y).mp h) (natOfDn n))
    · exact (iter_len_listToLean_iff hMono all y).mpr (hRaw.mpr fun n => (iter_dn_iff hMono n y).mp (hAll (dnOfNat n)))

-- (12) iter_largest

def iter_largest_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ all : DaoliKernelExport.List.{u} S, (∀ x, V₀ x → Mem.{u} S x all) →
    DAnd (∀ y, iter.{u} S Φ V₀ (length.{u} S all) y → V₀ y)
         (DAnd (∀ y, iter.{u} S Φ V₀ (length.{u} S all) y → Φ (iter.{u} S Φ V₀ (length.{u} S all)) y)
               (∀ K : S → Prop, (∀ y, K y → V₀ y) → (∀ y, K y → Φ K y) →
                  ∀ y, K y → iter.{u} S Φ V₀ (length.{u} S all) y))

def iter_largest_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) →
    (∀ y, Becoming.Iteration.iter Φ V₀ all.length y → V₀ y) ∧
    (∀ y, Becoming.Iteration.iter Φ V₀ all.length y → Φ (Becoming.Iteration.iter Φ V₀ all.length) y) ∧
    ∀ K : S → Prop, (∀ y, K y → V₀ y) → (∀ y, K y → Φ K y) → ∀ y, K y → Becoming.Iteration.iter Φ V₀ all.length y

theorem iter_largest_wen_witness : iter_largest_wen_stmt.{u} :=
  @DaoliKernelExport.iter_largest.{u}

theorem iter_largest_becoming_witness : iter_largest_becoming_stmt.{u} :=
  fun {_ _ _} hMono hStart {_} within => Becoming.Iteration.iter_largest hMono hStart within

theorem iter_largest_equiv : iter_largest_wen_stmt.{u} ↔ iter_largest_becoming_stmt.{u} :=
  ⟨fun hWen S Φ V₀ hMono0 hStart {all} within => by
    let hMono := monoToWen hMono0
    have h1 := (dand_iff_and _ _).mp
      (hWen S Φ V₀ hMono hStart (leanToList all) (fun x hx => (mem_leanToList_iff x all).mpr (within x hx)))
    have h2 := (dand_iff_and _ _).mp h1.2
    refine ⟨fun y h => h1.1 y ((iter_len_leanToList_iff hMono all y).mpr h),
            fun y h => hMono _ _ (fun t ht => (iter_len_leanToList_iff hMono all t).mp ht) y
              (h2.1 y ((iter_len_leanToList_iff hMono all y).mpr h)),
            fun K hIn hPost y hK => (iter_len_leanToList_iff hMono all y).mp (h2.2 K hIn hPost y hK)⟩,
   fun hBec S Φ V₀ hMono hStart all within => by
    have hRaw := hBec (monoToLean hMono) hStart (fun x hx => (mem_listToLean_iff x all).mp (within x hx))
    refine (dand_iff_and _ _).mpr ⟨fun y h => hRaw.1 y ((iter_len_listToLean_iff hMono all y).mp h),
      (dand_iff_and _ _).mpr ⟨fun y h =>
        hMono _ _ (fun t ht => (iter_len_listToLean_iff hMono all t).mpr ht) y
          (hRaw.2.1 y ((iter_len_listToLean_iff hMono all y).mp h)),
        fun K hIn hPost y hK => (iter_len_listToLean_iff hMono all y).mpr (hRaw.2.2 K hIn hPost y hK)⟩⟩⟩

-- (13) iter_shift

def iter_shift_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → ∀ U : S → Prop,
    (∀ y, DAnd (V₀ y → Φ U y) (Φ U y → V₀ y)) →
    ∀ n y, DAnd (iter.{u} S Φ V₀ n y → iter.{u} S Φ U (DNat.succ n) y)
                (iter.{u} S Φ U (DNat.succ n) y → iter.{u} S Φ V₀ n y)

def iter_shift_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → ∀ {U : S → Prop},
    (∀ y, V₀ y ↔ Φ U y) →
    ∀ n y, Becoming.Iteration.iter Φ V₀ n y ↔ Becoming.Iteration.iter Φ U (n + 1) y

theorem iter_shift_wen_witness : iter_shift_wen_stmt.{u} :=
  @DaoliKernelExport.iter_shift.{u}

theorem iter_shift_becoming_witness : iter_shift_becoming_stmt.{u} :=
  fun {_ _ _} hMono {_} hFirst n y => Becoming.Iteration.iter_shift hMono hFirst n y

theorem iter_shift_equiv : iter_shift_wen_stmt.{u} ↔ iter_shift_becoming_stmt.{u} := by
  constructor
  · intro hWen S Φ V₀ hMono0 U hFirst n y
    let hMono := monoToWen hMono0
    have hRaw := (dand_iff_and _ _).mp
      (hWen S Φ V₀ hMono U (fun w => (dand_iff_and _ _).mpr ⟨(hFirst w).mp, (hFirst w).mpr⟩) (dnOfNat n) y)
    constructor
    · intro h
      exact (iter_dn_iff hMono (n + 1) y).mp (hRaw.1 ((iter_dn_iff hMono n y).mpr h))
    · intro h
      exact (iter_dn_iff hMono n y).mp (hRaw.2 ((iter_dn_iff hMono (n + 1) y).mpr h))
  · intro hBec S Φ V₀ hMono U hFirst n y
    have hRaw := hBec (monoToLean hMono) (fun w => ⟨((dand_iff_and _ _).mp (hFirst w)).1, ((dand_iff_and _ _).mp (hFirst w)).2⟩) (natOfDn n) y
    refine (dand_iff_and _ _).mpr ⟨fun h => ?_, fun h => ?_⟩
    · exact (iter_nat_iff hMono (DNat.succ n) y).mpr (hRaw.mp ((iter_nat_iff hMono n y).mp h))
    · exact (iter_nat_iff hMono n y).mpr (hRaw.mpr ((iter_nat_iff hMono (DNat.succ n) y).mp h))

-- (14) iter_persists_from_all

def iter_persists_from_all_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → ∀ all : DaoliKernelExport.List.{u} S,
    (∀ x, Mem.{u} S x all) →
    (∀ y, DAnd (V₀ y → Φ (fun _ => DTrue) y) (Φ (fun _ => DTrue) y → V₀ y)) →
    ∀ n : DNat, DEq.{1} DNat (length.{u} S all) (DNat.succ n) →
    ∀ y, iter.{u} S Φ V₀ n y → iter.{u} S Φ V₀ (DNat.succ n) y

def iter_persists_from_all_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → ∀ {all : _root_.List S},
    (∀ x, x ∈ all) →
    (∀ y, V₀ y ↔ Φ (fun _ => True) y) →
    ∀ {n : Nat}, all.length = n + 1 →
    ∀ {y}, Becoming.Iteration.iter Φ V₀ n y → Becoming.Iteration.iter Φ V₀ (n + 1) y

theorem iter_persists_from_all_wen_witness : iter_persists_from_all_wen_stmt.{u} :=
  @DaoliKernelExport.iter_persists_from_all.{u}

theorem iter_persists_from_all_becoming_witness : iter_persists_from_all_becoming_stmt.{u} :=
  fun {_ _ _} hMono {_} hEvery hFirst {_} hLen {_} h =>
    Becoming.Iteration.iter_persists_from_all hMono hEvery hFirst hLen h

theorem iter_persists_from_all_equiv :
    iter_persists_from_all_wen_stmt.{u} ↔ iter_persists_from_all_becoming_stmt.{u} := by
  constructor
  · intro hWen S Φ V₀ hMono0 all hEvery hFirst n hLen y h
    let hMono := monoToWen hMono0
    have hF' : ∀ w, DAnd (V₀ w → Φ (fun _ => DTrue) w) (Φ (fun _ => DTrue) w → V₀ w) := fun w =>
      (dand_iff_and _ _).mpr
        ⟨fun hv => hMono _ _ (fun _ _ => DTrue.intro) w ((hFirst w).mp hv),
         fun hd => (hFirst w).mpr (hMono _ _ (fun _ _ => True.intro) w hd)⟩
    have hL' : DEq.{1} DNat (length.{u} S (leanToList all)) (DNat.succ (dnOfNat n)) := by
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      rw [length_leanToList]
      change all.length = natOfDn (dnOfNat n) + 1
      rw [nat_roundtrip]
      exact hLen
    exact (iter_dn_iff hMono (n + 1) y).mp
      (hWen S Φ V₀ hMono (leanToList all) (fun x => (mem_leanToList_iff x all).mpr (hEvery x))
        hF' (dnOfNat n) hL' y ((iter_dn_iff hMono n y).mpr h))
  · intro hBec S Φ V₀ hMono all hEvery hFirst n hLen y h
    have hF' : ∀ w, V₀ w ↔ Φ (fun _ => True) w := fun w =>
      let hf := (dand_iff_and _ _).mp (hFirst w)
      ⟨fun hv => hMono _ _ (fun _ _ => True.intro) w (hf.1 hv),
       fun ht => hf.2 (hMono _ _ (fun _ _ => DTrue.intro) w ht)⟩
    have hL' : (listToLean all).length = natOfDn n + 1 := by
      rw [← length_listToLean]
      exact congrArg natOfDn ((deq_iff_eq _ _).mp hLen)
    exact (iter_nat_iff hMono (DNat.succ n) y).mpr
      (hBec (monoToLean hMono) (fun x => (mem_listToLean_iff x all).mp (hEvery x)) hF' hL' ((iter_nat_iff hMono n y).mp h))

-- (15) not_iter_of_not_succ

def not_iter_of_not_succ_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ all : DaoliKernelExport.List.{u} S, (∀ x, V₀ x → Mem.{u} S x all) → ∀ y,
      (iter.{u} S Φ V₀ (DNat.succ (length.{u} S all)) y → DFalse) →
      (iter.{u} S Φ V₀ (length.{u} S all) y → DFalse)

def not_iter_of_not_succ_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) → ∀ {y},
      ¬ Becoming.Iteration.iter Φ V₀ (all.length + 1) y → ¬ Becoming.Iteration.iter Φ V₀ all.length y

theorem not_iter_of_not_succ_wen_witness : not_iter_of_not_succ_wen_stmt.{u} :=
  @DaoliKernelExport.not_iter_of_not_succ.{u}

theorem not_iter_of_not_succ_becoming_witness : not_iter_of_not_succ_becoming_stmt.{u} :=
  fun {_ _ _} hMono hStart {_} within {_} h => Becoming.Iteration.not_iter_of_not_succ hMono hStart within h

theorem not_iter_of_not_succ_equiv :
    not_iter_of_not_succ_wen_stmt.{u} ↔ not_iter_of_not_succ_becoming_stmt.{u} :=
  ⟨fun hWen S Φ V₀ hMono0 hStart all within y hNot hCur =>
    (dfalse_iff_false).mp (hWen S Φ V₀ (monoToWen hMono0) hStart (leanToList all)
      (fun x hx => (mem_leanToList_iff x all).mpr (within x hx)) y
      (fun hS => (dfalse_iff_false).mpr (hNot (by
        rw [length_leanToList_dn] at hS
        exact (iter_dn_iff (monoToWen hMono0) (all.length + 1) y).mp hS)))
      ((iter_len_leanToList_iff (monoToWen hMono0) all y).mpr hCur)),
   fun hBec S Φ V₀ hMono hStart all within y hNot hCur =>
    (dfalse_iff_false).mpr (hBec (monoToLean hMono) hStart (fun x hx => (mem_listToLean_iff x all).mp (within x hx))
      (fun hS => (dfalse_iff_false).mp (hNot (by
        rw [← length_listToLean] at hS
        exact (iter_nat_iff hMono (DNat.succ (length.{u} S all)) y).mpr hS)))
      ((iter_len_listToLean_iff hMono all y).mp hCur))⟩

-- ============================================================================
-- 3. Section 2: Gfp Boundary Theorems (3 theorems)
-- ============================================================================

-- (16) iter_iff_gfp_of_bounded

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
  fun {_ _ _} hMono hStart hBnd {_} within y =>
    Becoming.Iteration.iter_iff_gfp_of_bounded hMono hStart hBnd within y

theorem iter_iff_gfp_of_bounded_equiv :
    iter_iff_gfp_of_bounded_wen_stmt.{u} ↔ iter_iff_gfp_of_bounded_becoming_stmt.{u} :=
  ⟨fun hWen S Φ V₀ hMono0 hStart hBnd all within y =>
    let hRaw := (dand_iff_and _ _).mp
      (hWen S Φ V₀ (monoToWen hMono0) hStart hBnd (leanToList all) (fun x hx => (mem_leanToList_iff x all).mpr (within x hx)) y)
    ⟨fun h => (gfp_iff Φ y).mp (hRaw.1 ((iter_len_leanToList_iff (monoToWen hMono0) all y).mpr h)),
     fun h => (iter_len_leanToList_iff (monoToWen hMono0) all y).mp (hRaw.2 ((gfp_iff Φ y).mpr h))⟩,
   fun hBec _ Φ _ hMono hStart hBnd all within y =>
    let hRaw := hBec (monoToLean hMono) hStart hBnd (fun x hx => (mem_listToLean_iff x all).mp (within x hx)) y
    (dand_iff_and _ _).mpr
      ⟨fun h => (gfp_iff Φ y).mpr (hRaw.mp ((iter_len_listToLean_iff hMono all y).mp h)),
       fun h => (iter_len_listToLean_iff hMono all y).mpr (hRaw.mpr ((gfp_iff Φ y).mp h))⟩⟩

-- (17) iter_iff_gfp_iff_bounded

def iter_iff_gfp_iff_bounded_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ all : DaoliKernelExport.List.{u} S, (∀ x, V₀ x → Mem.{u} S x all) →
    DAnd ((∀ y, DAnd (iter.{u} S Φ V₀ (length.{u} S all) y → Gfp.{u} S Φ y)
                     (Gfp.{u} S Φ y → iter.{u} S Φ V₀ (length.{u} S all) y)) →
          (∀ K : S → Prop, (∀ y, K y → Φ K y) → ∀ y, K y → V₀ y))
         ((∀ K : S → Prop, (∀ y, K y → Φ K y) → ∀ y, K y → V₀ y) →
          (∀ y, DAnd (iter.{u} S Φ V₀ (length.{u} S all) y → Gfp.{u} S Φ y)
                     (Gfp.{u} S Φ y → iter.{u} S Φ V₀ (length.{u} S all) y)))

def iter_iff_gfp_iff_bounded_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → (∀ y, Φ V₀ y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) →
    ((∀ y, Becoming.Iteration.iter Φ V₀ all.length y ↔ Becoming.Kernel.Modal.Gfp Φ y) ↔
      ∀ K : S → Prop, (∀ y, K y → Φ K y) → ∀ y, K y → V₀ y)

theorem iter_iff_gfp_iff_bounded_wen_witness : iter_iff_gfp_iff_bounded_wen_stmt.{u} :=
  @DaoliKernelExport.iter_iff_gfp_iff_bounded.{u}

theorem iter_iff_gfp_iff_bounded_becoming_witness : iter_iff_gfp_iff_bounded_becoming_stmt.{u} :=
  fun {_ _ _} hMono hStart {_} within =>
    Becoming.Iteration.iter_iff_gfp_iff_bounded hMono hStart within

theorem iter_iff_gfp_iff_bounded_equiv :
    iter_iff_gfp_iff_bounded_wen_stmt.{u} ↔ iter_iff_gfp_iff_bounded_becoming_stmt.{u} := by
  constructor
  · intro hWen S Φ V₀ hMono0 hStart
    refine fun {all} within => ?_
    let hMono := monoToWen hMono0
    have hRaw := (dand_iff_and _ _).mp
      (hWen S Φ V₀ hMono hStart (leanToList all) (fun x hx => (mem_leanToList_iff x all).mpr (within x hx)))
    constructor
    · intro hAgree
      refine hRaw.1 fun y => (dand_iff_and _ _).mpr ⟨fun hi => ?_, fun hg => ?_⟩
      · exact (gfp_iff Φ y).mpr ((hAgree y).mp ((iter_len_leanToList_iff hMono all y).mp hi))
      · exact (iter_len_leanToList_iff hMono all y).mpr ((hAgree y).mpr ((gfp_iff Φ y).mp hg))
    · intro hBnd y
      have hy := (dand_iff_and _ _).mp (hRaw.2 hBnd y)
      exact ⟨fun hi => (gfp_iff Φ y).mp (hy.1 ((iter_len_leanToList_iff hMono all y).mpr hi)),
             fun hg => (iter_len_leanToList_iff hMono all y).mp (hy.2 ((gfp_iff Φ y).mpr hg))⟩
  · intro hBec S Φ V₀ hMono hStart all within
    have hRaw := hBec (monoToLean hMono) hStart (fun x hx => (mem_listToLean_iff x all).mp (within x hx))
    refine (dand_iff_and _ _).mpr ⟨fun hAgree => ?_, fun hBnd y => ?_⟩
    · refine hRaw.mp fun y => ⟨fun hi => ?_, fun hg => ?_⟩
      · have hy := (dand_iff_and _ _).mp (hAgree y)
        exact (gfp_iff Φ y).mp (hy.1 ((iter_len_listToLean_iff hMono all y).mpr hi))
      · have hy := (dand_iff_and _ _).mp (hAgree y)
        exact (iter_len_listToLean_iff hMono all y).mp (hy.2 ((gfp_iff Φ y).mpr hg))
    · have hy := hRaw.mpr hBnd y
      exact (dand_iff_and _ _).mpr
        ⟨fun hi => (gfp_iff Φ y).mpr (hy.mp ((iter_len_listToLean_iff hMono all y).mp hi)),
         fun hg => (iter_len_listToLean_iff hMono all y).mpr (hy.mpr ((gfp_iff Φ y).mp hg))⟩

-- (18) iter_iff_gfp

def iter_iff_gfp_wen_stmt : Prop :=
  ∀ (S : Type u) (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    MonotoneStep.{u} S Φ → (∀ X y, Φ X y → V₀ y) →
    ∀ all : DaoliKernelExport.List.{u} S, (∀ x, V₀ x → Mem.{u} S x all) → ∀ y,
      DAnd (iter.{u} S Φ V₀ (length.{u} S all) y → Gfp.{u} S Φ y)
           (Gfp.{u} S Φ y → iter.{u} S Φ V₀ (length.{u} S all) y)

def iter_iff_gfp_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ → (∀ X y, Φ X y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) → ∀ y,
      Becoming.Iteration.iter Φ V₀ all.length y ↔ Becoming.Kernel.Modal.Gfp Φ y

theorem iter_iff_gfp_wen_witness : iter_iff_gfp_wen_stmt.{u} :=
  @DaoliKernelExport.iter_iff_gfp.{u}

theorem iter_iff_gfp_becoming_witness : iter_iff_gfp_becoming_stmt.{u} :=
  fun {_ _ _} hMono hIn {_} within y => Becoming.Iteration.iter_iff_gfp hMono hIn within y

theorem iter_iff_gfp_equiv : iter_iff_gfp_wen_stmt.{u} ↔ iter_iff_gfp_becoming_stmt.{u} :=
  ⟨fun hWen S Φ V₀ hMono0 hIn all within y =>
    let hRaw := (dand_iff_and _ _).mp
      (hWen S Φ V₀ (monoToWen hMono0) hIn (leanToList all) (fun x hx => (mem_leanToList_iff x all).mpr (within x hx)) y)
    ⟨fun h => (gfp_iff Φ y).mp (hRaw.1 ((iter_len_leanToList_iff (monoToWen hMono0) all y).mpr h)),
     fun h => (iter_len_leanToList_iff (monoToWen hMono0) all y).mp (hRaw.2 ((gfp_iff Φ y).mpr h))⟩,
   fun hBec _ Φ _ hMono hIn all within y =>
    let hRaw := hBec (monoToLean hMono) hIn (fun x hx => (mem_listToLean_iff x all).mp (within x hx)) y
    (dand_iff_and _ _).mpr
      ⟨fun h => (gfp_iff Φ y).mpr (hRaw.mp ((iter_len_listToLean_iff hMono all y).mp h)),
       fun h => (iter_len_listToLean_iff hMono all y).mpr (hRaw.mpr ((gfp_iff Φ y).mp h))⟩⟩

-- ============================================================================
-- 4. Section 3: Steps on Implications & Preceding Length (8 theorems)
-- ============================================================================

-- (19) gives_mono

def gives_mono_wen_stmt : Prop :=
  ∀ (S : Type u) (Ψ : (S → Prop) → S → Prop) (G : Prop),
    MonotoneStep.{u} S Ψ → MonotoneStep.{u} S (givesStep.{u} S Ψ G)

def gives_mono_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {G : Prop},
    Becoming.Iteration.MonotoneStep Ψ → Becoming.Iteration.MonotoneStep (Becoming.Iteration.givesStep Ψ G)

theorem gives_mono_wen_witness : gives_mono_wen_stmt.{u} :=
  @DaoliKernelExport.gives_mono.{u}

theorem gives_mono_becoming_witness : gives_mono_becoming_stmt.{u} :=
  fun {_ _ _} hMono => Becoming.Iteration.gives_mono hMono

theorem gives_mono_equiv : gives_mono_wen_stmt.{u} ↔ gives_mono_becoming_stmt.{u} :=
  ⟨fun hWen S Ψ G hMono0 => monoToLean (hWen S Ψ G (monoToWen hMono0)),
   fun hBec _ _ _ hMono => monoToWen (hBec (monoToLean hMono))⟩

-- (20) imp_iff_iter_gives

def imp_iff_iter_gives_wen_stmt : Prop :=
  ∀ (S : Type u) (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop) (G : Prop),
    MonotoneStep.{u} S Ψ → CommutesWithImplication.{u} S Ψ G →
    ∀ n z, DAnd ((iter.{u} S Ψ W₀ n z → G) → iter.{u} S (givesStep.{u} S Ψ G) (fun x => W₀ x → G) n z)
                (iter.{u} S (givesStep.{u} S Ψ G) (fun x => W₀ x → G) n z → (iter.{u} S Ψ W₀ n z → G))

def imp_iff_iter_gives_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop} {G : Prop},
    Becoming.Iteration.MonotoneStep Ψ → Becoming.Iteration.CommutesWithImplication Ψ G →
    ∀ n z, (Becoming.Iteration.iter Ψ W₀ n z → G) ↔
      Becoming.Iteration.iter (Becoming.Iteration.givesStep Ψ G) (fun x => W₀ x → G) n z

theorem imp_iff_iter_gives_wen_witness : imp_iff_iter_gives_wen_stmt.{u} :=
  @DaoliKernelExport.imp_iff_iter_gives.{u}

theorem imp_iff_iter_gives_becoming_witness : imp_iff_iter_gives_becoming_stmt.{u} :=
  fun {_ _ _ _} hMono hComm n z => Becoming.Iteration.imp_iff_iter_gives hMono hComm n z

theorem imp_iff_iter_gives_equiv :
    imp_iff_iter_gives_wen_stmt.{u} ↔ imp_iff_iter_gives_becoming_stmt.{u} := by
  constructor
  · intro hWen S Ψ W₀ G hMono0 hComm n z
    let hMono := monoToWen hMono0
    have hGm : MonotoneStep.{u} S (givesStep.{u} S Ψ G) :=
      fun _ _ hSub w h k => h (hMono _ _ (fun t f x => f (hSub t x)) w k)
    have hRaw := (dand_iff_and _ _).mp (hWen S Ψ W₀ G hMono hComm (dnOfNat n) z)
    constructor
    · intro hImp
      exact (iter_dn_iff hGm n z).mp (hRaw.1 fun hi => hImp ((iter_dn_iff hMono n z).mp hi))
    · intro hGiv hi
      exact hRaw.2 ((iter_dn_iff hGm n z).mpr hGiv) ((iter_dn_iff hMono n z).mpr hi)
  · intro hBec S Ψ W₀ G hMono hComm n z
    have hGm : MonotoneStep.{u} S (givesStep.{u} S Ψ G) :=
      fun _ _ hSub w h k => h (hMono _ _ (fun t f x => f (hSub t x)) w k)
    have hRaw := @hBec S Ψ W₀ G (monoToLean hMono) hComm (natOfDn n) z
    refine (dand_iff_and _ _).mpr ⟨fun hImp => ?_, fun hGiv hi => ?_⟩
    · exact (iter_nat_iff hGm n z).mpr (hRaw.mp fun hi => hImp ((iter_nat_iff hMono n z).mpr hi))
    · exact hRaw.mpr ((iter_nat_iff hGm n z).mp hGiv) ((iter_nat_iff hMono n z).mp hi)

-- (21) iter_succ

def iter_succ_wen_stmt : Prop :=
  ∀ (S : Type u) (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop),
    MonotoneStep.{u} S Ψ → (∀ y, W₀ y → Ψ W₀ y) →
    ∀ n z, iter.{u} S Ψ W₀ n z → iter.{u} S Ψ W₀ (DNat.succ n) z

def iter_succ_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Ψ → (∀ y, W₀ y → Ψ W₀ y) →
    ∀ n z, Becoming.Iteration.iter Ψ W₀ n z → Becoming.Iteration.iter Ψ W₀ (n + 1) z

theorem iter_succ_wen_witness : iter_succ_wen_stmt.{u} :=
  @DaoliKernelExport.iter_succ.{u}

theorem iter_succ_becoming_witness : iter_succ_becoming_stmt.{u} :=
  fun {_ _ _} hMono hStart n z h => Becoming.Iteration.iter_succ hMono hStart n z h

theorem iter_succ_equiv : iter_succ_wen_stmt.{u} ↔ iter_succ_becoming_stmt.{u} :=
  ⟨fun hWen S Ψ W₀ hMono0 hStart n z h =>
    (iter_dn_iff (monoToWen hMono0) (n + 1) z).mp (hWen S Ψ W₀ (monoToWen hMono0) hStart (dnOfNat n) z ((iter_dn_iff (monoToWen hMono0) n z).mpr h)),
   fun hBec _ _ _ hMono hStart n z h =>
    (iter_nat_iff hMono (DNat.succ n) z).mpr (hBec (monoToLean hMono) hStart (natOfDn n) z ((iter_nat_iff hMono n z).mp h))⟩

-- (22) gives_start

def gives_start_wen_stmt : Prop :=
  ∀ (S : Type u) (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop) (G : Prop),
    MonotoneStep.{u} S Ψ → (∀ y, W₀ y → Ψ W₀ y) →
    ∀ z, givesStep.{u} S Ψ G (fun t => W₀ t → G) z → (W₀ z → G)

def gives_start_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop} {G : Prop},
    Becoming.Iteration.MonotoneStep Ψ → (∀ y, W₀ y → Ψ W₀ y) →
    ∀ z, Becoming.Iteration.givesStep Ψ G (fun t => W₀ t → G) z → (W₀ z → G)

theorem gives_start_wen_witness : gives_start_wen_stmt.{u} :=
  @DaoliKernelExport.gives_start.{u}

theorem gives_start_becoming_witness : gives_start_becoming_stmt.{u} :=
  fun {_ _ _ _} hMono hStart z h => Becoming.Iteration.gives_start hMono hStart z h

theorem gives_start_equiv : gives_start_wen_stmt.{u} ↔ gives_start_becoming_stmt.{u} :=
  ⟨fun hWen S Ψ W₀ G hMono0 hStart z h => hWen S Ψ W₀ G (monoToWen hMono0) hStart z h,
   fun hBec _ _ _ _ hMono hStart z h => hBec (monoToLean hMono) hStart z h⟩

-- (23) iter_gives_persists

def iter_gives_persists_wen_stmt : Prop :=
  ∀ (S : Type u) (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop) (G : Prop),
    MonotoneStep.{u} S Ψ → (∀ y, W₀ y → Ψ W₀ y) → CommutesWithImplication.{u} S Ψ G →
    ∀ all : DaoliKernelExport.List.{u} S, (∀ x, (W₀ x → G) → Mem.{u} S x all) → ∀ y,
      (iter.{u} S Ψ W₀ (length.{u} S all) y → G) →
      iter.{u} S Ψ W₀ (DNat.succ (length.{u} S all)) y → G

def iter_gives_persists_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop} {G : Prop},
    Becoming.Iteration.MonotoneStep Ψ → (∀ y, W₀ y → Ψ W₀ y) →
    Becoming.Iteration.CommutesWithImplication Ψ G →
    ∀ {all : _root_.List S}, (∀ x, (W₀ x → G) → x ∈ all) → ∀ {y},
      (Becoming.Iteration.iter Ψ W₀ all.length y → G) →
      Becoming.Iteration.iter Ψ W₀ (all.length + 1) y → G

theorem iter_gives_persists_wen_witness : iter_gives_persists_wen_stmt.{u} :=
  @DaoliKernelExport.iter_gives_persists.{u}

theorem iter_gives_persists_becoming_witness : iter_gives_persists_becoming_stmt.{u} :=
  fun {_ _ _ _} hMono hStart hComm {_} within {_} h hS =>
    Becoming.Iteration.iter_gives_persists hMono hStart hComm within h hS

theorem iter_gives_persists_equiv :
    iter_gives_persists_wen_stmt.{u} ↔ iter_gives_persists_becoming_stmt.{u} :=
  ⟨fun hWen S Ψ W₀ G hMono0 hStart hComm all within y h hS =>
    hWen S Ψ W₀ G (monoToWen hMono0) hStart hComm (leanToList all)
      (fun x hx => (mem_leanToList_iff x all).mpr (within x hx)) y
      (fun hi => h ((iter_len_leanToList_iff (monoToWen hMono0) all y).mp hi))
      (by rw [length_leanToList_dn]; exact (iter_dn_iff (monoToWen hMono0) (all.length + 1) y).mpr hS),
   fun hBec S Ψ W₀ G hMono hStart hComm all within y h hS =>
    hBec (monoToLean hMono) hStart hComm (fun x hx => (mem_listToLean_iff x all).mp (within x hx))
      (fun hi => h ((iter_len_listToLean_iff hMono all y).mpr hi))
      (by rw [← length_listToLean]; exact (iter_nat_iff hMono (DNat.succ (length.{u} S all)) y).mp hS)⟩

-- (24) iter_shortens

def iter_shortens_wen_stmt : Prop :=
  ∀ (S : Type u) (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop),
    MonotoneStep.{u} S Ψ → (∀ y, W₀ y → Ψ W₀ y) →
    ∀ (all : DaoliKernelExport.List.{u} S) (y : S),
      CommutesWithImplication.{u} S Ψ (iter.{u} S Ψ W₀ (length.{u} S all) y) →
      (∀ x, (W₀ x → iter.{u} S Ψ W₀ (length.{u} S all) y) → Mem.{u} S x all) →
      iter.{u} S Ψ W₀ (DNat.succ (length.{u} S all)) y → iter.{u} S Ψ W₀ (length.{u} S all) y

def iter_shortens_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Ψ → (∀ y, W₀ y → Ψ W₀ y) →
    ∀ {all : _root_.List S} {y : S},
      Becoming.Iteration.CommutesWithImplication Ψ (Becoming.Iteration.iter Ψ W₀ all.length y) →
      (∀ x, (W₀ x → Becoming.Iteration.iter Ψ W₀ all.length y) → x ∈ all) →
      Becoming.Iteration.iter Ψ W₀ (all.length + 1) y → Becoming.Iteration.iter Ψ W₀ all.length y

theorem iter_shortens_wen_witness : iter_shortens_wen_stmt.{u} :=
  @DaoliKernelExport.iter_shortens.{u}

theorem iter_shortens_becoming_witness : iter_shortens_becoming_stmt.{u} :=
  fun {_ _ _} hMono hStart {_ _} hComm within hS =>
    Becoming.Iteration.iter_shortens hMono hStart hComm within hS

theorem iter_shortens_equiv : iter_shortens_wen_stmt.{u} ↔ iter_shortens_becoming_stmt.{u} := by
  constructor
  · intro hWen S Ψ W₀ hMono0 hStart all y hComm within hS
    let hMono := monoToWen hMono0
    have hIff := iter_len_leanToList_iff hMono all y (Φ := Ψ) (V₀ := W₀)
    have h0 := hWen S Ψ W₀ hMono hStart (leanToList all) y
      ((commutes_iff hMono hIff).mpr hComm)
      (fun x hx => (mem_leanToList_iff x all).mpr (within x fun hw => hIff.mp (hx hw)))
      (by rw [length_leanToList_dn]; exact (iter_dn_iff hMono (all.length + 1) y).mpr hS)
    exact hIff.mp h0
  · intro hBec S Ψ W₀ hMono hStart all y hComm within hS
    have hIff := iter_len_listToLean_iff hMono all y (Φ := Ψ) (V₀ := W₀)
    have h0 := hBec (monoToLean hMono) hStart ((commutes_iff hMono hIff).mp hComm)
      (fun x hx => (mem_listToLean_iff x all).mp (within x fun hw => hIff.mpr (hx hw)))
      (by rw [← length_listToLean]; exact (iter_nat_iff hMono (DNat.succ (length.{u} S all)) y).mp hS)
    exact hIff.mpr h0

-- (25) iter_within_length

def iter_within_length_wen_stmt : Prop :=
  ∀ (S : Type u) (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop),
    MonotoneStep.{u} S Ψ → (∀ y, W₀ y → Ψ W₀ y) →
    ∀ (all : DaoliKernelExport.List.{u} S) (y : S),
      CommutesWithImplication.{u} S Ψ (iter.{u} S Ψ W₀ (length.{u} S all) y) →
      (∀ x, (W₀ x → iter.{u} S Ψ W₀ (length.{u} S all) y) → Mem.{u} S x all) →
      ∀ n, iter.{u} S Ψ W₀ n y → iter.{u} S Ψ W₀ (length.{u} S all) y

def iter_within_length_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Ψ → (∀ y, W₀ y → Ψ W₀ y) →
    ∀ {all : _root_.List S} {y : S},
      Becoming.Iteration.CommutesWithImplication Ψ (Becoming.Iteration.iter Ψ W₀ all.length y) →
      (∀ x, (W₀ x → Becoming.Iteration.iter Ψ W₀ all.length y) → x ∈ all) →
      ∀ n, Becoming.Iteration.iter Ψ W₀ n y → Becoming.Iteration.iter Ψ W₀ all.length y

theorem iter_within_length_wen_witness : iter_within_length_wen_stmt.{u} :=
  @DaoliKernelExport.iter_within_length.{u}

theorem iter_within_length_becoming_witness : iter_within_length_becoming_stmt.{u} :=
  fun {_ _ _} hMono hStart {_ _} hComm within n h =>
    Becoming.Iteration.iter_within_length hMono hStart hComm within n h

theorem iter_within_length_equiv :
    iter_within_length_wen_stmt.{u} ↔ iter_within_length_becoming_stmt.{u} := by
  constructor
  · intro hWen S Ψ W₀ hMono0 hStart all y hComm within n h
    let hMono := monoToWen hMono0
    have hIff := iter_len_leanToList_iff hMono all y (Φ := Ψ) (V₀ := W₀)
    have h0 := hWen S Ψ W₀ hMono hStart (leanToList all) y
      ((commutes_iff hMono hIff).mpr hComm)
      (fun x hx => (mem_leanToList_iff x all).mpr (within x fun hw => hIff.mp (hx hw)))
      (dnOfNat n) ((iter_dn_iff hMono n y).mpr h)
    exact hIff.mp h0
  · intro hBec S Ψ W₀ hMono hStart all y hComm within n h
    have hIff := iter_len_listToLean_iff hMono all y (Φ := Ψ) (V₀ := W₀)
    have h0 := hBec (monoToLean hMono) hStart ((commutes_iff hMono hIff).mp hComm)
      (fun x hx => (mem_listToLean_iff x all).mp (within x fun hw => hIff.mpr (hx hw)))
      (natOfDn n) ((iter_nat_iff hMono n y).mp h)
    exact hIff.mpr h0

-- (26) iter_within_pred_length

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
  fun {_ _ _} hMono hStart {_ _ _} hEv hLen hComm hFirst m h =>
    Becoming.Iteration.iter_within_pred_length hMono hStart hEv hLen hComm hFirst m h

theorem iter_within_pred_length_equiv :
    iter_within_pred_length_wen_stmt.{u} ↔ iter_within_pred_length_becoming_stmt.{u} := by
  constructor
  · intro hWen S Ψ W₀ hMono0 hStart all y n hEv hLen hComm hFirst m h
    let hMono := monoToWen hMono0
    have hIff := iter_dn_iff hMono n y (Φ := Ψ) (V₀ := W₀)
    have hLen' : DEq.{1} DNat (length.{u} S (leanToList all)) (DNat.succ (dnOfNat n)) := by
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      rw [length_leanToList]
      change all.length = natOfDn (dnOfNat n) + 1
      rw [nat_roundtrip]
      exact hLen
    have hGiv : ∀ z, givesStep.{u} S Ψ (iter.{u} S Ψ W₀ (dnOfNat n) y) (fun _ => DTrue) z ↔
        Becoming.Iteration.givesStep Ψ (Becoming.Iteration.iter Ψ W₀ n y) (fun _ => True) z :=
      fun z => givesStep_iff hMono hIff (fun _ => dtrue_iff_true) z
    have hF' : ∀ z, DAnd ((W₀ z → iter.{u} S Ψ W₀ (dnOfNat n) y) →
        givesStep.{u} S Ψ (iter.{u} S Ψ W₀ (dnOfNat n) y) (fun _ => DTrue) z)
        (givesStep.{u} S Ψ (iter.{u} S Ψ W₀ (dnOfNat n) y) (fun _ => DTrue) z →
        (W₀ z → iter.{u} S Ψ W₀ (dnOfNat n) y)) := fun z =>
      (dand_iff_and _ _).mpr
        ⟨fun hw => (hGiv z).mpr ((hFirst z).mp fun hw0 => hIff.mp (hw hw0)),
         fun hg hw0 => hIff.mpr ((hFirst z).mpr ((hGiv z).mp hg) hw0)⟩
    exact hIff.mp (hWen S Ψ W₀ hMono hStart (leanToList all) y (dnOfNat n)
      (fun x => (mem_leanToList_iff x all).mpr (hEv x)) hLen'
      ((commutes_iff hMono hIff).mpr hComm) hF' (dnOfNat m) ((iter_dn_iff hMono m y).mpr h))
  · intro hBec S Ψ W₀ hMono hStart all y n hEv hLen hComm hFirst m h
    have hIff := iter_nat_iff hMono n y (Φ := Ψ) (V₀ := W₀)
    have hLen' : (listToLean all).length = natOfDn n + 1 := by
      rw [← length_listToLean]
      exact congrArg natOfDn ((deq_iff_eq _ _).mp hLen)
    have hGiv : ∀ z, givesStep.{u} S Ψ (iter.{u} S Ψ W₀ n y) (fun _ => DTrue) z ↔
        Becoming.Iteration.givesStep Ψ (Becoming.Iteration.iter Ψ W₀ (natOfDn n) y) (fun _ => True) z :=
      fun z => givesStep_iff hMono hIff (fun _ => dtrue_iff_true) z
    have hF' : ∀ z, (W₀ z → Becoming.Iteration.iter Ψ W₀ (natOfDn n) y) ↔
        Becoming.Iteration.givesStep Ψ (Becoming.Iteration.iter Ψ W₀ (natOfDn n) y) (fun _ => True) z := by
      intro z
      have fz := (dand_iff_and _ _).mp (hFirst z)
      exact ⟨fun hw => (hGiv z).mp (fz.1 fun hw0 => hIff.mpr (hw hw0)),
             fun hg hw0 => hIff.mp (fz.2 ((hGiv z).mpr hg) hw0)⟩
    exact hIff.mpr (hBec (monoToLean hMono) hStart (fun x => (mem_listToLean_iff x all).mp (hEv x)) hLen'
      ((commutes_iff hMono hIff).mp hComm) hF' (natOfDn m) ((iter_nat_iff hMono m y).mp h))

#print axioms remove_mem_wen_witness
#print axioms remove_mem_becoming_witness
#print axioms remove_mem_equiv
#print axioms gather_listed_wen_witness
#print axioms gather_listed_becoming_witness
#print axioms gather_listed_equiv
#print axioms iter_iff_stages_wen_witness
#print axioms iter_iff_stages_becoming_witness
#print axioms iter_iff_stages_equiv
#print axioms iter_pred_wen_witness
#print axioms iter_pred_becoming_witness
#print axioms iter_pred_equiv
#print axioms prefixed_above_iter_wen_witness
#print axioms prefixed_above_iter_becoming_witness
#print axioms prefixed_above_iter_equiv
#print axioms iter_within_wen_witness
#print axioms iter_within_becoming_witness
#print axioms iter_within_equiv
#print axioms extend_at_places_wen_witness
#print axioms extend_at_places_becoming_witness
#print axioms extend_at_places_equiv
#print axioms iter_persists_wen_witness
#print axioms iter_persists_becoming_witness
#print axioms iter_persists_equiv
#print axioms iter_postfixed_wen_witness
#print axioms iter_postfixed_becoming_witness
#print axioms iter_postfixed_equiv
#print axioms postfixed_in_iter_wen_witness
#print axioms postfixed_in_iter_becoming_witness
#print axioms postfixed_in_iter_equiv
#print axioms iter_iff_all_wen_witness
#print axioms iter_iff_all_becoming_witness
#print axioms iter_iff_all_equiv
#print axioms iter_largest_wen_witness
#print axioms iter_largest_becoming_witness
#print axioms iter_largest_equiv
#print axioms iter_shift_wen_witness
#print axioms iter_shift_becoming_witness
#print axioms iter_shift_equiv
#print axioms iter_persists_from_all_wen_witness
#print axioms iter_persists_from_all_becoming_witness
#print axioms iter_persists_from_all_equiv
#print axioms not_iter_of_not_succ_wen_witness
#print axioms not_iter_of_not_succ_becoming_witness
#print axioms not_iter_of_not_succ_equiv
#print axioms iter_iff_gfp_of_bounded_wen_witness
#print axioms iter_iff_gfp_of_bounded_becoming_witness
#print axioms iter_iff_gfp_of_bounded_equiv
#print axioms iter_iff_gfp_iff_bounded_wen_witness
#print axioms iter_iff_gfp_iff_bounded_becoming_witness
#print axioms iter_iff_gfp_iff_bounded_equiv
#print axioms iter_iff_gfp_wen_witness
#print axioms iter_iff_gfp_becoming_witness
#print axioms iter_iff_gfp_equiv
#print axioms gives_mono_wen_witness
#print axioms gives_mono_becoming_witness
#print axioms gives_mono_equiv
#print axioms imp_iff_iter_gives_wen_witness
#print axioms imp_iff_iter_gives_becoming_witness
#print axioms imp_iff_iter_gives_equiv
#print axioms iter_succ_wen_witness
#print axioms iter_succ_becoming_witness
#print axioms iter_succ_equiv
#print axioms gives_start_wen_witness
#print axioms gives_start_becoming_witness
#print axioms gives_start_equiv
#print axioms iter_gives_persists_wen_witness
#print axioms iter_gives_persists_becoming_witness
#print axioms iter_gives_persists_equiv
#print axioms iter_shortens_wen_witness
#print axioms iter_shortens_becoming_witness
#print axioms iter_shortens_equiv
#print axioms iter_within_length_wen_witness
#print axioms iter_within_length_becoming_witness
#print axioms iter_within_length_equiv
#print axioms iter_within_pred_length_wen_witness
#print axioms iter_within_pred_length_becoming_witness
#print axioms iter_within_pred_length_equiv

end WenCoreEquiv.DerivePredIter
