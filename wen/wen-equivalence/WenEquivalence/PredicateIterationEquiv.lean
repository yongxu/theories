/-
  PredicateIterationEquiv.lean — Structural equivalence proof between
  `DaoliKernelExport` (compiled from `daoli-wasm/wen-becoming/迭核.wen` via
  `daoli-elab` + `daoli-goal` and verified on both frozen `daoli_kernel_wasm.wasm`
  and Wave 1 `wen-kernel.wasm`) and `Becoming.Kernel.PredicateIteration` (26/26 theorems).

  Pure `Init`-only (axiom-free, hole-free, zero propositional/functional extensionality) structural
  `↔` bridges: zero theorem cross-citations in `_equiv` proofs (`bad_refs = 0`).
-/
import Becoming.Kernel.PredicateIteration
import WenExport.PredicateIterationExport

set_option autoImplicit false

namespace WenEquivalence.PredicateIteration

open DaoliKernelExport

universe u

-- ============================================================================
-- 1. Core Data & Logic Bridges (DNat ↔ Nat, List ↔ List, Mem ↔ ∈, DAnd ↔ And)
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

theorem deq_iff_eq {α : Sort _} {a b : α} : DEq α a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by cases h; exact DEq.refl⟩

theorem dfalse_iff_false : DFalse ↔ False :=
  ⟨fun h => (nomatch h), fun h => False.elim h⟩

theorem dtrue_iff_true : DTrue ↔ True :=
  ⟨fun _ => True.intro, fun _ => DTrue.intro⟩

theorem dand_iff_and {P Q : Prop} : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => by cases h with | conj hp hq => exact ⟨hp, hq⟩,
   fun ⟨hp, hq⟩ => DAnd.conj hp hq⟩

theorem dor_iff_or {P Q : Prop} : DOr P Q ↔ P ∨ Q :=
  ⟨fun h => by cases h with | inl hp => exact Or.inl hp | inr hq => exact Or.inr hq,
   fun h => by cases h with | inl hp => exact DOr.inl hp | inr hq => exact DOr.inr hq⟩

theorem dexists_iff_exists {α : Sort _} {P : α → Prop} :
    DaoliKernelExport.Exists α P ↔ ∃ x : α, P x :=
  ⟨fun h => by cases h with | mk x hx => exact ⟨x, hx⟩,
   fun ⟨x, hx⟩ => DaoliKernelExport.Exists.mk x hx⟩

def listToLean {α : Type _} : DaoliKernelExport.List α → _root_.List α
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons x xs => x :: listToLean xs

def listToWen {α : Type _} : _root_.List α → DaoliKernelExport.List α
  | [] => DaoliKernelExport.List.nil
  | x :: xs => DaoliKernelExport.List.cons x (listToWen xs)

theorem list_roundtrip_wen {α : Type _} (l : DaoliKernelExport.List α) :
    listToWen (listToLean l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (DaoliKernelExport.List.cons x) ih

theorem list_roundtrip_lean {α : Type _} (l : _root_.List α) :
    listToLean (listToWen l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (_root_.List.cons x) ih

theorem length_listToLean {α : Type _} (l : DaoliKernelExport.List α) :
    natOfDn (DaoliKernelExport.length α l) = (listToLean l).length := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

theorem length_listToWen {α : Type _} (l : _root_.List α) :
    DaoliKernelExport.length α (listToWen l) = dnOfNat l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg DNat.succ ih

theorem mem_iff_listToLean {α : Type _} (x : α) (l : DaoliKernelExport.List α) :
    DaoliKernelExport.Mem α x l ↔ x ∈ listToLean l := by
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

theorem mem_iff_listToWen {α : Type _} (x : α) (l : _root_.List α) :
    DaoliKernelExport.Mem α x (listToWen l) ↔ x ∈ l := by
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

-- ============================================================================
-- 2. Iteration & Predicate Bridges (zero extensionality via MonotoneStep)
-- ============================================================================

def monoToLean {S : Type _} {Φ : (S → Prop) → S → Prop}
    (h : DaoliKernelExport.MonotoneStep S Φ) : Becoming.Iteration.MonotoneStep Φ :=
  fun {X Y} hSub y hy => h X Y hSub y hy

def monoToWen {S : Type _} {Φ : (S → Prop) → S → Prop}
    (h : Becoming.Iteration.MonotoneStep Φ) : DaoliKernelExport.MonotoneStep S Φ :=
  fun _ _ hSub y hy => h hSub y hy

theorem iter_dn_iff {S : Type _} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop}
    (hMono : DaoliKernelExport.MonotoneStep S Φ) :
    ∀ (n : Nat) (y : S),
      DaoliKernelExport.iter S Φ V₀ (dnOfNat n) y ↔ Becoming.Iteration.iter Φ V₀ n y
  | 0, _ => ⟨fun h => h, fun h => h⟩
  | n + 1, y =>
    ⟨fun h => hMono _ _ (fun z hz => (iter_dn_iff hMono n z).mp hz) y h,
     fun h => hMono _ _ (fun z hz => (iter_dn_iff hMono n z).mpr hz) y h⟩

theorem iter_nat_iff {S : Type _} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop}
    (hMono : DaoliKernelExport.MonotoneStep S Φ) (n : DNat) (y : S) :
    DaoliKernelExport.iter S Φ V₀ n y ↔ Becoming.Iteration.iter Φ V₀ (natOfDn n) y := by
  have h := @iter_dn_iff S Φ V₀ hMono (natOfDn n) y
  rw [dnat_roundtrip] at h
  exact h

theorem gfp_iff {S : Type _} (Φ : (S → Prop) → S → Prop) (y : S) :
    DaoliKernelExport.Gfp S Φ y ↔ Becoming.Kernel.Modal.Gfp Φ y := by
  constructor
  · intro h
    cases h with
    | mk K hK =>
      cases hK with
      | conj hPost hKy => exact ⟨K, hPost, hKy⟩
  · intro h
    cases h with
    | intro K hK =>
      exact DaoliKernelExport.Exists.mk K (DAnd.conj hK.1 hK.2)

theorem givesStep_iff {S : Type _} {Ψ : (S → Prop) → S → Prop}
    (hMono : Becoming.Iteration.MonotoneStep Ψ)
    {G₁ G₂ : Prop} (hG : G₁ ↔ G₂)
    {X₁ X₂ : S → Prop} (hX : ∀ z, X₁ z ↔ X₂ z) (z : S) :
    DaoliKernelExport.givesStep S Ψ G₁ X₁ z ↔
      Becoming.Iteration.givesStep Ψ G₂ X₂ z := by
  constructor
  · intro h k
    exact hG.mp (h (hMono (fun t (f : X₂ t → G₂) (x₁ : X₁ t) => hG.mpr (f ((hX t).mp x₁))) z k))
  · intro h k
    exact hG.mpr (h (hMono (fun t (f : X₁ t → G₁) (x₂ : X₂ t) => hG.mp (f ((hX t).mpr x₂))) z k))

theorem commutes_iff {S : Type _} {Ψ : (S → Prop) → S → Prop}
    (hMono : Becoming.Iteration.MonotoneStep Ψ)
    {G₁ G₂ : Prop} (hG : G₁ ↔ G₂) :
    DaoliKernelExport.CommutesWithImplication S Ψ G₁ ↔
      Becoming.Iteration.CommutesWithImplication Ψ G₂ := by
  constructor
  · intro h W z hOuter hInner
    have hOuter' : Ψ (fun t => (W t → G₁) → G₁) z :=
      hMono (fun t (f : (W t → G₂) → G₂) (k : W t → G₁) => hG.mpr (f (fun hw => hG.mp (k hw)))) z hOuter
    exact hG.mp (h W z hOuter' (fun hw => hG.mpr (hInner hw)))
  · intro h W z hOuter hInner
    have hOuter' : Ψ (fun t => (W t → G₂) → G₂) z :=
      hMono (fun t (f : (W t → G₁) → G₁) (k : W t → G₂) => hG.mp (f (fun hw => hG.mpr (k hw)))) z hOuter
    exact hG.mpr (h W z hOuter' (fun hw => hG.mp (hInner hw)))

theorem iter_gives_dn_iff {S : Type _} {Ψ : (S → Prop) → S → Prop}
    (hMono : Becoming.Iteration.MonotoneStep Ψ) (W₀ : S → Prop)
    {G₁ G₂ : Prop} (hG : G₁ ↔ G₂) (n : Nat) (z : S) :
    DaoliKernelExport.iter S (DaoliKernelExport.givesStep S Ψ G₁)
        (fun x => W₀ x → G₁) (dnOfNat n) z ↔
      Becoming.Iteration.iter (Becoming.Iteration.givesStep Ψ G₂)
        (fun x => W₀ x → G₂) n z := by
  induction n generalizing z with
  | zero =>
    constructor
    · intro h hw
      exact hG.mp (h hw)
    · intro h hw
      exact hG.mpr (h hw)
  | succ n ih =>
    exact givesStep_iff hMono hG ih z

theorem iter_gives_nat_iff {S : Type _} {Ψ : (S → Prop) → S → Prop}
    (hMono : Becoming.Iteration.MonotoneStep Ψ) (W₀ : S → Prop)
    {G₁ G₂ : Prop} (hG : G₁ ↔ G₂) (n : DNat) (z : S) :
    DaoliKernelExport.iter S (DaoliKernelExport.givesStep S Ψ G₁)
        (fun x => W₀ x → G₁) n z ↔
      Becoming.Iteration.iter (Becoming.Iteration.givesStep Ψ G₂)
        (fun x => W₀ x → G₂) (natOfDn n) z := by
  have h := iter_gives_dn_iff hMono W₀ hG (natOfDn n) z
  rw [dnat_roundtrip] at h
  exact h

def decOfDecidable {P : Prop} : Decidable P → Dec P
  | isTrue h => Dec.isTrue h
  | isFalse h => Dec.isFalse (fun hp => False.elim (h hp))

def decidableOfDec {P : Prop} : Dec P → Decidable P
  | Dec.isTrue h => isTrue h
  | Dec.isFalse h => isFalse (fun hp => (nomatch h hp))

-- ============================================================================
-- 3. All 26 PredicateIteration Equivalence Theorems (26/26 = 100%)
-- ============================================================================

-- 1. remove_mem
def remove_mem_wen_stmt : Prop :=
  ∀ {X : Type u} (l : DaoliKernelExport.List X) (x : X),
    DaoliKernelExport.Mem X x l →
    DaoliKernelExport.Exists (DaoliKernelExport.List X) (fun l' =>
      DAnd (DEq DNat (DNat.succ (DaoliKernelExport.length X l')) (DaoliKernelExport.length X l))
        (∀ y : X, DaoliKernelExport.Mem X y l →
          DOr (DEq X y x) (DaoliKernelExport.Mem X y l')))

def remove_mem_becoming_stmt : Prop :=
  ∀ {X : Type u} {l : _root_.List X} {x : X}, x ∈ l →
    ∃ l' : _root_.List X, l'.length + 1 = l.length ∧ ∀ y, y ∈ l → y = x ∨ y ∈ l'

theorem remove_mem_wen_witness : remove_mem_wen_stmt.{u} :=
  fun l x h => DaoliKernelExport.remove_mem _ l x h

theorem remove_mem_becoming_witness : remove_mem_becoming_stmt.{u} :=
  fun {_ _ _} h => Becoming.remove_mem h

theorem remove_mem_equiv : remove_mem_wen_stmt.{u} ↔ remove_mem_becoming_stmt.{u} := by
  constructor
  · intro h X l x hx
    cases h (listToWen l) x ((mem_iff_listToWen x l).mpr hx) with
    | mk l' hl' =>
      cases hl' with
      | conj hLen hCov =>
        refine ⟨listToLean l', ?_, ?_⟩
        · have hLen' := congrArg natOfDn (deq_iff_eq.mp hLen)
          change natOfDn (DaoliKernelExport.length X l') + 1 =
              natOfDn (DaoliKernelExport.length X (listToWen l)) at hLen'
          rw [length_listToLean, length_listToWen, nat_roundtrip] at hLen'
          exact hLen'
        · intro y hy
          cases hCov y ((mem_iff_listToWen y l).mpr hy) with
          | inl hEq => exact Or.inl (deq_iff_eq.mp hEq)
          | inr hMem => exact Or.inr ((mem_iff_listToLean y l').mp hMem)
  · intro h X l x hx
    cases h ((mem_iff_listToLean x l).mp hx) with
    | intro l' hl' =>
      refine DaoliKernelExport.Exists.mk (listToWen l') (DAnd.conj ?_ ?_)
      · refine deq_iff_eq.mpr ?_
        have hLen := congrArg dnOfNat hl'.1
        change dnOfNat (l'.length + 1) = dnOfNat (listToLean l).length at hLen
        change DNat.succ (dnOfNat l'.length) = dnOfNat (listToLean l).length at hLen
        rw [← length_listToWen l', ← length_listToLean l, dnat_roundtrip] at hLen
        exact hLen
      · intro y hy
        cases hl'.2 y ((mem_iff_listToLean y l).mp hy) with
        | inl hEq => exact DOr.inl (deq_iff_eq.mpr hEq)
        | inr hMem => exact DOr.inr ((mem_iff_listToWen y l').mpr hMem)

-- 2. gather_listed
def gather_listed_wen_stmt : Prop :=
  ∀ {A : Type u} (D : A → Prop) (G : Prop) (members : DaoliKernelExport.List A),
    (∀ a : A, DaoliKernelExport.Mem A a members → ((D a → G) → G)) →
    ((∀ a : A, DaoliKernelExport.Mem A a members → D a) → G) → G

def gather_listed_becoming_stmt : Prop :=
  ∀ {A : Type u} (D : A → Prop) (G : Prop) (members : _root_.List A),
    (∀ a, a ∈ members → (D a → G) → G) → ((∀ a, a ∈ members → D a) → G) → G

theorem gather_listed_wen_witness : gather_listed_wen_stmt.{u} :=
  fun D G members each finish => DaoliKernelExport.gather_listed _ D G members each finish

theorem gather_listed_becoming_witness : gather_listed_becoming_stmt.{u} :=
  fun {_} _ _ members each finish => Becoming.gather_listed members each finish

theorem gather_listed_equiv : gather_listed_wen_stmt.{u} ↔ gather_listed_becoming_stmt.{u} := by
  constructor
  · intro h A D G members each finish
    exact h D G (listToWen members)
      (fun a ha => each a ((mem_iff_listToWen a members).mp ha))
      (fun hall => finish (fun a ha => hall a ((mem_iff_listToWen a members).mpr ha)))
  · intro h A D G members each finish
    exact h D G (listToLean members)
      (fun a ha => each a ((mem_iff_listToLean a members).mpr ha))
      (fun hall => finish (fun a ha => hall a ((mem_iff_listToLean a members).mp ha)))

-- 3. iter_iff_stages
def iter_iff_stages_wen_stmt : Prop :=
  ∀ {T : Type u} (Φ : (T → Prop) → T → Prop) (start : T → Prop) (stage : DNat → T → Prop),
    DaoliKernelExport.MonotoneStep T Φ →
    (∀ z : T, DAnd (start z → stage DNat.zero z) (stage DNat.zero z → start z)) →
    (∀ (n : DNat) (z : T), DAnd (Φ (stage n) z → stage (DNat.succ n) z)
      (stage (DNat.succ n) z → Φ (stage n) z)) →
    ∀ (n : DNat) (z : T), DAnd (DaoliKernelExport.iter T Φ start n z → stage n z)
      (stage n z → DaoliKernelExport.iter T Φ start n z)

def iter_iff_stages_becoming_stmt : Prop :=
  ∀ {T : Type u} {Φ : (T → Prop) → T → Prop} {start : T → Prop}
    {stage : Nat → T → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    (∀ z, start z ↔ stage 0 z) →
    (∀ n z, Φ (stage n) z ↔ stage (n + 1) z) →
    ∀ n z, Becoming.Iteration.iter Φ start n z ↔ stage n z

theorem iter_iff_stages_wen_witness : iter_iff_stages_wen_stmt.{u} :=
  fun Φ start stage mono zero next n z =>
    DaoliKernelExport.iter_iff_stages _ Φ start stage mono zero next n z

theorem iter_iff_stages_becoming_witness : iter_iff_stages_becoming_stmt.{u} :=
  fun {_ _ _ _} mono zero next n z => Becoming.Iteration.iter_iff_stages mono zero next n z

theorem iter_iff_stages_equiv : iter_iff_stages_wen_stmt.{u} ↔ iter_iff_stages_becoming_stmt.{u} := by
  constructor
  · intro h T Φ start stage mono zero next n z
    have hMono := monoToWen mono
    have hD := h Φ start (fun d => stage (natOfDn d)) hMono
      (fun w => let hZ := zero w; dand_iff_and.mpr ⟨hZ.1, hZ.2⟩)
      (fun d w => let hN := next (natOfDn d) w; dand_iff_and.mpr ⟨hN.1, hN.2⟩)
      (dnOfNat n) z
    have hIff := dand_iff_and.mp hD
    rw [nat_roundtrip] at hIff
    exact ⟨fun hi => hIff.1 ((@iter_dn_iff T Φ start hMono n z).mpr hi),
           fun hs => (@iter_dn_iff T Φ start hMono n z).mp (hIff.2 hs)⟩
  · intro h T Φ start stage mono zero next n z
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    have hIff := @h T Φ start (fun m => stage (dnOfNat m)) hMono
      (fun w => let hZ := dand_iff_and.mp (zero w); ⟨hZ.1, hZ.2⟩)
      (fun m w => let hN := dand_iff_and.mp (next (dnOfNat m) w); ⟨hN.1, hN.2⟩)
      (natOfDn n) z
    rw [dnat_roundtrip] at hIff
    exact dand_iff_and.mpr
      ⟨fun hi => hIff.1 ((@iter_nat_iff T Φ start mono n z).mp hi),
       fun hs => (@iter_nat_iff T Φ start mono n z).mpr (hIff.2 hs)⟩

-- 4. iter_pred
def iter_pred_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    (∀ y : S, Φ V₀ y → V₀ y) →
    ∀ (n : DNat) (y : S),
      DaoliKernelExport.iter S Φ V₀ (DNat.succ n) y → DaoliKernelExport.iter S Φ V₀ n y

def iter_pred_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    (∀ y, Φ V₀ y → V₀ y) →
    ∀ n y, Becoming.Iteration.iter Φ V₀ (n + 1) y → Becoming.Iteration.iter Φ V₀ n y

theorem iter_pred_wen_witness : iter_pred_wen_stmt.{u} :=
  fun Φ V₀ mono start n y h => DaoliKernelExport.iter_pred _ Φ V₀ mono start n y h

theorem iter_pred_becoming_witness : iter_pred_becoming_stmt.{u} :=
  fun {_ _ _} mono start n y h => Becoming.Iteration.iter_pred mono start n y h

theorem iter_pred_equiv : iter_pred_wen_stmt.{u} ↔ iter_pred_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono start n y hy
    have hMono := monoToWen mono
    exact (@iter_dn_iff S Φ V₀ hMono n y).mp
      (h Φ V₀ hMono start (dnOfNat n) y ((@iter_dn_iff S Φ V₀ hMono (n + 1) y).mpr hy))
  · intro h S Φ V₀ mono start n y hy
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    exact (@iter_nat_iff S Φ V₀ mono n y).mpr
      (@h S Φ V₀ hMono start (natOfDn n) y ((@iter_nat_iff S Φ V₀ mono (DNat.succ n) y).mp hy))

-- 5. prefixed_above_iter
def prefixed_above_iter_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    ∀ (K : S → Prop), (∀ y : S, V₀ y → K y) → (∀ y : S, Φ K y → K y) →
    ∀ (n : DNat) (y : S), DaoliKernelExport.iter S Φ V₀ n y → K y

def prefixed_above_iter_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    ∀ {K : S → Prop}, (∀ y, V₀ y → K y) → (∀ y, Φ K y → K y) →
    ∀ n y, Becoming.Iteration.iter Φ V₀ n y → K y

theorem prefixed_above_iter_wen_witness : prefixed_above_iter_wen_stmt.{u} :=
  fun Φ V₀ mono K above pre n y h =>
    DaoliKernelExport.prefixed_above_iter _ Φ V₀ mono K above pre n y h

theorem prefixed_above_iter_becoming_witness : prefixed_above_iter_becoming_stmt.{u} :=
  fun {_ _ _} mono {_} above pre n y h => Becoming.Iteration.prefixed_above_iter mono above pre n y h

theorem prefixed_above_iter_equiv :
    prefixed_above_iter_wen_stmt.{u} ↔ prefixed_above_iter_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono K above pre n y hy
    have hMono := monoToWen mono
    exact h Φ V₀ hMono K above pre (dnOfNat n) y ((@iter_dn_iff S Φ V₀ hMono n y).mpr hy)
  · intro h S Φ V₀ mono K above pre n y hy
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    exact @h S Φ V₀ hMono K above pre (natOfDn n) y ((@iter_nat_iff S Φ V₀ mono n y).mp hy)

-- 6. iter_within
def iter_within_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    (∀ y : S, Φ V₀ y → V₀ y) →
    ∀ (n : DNat) (y : S), DaoliKernelExport.iter S Φ V₀ n y → V₀ y

def iter_within_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    (∀ y, Φ V₀ y → V₀ y) →
    ∀ n y, Becoming.Iteration.iter Φ V₀ n y → V₀ y

theorem iter_within_wen_witness : iter_within_wen_stmt.{u} :=
  fun Φ V₀ mono start n y h => DaoliKernelExport.iter_within _ Φ V₀ mono start n y h

theorem iter_within_becoming_witness : iter_within_becoming_stmt.{u} :=
  fun {_ _ _} mono start n y h => Becoming.Iteration.iter_within mono start n y h

theorem iter_within_equiv : iter_within_wen_stmt.{u} ↔ iter_within_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono start n y hy
    have hMono := monoToWen mono
    exact h Φ V₀ hMono start (dnOfNat n) y ((@iter_dn_iff S Φ V₀ hMono n y).mpr hy)
  · intro h S Φ V₀ mono start n y hy
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    exact @h S Φ V₀ hMono start (natOfDn n) y ((@iter_nat_iff S Φ V₀ mono n y).mp hy)

-- 7. extend_at_places
def extend_at_places_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    (∀ y : S, Φ V₀ y → V₀ y) →
    ∀ (n : DNat) (left : DaoliKernelExport.List S),
      DEq DNat (DaoliKernelExport.length S left) n →
      (∀ z : S, V₀ z →
        DOr (DaoliKernelExport.Mem S z left) (DaoliKernelExport.iter S Φ V₀ (DNat.succ n) z)) →
      ∀ y : S, DaoliKernelExport.iter S Φ V₀ n y → DaoliKernelExport.iter S Φ V₀ (DNat.succ n) y

def extend_at_places_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    (∀ y, Φ V₀ y → V₀ y) →
    ∀ (n : Nat) (left : _root_.List S), left.length = n →
      (∀ z, V₀ z → z ∈ left ∨ Becoming.Iteration.iter Φ V₀ (n + 1) z) →
      ∀ y, Becoming.Iteration.iter Φ V₀ n y → Becoming.Iteration.iter Φ V₀ (n + 1) y

theorem extend_at_places_wen_witness : extend_at_places_wen_stmt.{u} :=
  fun Φ V₀ mono start n left hLen hCov y h =>
    DaoliKernelExport.extend_at_places _ Φ V₀ mono start n left hLen hCov y h

theorem extend_at_places_becoming_witness : extend_at_places_becoming_stmt.{u} :=
  fun {_ _ _} mono start n left hLen hCov y h =>
    Becoming.Iteration.extend_at_places mono start n left hLen hCov y h

theorem extend_at_places_equiv : extend_at_places_wen_stmt.{u} ↔ extend_at_places_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono start n left hLen hCov y hy
    have hMono := monoToWen mono
    have hLen' : DEq DNat (DaoliKernelExport.length S (listToWen left)) (dnOfNat n) := by
      refine deq_iff_eq.mpr ?_
      rw [length_listToWen]
      exact congrArg dnOfNat hLen
    have hCov' : ∀ z : S, V₀ z →
        DOr (DaoliKernelExport.Mem S z (listToWen left))
          (DaoliKernelExport.iter S Φ V₀ (DNat.succ (dnOfNat n)) z) := by
      intro z hz
      cases hCov z hz with
      | inl hm => exact DOr.inl ((mem_iff_listToWen z left).mpr hm)
      | inr hi => exact DOr.inr ((@iter_dn_iff S Φ V₀ hMono (n + 1) z).mpr hi)
    exact (@iter_dn_iff S Φ V₀ hMono (n + 1) y).mp
      (h Φ V₀ hMono start (dnOfNat n) (listToWen left) hLen' hCov' y ((@iter_dn_iff S Φ V₀ hMono n y).mpr hy))
  · intro h S Φ V₀ mono start n left hLen hCov y hy
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    have hLen' : (listToLean left).length = natOfDn n := by
      rw [← length_listToLean left]
      exact congrArg natOfDn (deq_iff_eq.mp hLen)
    have hCov' : ∀ z, V₀ z →
        z ∈ listToLean left ∨ Becoming.Iteration.iter Φ V₀ (natOfDn n + 1) z := by
      intro z hz
      cases hCov z hz with
      | inl hm => exact Or.inl ((mem_iff_listToLean z left).mp hm)
      | inr hi => exact Or.inr ((@iter_nat_iff S Φ V₀ mono (DNat.succ n) z).mp hi)
    exact (@iter_nat_iff S Φ V₀ mono (DNat.succ n) y).mpr
      (@h S Φ V₀ hMono start (natOfDn n) (listToLean left) hLen' hCov' y ((@iter_nat_iff S Φ V₀ mono n y).mp hy))

-- 8. iter_persists
def iter_persists_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    (∀ y : S, Φ V₀ y → V₀ y) →
    ∀ (all : DaoliKernelExport.List S),
      (∀ x : S, V₀ x → DaoliKernelExport.Mem S x all) →
      ∀ y : S,
        DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y →
        DaoliKernelExport.iter S Φ V₀ (DNat.succ (DaoliKernelExport.length S all)) y

def iter_persists_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    (∀ y, Φ V₀ y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) → ∀ {y : S},
      Becoming.Iteration.iter Φ V₀ all.length y →
      Becoming.Iteration.iter Φ V₀ (all.length + 1) y

theorem iter_persists_wen_witness : iter_persists_wen_stmt.{u} :=
  fun Φ V₀ mono start all within y h =>
    DaoliKernelExport.iter_persists _ Φ V₀ mono start all within y h

theorem iter_persists_becoming_witness : iter_persists_becoming_stmt.{u} :=
  fun {_ _ _} mono start {_} within {_} h => Becoming.Iteration.iter_persists mono start within h

theorem iter_persists_equiv : iter_persists_wen_stmt.{u} ↔ iter_persists_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono start all within y hy
    have hMono := monoToWen mono
    have hy' : DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S (listToWen all)) y := by
      rw [length_listToWen]
      exact (@iter_dn_iff S Φ V₀ hMono all.length y).mpr hy
    have hR := h Φ V₀ hMono start (listToWen all)
      (fun x hx => (mem_iff_listToWen x all).mpr (within x hx)) y hy'
    rw [length_listToWen] at hR
    exact (@iter_dn_iff S Φ V₀ hMono (all.length + 1) y).mp hR
  · intro h S Φ V₀ mono start all within y hy
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    have hy' : Becoming.Iteration.iter Φ V₀ (listToLean all).length y := by
      rw [← length_listToLean all]
      exact (@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mp hy
    have hR := @h S Φ V₀ hMono start (listToLean all) (fun x hx => (mem_iff_listToLean x all).mp (within x hx)) y hy'
    rw [← length_listToLean all] at hR
    exact (@iter_nat_iff S Φ V₀ mono (DNat.succ (DaoliKernelExport.length S all)) y).mpr hR

-- 9. iter_postfixed
def iter_postfixed_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    (∀ y : S, Φ V₀ y → V₀ y) →
    ∀ (all : DaoliKernelExport.List S),
      (∀ x : S, V₀ x → DaoliKernelExport.Mem S x all) →
      ∀ y : S,
        DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y →
        Φ (DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all)) y

def iter_postfixed_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    (∀ y, Φ V₀ y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) →
      ∀ y, Becoming.Iteration.iter Φ V₀ all.length y →
        Φ (Becoming.Iteration.iter Φ V₀ all.length) y

theorem iter_postfixed_wen_witness : iter_postfixed_wen_stmt.{u} :=
  fun Φ V₀ mono start all within y h =>
    DaoliKernelExport.iter_postfixed _ Φ V₀ mono start all within y h

theorem iter_postfixed_becoming_witness : iter_postfixed_becoming_stmt.{u} :=
  fun {_ _ _} mono start {_} within y h => Becoming.Iteration.iter_postfixed mono start within y h

theorem iter_postfixed_equiv : iter_postfixed_wen_stmt.{u} ↔ iter_postfixed_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono start all within y hy
    have hMono := monoToWen mono
    have hy' : DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S (listToWen all)) y := by
      rw [length_listToWen]
      exact (@iter_dn_iff S Φ V₀ hMono all.length y).mpr hy
    have hR := h Φ V₀ hMono start (listToWen all)
      (fun x hx => (mem_iff_listToWen x all).mpr (within x hx)) y hy'
    rw [length_listToWen] at hR
    exact mono (fun z hz => (@iter_dn_iff S Φ V₀ hMono all.length z).mp hz) y hR
  · intro h S Φ V₀ mono start all within y hy
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    have hy' : Becoming.Iteration.iter Φ V₀ (listToLean all).length y := by
      rw [← length_listToLean all]
      exact (@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mp hy
    have hR := @h S Φ V₀ hMono start (listToLean all) (fun x hx => (mem_iff_listToLean x all).mp (within x hx)) y hy'
    rw [← length_listToLean all] at hR
    exact mono _ _ (fun z hz => (@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) z).mpr hz) y hR

-- 10. postfixed_in_iter
def postfixed_in_iter_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    ∀ (K : S → Prop), (∀ y : S, K y → V₀ y) → (∀ y : S, K y → Φ K y) →
    ∀ (n : DNat) (y : S), K y → DaoliKernelExport.iter S Φ V₀ n y

def postfixed_in_iter_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    ∀ {K : S → Prop}, (∀ y, K y → V₀ y) → (∀ y, K y → Φ K y) →
    ∀ n y, K y → Becoming.Iteration.iter Φ V₀ n y

theorem postfixed_in_iter_wen_witness : postfixed_in_iter_wen_stmt.{u} :=
  fun Φ V₀ mono K inside post n y h =>
    DaoliKernelExport.postfixed_in_iter _ Φ V₀ mono K inside post n y h

theorem postfixed_in_iter_becoming_witness : postfixed_in_iter_becoming_stmt.{u} :=
  fun {_ _ _} mono {_} inside post n y h => Becoming.Iteration.postfixed_in_iter mono inside post n y h

theorem postfixed_in_iter_equiv :
    postfixed_in_iter_wen_stmt.{u} ↔ postfixed_in_iter_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono K inside post n y hk
    have hMono := monoToWen mono
    exact (@iter_dn_iff S Φ V₀ hMono n y).mp (h Φ V₀ hMono K inside post (dnOfNat n) y hk)
  · intro h S Φ V₀ mono K inside post n y hk
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    exact (@iter_nat_iff S Φ V₀ mono n y).mpr (@h S Φ V₀ hMono K inside post (natOfDn n) y hk)

-- 11. iter_iff_all
def iter_iff_all_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    (∀ y : S, Φ V₀ y → V₀ y) →
    ∀ (all : DaoliKernelExport.List S),
      (∀ x : S, V₀ x → DaoliKernelExport.Mem S x all) →
      ∀ y : S,
        DAnd (DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y →
                ∀ n : DNat, DaoliKernelExport.iter S Φ V₀ n y)
             ((∀ n : DNat, DaoliKernelExport.iter S Φ V₀ n y) →
                DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y)

def iter_iff_all_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    (∀ y, Φ V₀ y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) → ∀ {y : S},
      Becoming.Iteration.iter Φ V₀ all.length y ↔ ∀ n, Becoming.Iteration.iter Φ V₀ n y

theorem iter_iff_all_wen_witness : iter_iff_all_wen_stmt.{u} :=
  fun Φ V₀ mono start all within y =>
    DaoliKernelExport.iter_iff_all _ Φ V₀ mono start all within y

theorem iter_iff_all_becoming_witness : iter_iff_all_becoming_stmt.{u} :=
  fun {_ _ _} mono start {_} within {_} => Becoming.Iteration.iter_iff_all mono start within

theorem iter_iff_all_equiv : iter_iff_all_wen_stmt.{u} ↔ iter_iff_all_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono start all within y
    have hMono := monoToWen mono
    have hD := dand_iff_and.mp
      (h Φ V₀ hMono start (listToWen all) (fun x hx => (mem_iff_listToWen x all).mpr (within x hx)) y)
    rw [length_listToWen] at hD
    constructor
    · intro hl n
      exact (@iter_dn_iff S Φ V₀ hMono n y).mp (hD.1 ((@iter_dn_iff S Φ V₀ hMono all.length y).mpr hl) (dnOfNat n))
    · intro hall
      exact (@iter_dn_iff S Φ V₀ hMono all.length y).mp
        (hD.2 (fun d => (@iter_nat_iff S Φ V₀ hMono d y).mpr (hall (natOfDn d))))
  · intro h S Φ V₀ mono start all within y
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    have hB := @h S Φ V₀ hMono start (listToLean all)
      (fun x hx => (mem_iff_listToLean x all).mp (within x hx)) y
    rw [← length_listToLean all] at hB
    refine dand_iff_and.mpr ⟨?_, ?_⟩
    · intro hl n
      exact (@iter_nat_iff S Φ V₀ mono n y).mpr
        (hB.1 ((@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mp hl) (natOfDn n))
    · intro hall
      exact (@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mpr
        (hB.2 (fun n => (@iter_dn_iff S Φ V₀ mono n y).mp (hall (dnOfNat n))))

-- 12. iter_largest
def iter_largest_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    (∀ y : S, Φ V₀ y → V₀ y) →
    ∀ (all : DaoliKernelExport.List S),
      (∀ x : S, V₀ x → DaoliKernelExport.Mem S x all) →
      DAnd (∀ y : S, DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y → V₀ y)
           (DAnd (∀ y : S, DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y →
                    Φ (DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all)) y)
                 (∀ K : S → Prop, (∀ y : S, K y → V₀ y) → (∀ y : S, K y → Φ K y) →
                    ∀ y : S, K y → DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y))

def iter_largest_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    (∀ y, Φ V₀ y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) →
      let L := Becoming.Iteration.iter Φ V₀ all.length
      (∀ y, L y → V₀ y) ∧ (∀ y, L y → Φ L y) ∧
        ∀ K : S → Prop, (∀ y, K y → V₀ y) → (∀ y, K y → Φ K y) → ∀ y, K y → L y

theorem iter_largest_wen_witness : iter_largest_wen_stmt.{u} :=
  fun Φ V₀ mono start all within =>
    DaoliKernelExport.iter_largest _ Φ V₀ mono start all within

theorem iter_largest_becoming_witness : iter_largest_becoming_stmt.{u} :=
  fun {_ _ _} mono start {_} within => Becoming.Iteration.iter_largest mono start within

theorem iter_largest_equiv : iter_largest_wen_stmt.{u} ↔ iter_largest_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono start all within
    have hMono := monoToWen mono
    have hD := dand_iff_and.mp
      (h Φ V₀ hMono start (listToWen all) (fun x hx => (mem_iff_listToWen x all).mpr (within x hx)))
    have hD2 := dand_iff_and.mp hD.2
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      have hy' : DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S (listToWen all)) y := by
        rw [length_listToWen]
        exact (@iter_dn_iff S Φ V₀ hMono all.length y).mpr hy
      exact hD.1 y hy'
    · intro y hy
      have hy' : DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S (listToWen all)) y := by
        rw [length_listToWen]
        exact (@iter_dn_iff S Φ V₀ hMono all.length y).mpr hy
      have hStep := hD2.1 y hy'
      rw [length_listToWen] at hStep
      exact mono (fun z hz => (@iter_dn_iff S Φ V₀ hMono all.length z).mp hz) y hStep
    · intro K hKV hKF y hk
      have hK := hD2.2 K hKV hKF y hk
      rw [length_listToWen] at hK
      exact (@iter_dn_iff S Φ V₀ hMono all.length y).mp hK
  · intro h S Φ V₀ mono start all within
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    have hB := @h S Φ V₀ hMono start (listToLean all)
      (fun x hx => (mem_iff_listToLean x all).mp (within x hx))
    refine dand_iff_and.mpr ⟨?_, dand_iff_and.mpr ⟨?_, ?_⟩⟩
    · intro y hy
      have hy' : Becoming.Iteration.iter Φ V₀ (listToLean all).length y := by
        rw [← length_listToLean all]
        exact (@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mp hy
      exact hB.1 y hy'
    · intro y hy
      have hy' : Becoming.Iteration.iter Φ V₀ (listToLean all).length y := by
        rw [← length_listToLean all]
        exact (@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mp hy
      have hStep := hB.2.1 y hy'
      rw [← length_listToLean all] at hStep
      exact mono _ _ (fun z hz => (@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) z).mpr hz) y hStep
    · intro K hKV hKF y hk
      have hK := hB.2.2 K hKV hKF y hk
      rw [← length_listToLean all] at hK
      exact (@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mpr hK

-- 13. iter_shift
def iter_shift_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    ∀ (U : S → Prop),
      (∀ y : S, DAnd (V₀ y → Φ U y) (Φ U y → V₀ y)) →
      ∀ (n : DNat) (y : S),
        DAnd (DaoliKernelExport.iter S Φ V₀ n y → DaoliKernelExport.iter S Φ U (DNat.succ n) y)
             (DaoliKernelExport.iter S Φ U (DNat.succ n) y → DaoliKernelExport.iter S Φ V₀ n y)

def iter_shift_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    ∀ {U : S → Prop}, (∀ y, V₀ y ↔ Φ U y) →
    ∀ n y, Becoming.Iteration.iter Φ V₀ n y ↔ Becoming.Iteration.iter Φ U (n + 1) y

theorem iter_shift_wen_witness : iter_shift_wen_stmt.{u} :=
  fun Φ V₀ mono U first n y => DaoliKernelExport.iter_shift _ Φ V₀ mono U first n y

theorem iter_shift_becoming_witness : iter_shift_becoming_stmt.{u} :=
  fun {_ _ _} mono {_} first n y => Becoming.Iteration.iter_shift mono first n y

theorem iter_shift_equiv : iter_shift_wen_stmt.{u} ↔ iter_shift_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono U first n y
    have hMono := monoToWen mono
    have hMono := monoToWen mono
    have hD := dand_iff_and.mp
      (h Φ V₀ hMono U (fun w => let fw := first w; dand_iff_and.mpr ⟨fw.1, fw.2⟩) (dnOfNat n) y)
    constructor
    · intro hv
      exact (@iter_dn_iff S Φ U hMono (n + 1) y).mp (hD.1 ((@iter_dn_iff S Φ V₀ hMono n y).mpr hv))
    · intro hu
      exact (@iter_dn_iff S Φ V₀ hMono n y).mp (hD.2 ((@iter_dn_iff S Φ U hMono (n + 1) y).mpr hu))
  · intro h S Φ V₀ mono U first n y
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    have hB := @h S Φ V₀ hMono U (fun w => let fw := dand_iff_and.mp (first w); ⟨fw.1, fw.2⟩) (natOfDn n) y
    refine dand_iff_and.mpr ⟨?_, ?_⟩
    · intro hv
      exact (@iter_nat_iff S Φ U mono (DNat.succ n) y).mpr (hB.1 ((@iter_nat_iff S Φ V₀ mono n y).mp hv))
    · intro hu
      exact (@iter_nat_iff S Φ V₀ mono n y).mpr (hB.2 ((@iter_nat_iff S Φ U mono (DNat.succ n) y).mp hu))

-- 14. iter_persists_from_all
def iter_persists_from_all_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    ∀ (all : DaoliKernelExport.List S),
      (∀ x : S, DaoliKernelExport.Mem S x all) →
      (∀ y : S, DAnd (V₀ y → Φ (fun _ => DTrue) y) (Φ (fun _ => DTrue) y → V₀ y)) →
      ∀ (n : DNat), DEq DNat (DaoliKernelExport.length S all) (DNat.succ n) →
      ∀ y : S, DaoliKernelExport.iter S Φ V₀ n y → DaoliKernelExport.iter S Φ V₀ (DNat.succ n) y

def iter_persists_from_all_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    ∀ {all : _root_.List S}, (∀ x, x ∈ all) →
      (∀ y, V₀ y ↔ Φ (fun _ => True) y) →
      ∀ {n : Nat}, all.length = n + 1 → ∀ {y : S},
        Becoming.Iteration.iter Φ V₀ n y → Becoming.Iteration.iter Φ V₀ (n + 1) y

theorem iter_persists_from_all_wen_witness : iter_persists_from_all_wen_stmt.{u} :=
  fun Φ V₀ mono all every first n hLen y h =>
    DaoliKernelExport.iter_persists_from_all _ Φ V₀ mono all every first n hLen y h

theorem iter_persists_from_all_becoming_witness : iter_persists_from_all_becoming_stmt.{u} :=
  fun {_ _ _} mono {_} every first {_} hLen {_} h =>
    Becoming.Iteration.iter_persists_from_all mono every first hLen h

theorem iter_persists_from_all_equiv :
    iter_persists_from_all_wen_stmt.{u} ↔ iter_persists_from_all_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono all every first n hLen y hy
    have hMono := monoToWen mono
    have hFirst : ∀ w : S, DAnd (V₀ w → Φ (fun _ => DTrue) w) (Φ (fun _ => DTrue) w → V₀ w) :=
      fun w => dand_iff_and.mpr
        ⟨fun hv => mono (fun _ _ => DTrue.intro) w ((first w).mp hv),
         fun hf => (first w).mpr (mono (fun _ _ => True.intro) w hf)⟩
    have hLen' : DEq DNat (DaoliKernelExport.length S (listToWen all)) (DNat.succ (dnOfNat n)) := by
      refine deq_iff_eq.mpr ?_
      rw [length_listToWen]
      exact congrArg dnOfNat hLen
    exact (@iter_dn_iff S Φ V₀ hMono (n + 1) y).mp
      (h Φ V₀ hMono (listToWen all) (fun x => (mem_iff_listToWen x all).mpr (every x))
        hFirst (dnOfNat n) hLen' y ((@iter_dn_iff S Φ V₀ hMono n y).mpr hy))
  · intro h S Φ V₀ mono all every first n hLen y hy
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    have hFirst : ∀ w, V₀ w ↔ Φ (fun _ => True) w := fun w =>
      ⟨fun hv => mono _ _ (fun _ _ => True.intro) w ((dand_iff_and.mp (first w)).1 hv),
       fun hf => (dand_iff_and.mp (first w)).2 (mono _ _ (fun _ _ => DTrue.intro) w hf)⟩
    have hLen' : (listToLean all).length = natOfDn n + 1 := by
      rw [← length_listToLean all]
      exact congrArg natOfDn (deq_iff_eq.mp hLen)
    exact (@iter_nat_iff S Φ V₀ mono (DNat.succ n) y).mpr
      (@h S Φ V₀ hMono (listToLean all) (fun x => (mem_iff_listToLean x all).mp (every x)) hFirst (natOfDn n) hLen' y
        ((@iter_nat_iff S Φ V₀ mono n y).mp hy))

-- 15. not_iter_of_not_succ
def not_iter_of_not_succ_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    (∀ y : S, Φ V₀ y → V₀ y) →
    ∀ (all : DaoliKernelExport.List S),
      (∀ x : S, V₀ x → DaoliKernelExport.Mem S x all) →
      ∀ y : S,
        (DaoliKernelExport.iter S Φ V₀ (DNat.succ (DaoliKernelExport.length S all)) y → DFalse) →
        DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y → DFalse

def not_iter_of_not_succ_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    (∀ y, Φ V₀ y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) → ∀ {y : S},
      ¬ Becoming.Iteration.iter Φ V₀ (all.length + 1) y →
      ¬ Becoming.Iteration.iter Φ V₀ all.length y

theorem not_iter_of_not_succ_wen_witness : not_iter_of_not_succ_wen_stmt.{u} :=
  fun Φ V₀ mono start all within y hNot h =>
    DaoliKernelExport.not_iter_of_not_succ _ Φ V₀ mono start all within y hNot h

theorem not_iter_of_not_succ_becoming_witness : not_iter_of_not_succ_becoming_stmt.{u} :=
  fun {_ _ _} mono start {_} within {_} hNot h =>
    Becoming.Iteration.not_iter_of_not_succ mono start within hNot h

theorem not_iter_of_not_succ_equiv :
    not_iter_of_not_succ_wen_stmt.{u} ↔ not_iter_of_not_succ_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono start all within y hNot hy
    have hMono := monoToWen mono
    have hNot' : DaoliKernelExport.iter S Φ V₀
        (DNat.succ (DaoliKernelExport.length S (listToWen all))) y → DFalse := by
      intro hSucc
      rw [length_listToWen] at hSucc
      exact dfalse_iff_false.mpr (hNot ((@iter_dn_iff S Φ V₀ hMono (all.length + 1) y).mp hSucc))
    have hy' : DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S (listToWen all)) y := by
      rw [length_listToWen]
      exact (@iter_dn_iff S Φ V₀ hMono all.length y).mpr hy
    exact dfalse_iff_false.mp
      (h Φ V₀ hMono start (listToWen all) (fun x hx => (mem_iff_listToWen x all).mpr (within x hx))
        y hNot' hy')
  · intro h S Φ V₀ mono start all within y hNot hy
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    have hNot' : ¬ Becoming.Iteration.iter Φ V₀ ((listToLean all).length + 1) y := by
      intro hSucc
      rw [← length_listToLean all] at hSucc
      exact dfalse_iff_false.mp
        (hNot ((@iter_nat_iff S Φ V₀ mono (DNat.succ (DaoliKernelExport.length S all)) y).mpr hSucc))
    have hy' : Becoming.Iteration.iter Φ V₀ (listToLean all).length y := by
      rw [← length_listToLean all]
      exact (@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mp hy
    exact dfalse_iff_false.mpr
      (@h S Φ V₀ hMono start (listToLean all) (fun x hx => (mem_iff_listToLean x all).mp (within x hx)) y hNot' hy')

-- 16. iter_iff_gfp_of_bounded
def iter_iff_gfp_of_bounded_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    (∀ y : S, Φ V₀ y → V₀ y) →
    (∀ K : S → Prop, (∀ y : S, K y → Φ K y) → ∀ y : S, K y → V₀ y) →
    ∀ (all : DaoliKernelExport.List S),
      (∀ x : S, V₀ x → DaoliKernelExport.Mem S x all) →
      ∀ y : S,
        DAnd (DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y →
                DaoliKernelExport.Gfp S Φ y)
             (DaoliKernelExport.Gfp S Φ y →
                DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y)

def iter_iff_gfp_of_bounded_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    (∀ y, Φ V₀ y → V₀ y) →
    (∀ K : S → Prop, (∀ y, K y → Φ K y) → ∀ y, K y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) → ∀ y : S,
      Becoming.Iteration.iter Φ V₀ all.length y ↔ Becoming.Kernel.Modal.Gfp Φ y

theorem iter_iff_gfp_of_bounded_wen_witness : iter_iff_gfp_of_bounded_wen_stmt.{u} :=
  fun Φ V₀ mono start bounded all within y =>
    DaoliKernelExport.iter_iff_gfp_of_bounded _ Φ V₀ mono start bounded all within y

theorem iter_iff_gfp_of_bounded_becoming_witness : iter_iff_gfp_of_bounded_becoming_stmt.{u} :=
  fun {_ _ _} mono start bounded {_} within y =>
    Becoming.Iteration.iter_iff_gfp_of_bounded mono start bounded within y

theorem iter_iff_gfp_of_bounded_equiv :
    iter_iff_gfp_of_bounded_wen_stmt.{u} ↔ iter_iff_gfp_of_bounded_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono start bounded all within y
    have hMono := monoToWen mono
    have hD := dand_iff_and.mp
      (h Φ V₀ hMono start bounded (listToWen all)
        (fun x hx => (mem_iff_listToWen x all).mpr (within x hx)) y)
    rw [length_listToWen] at hD
    exact ⟨fun hi => (gfp_iff Φ y).mp (hD.1 ((@iter_dn_iff S Φ V₀ hMono all.length y).mpr hi)),
           fun hg => (@iter_dn_iff S Φ V₀ hMono all.length y).mp (hD.2 ((gfp_iff Φ y).mpr hg))⟩
  · intro h S Φ V₀ mono start bounded all within y
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    have hB := @h S Φ V₀ hMono start bounded (listToLean all)
      (fun x hx => (mem_iff_listToLean x all).mp (within x hx)) y
    rw [← length_listToLean all] at hB
    exact dand_iff_and.mpr
      ⟨fun hi => (gfp_iff Φ y).mpr (hB.1 ((@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mp hi)),
       fun hg => (@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mpr (hB.2 ((gfp_iff Φ y).mp hg))⟩

-- 17. iter_iff_gfp_iff_bounded
def iter_iff_gfp_iff_bounded_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    (∀ y : S, Φ V₀ y → V₀ y) →
    ∀ (all : DaoliKernelExport.List S),
      (∀ x : S, V₀ x → DaoliKernelExport.Mem S x all) →
      DAnd ((∀ y : S, DAnd (DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y →
                              DaoliKernelExport.Gfp S Φ y)
                           (DaoliKernelExport.Gfp S Φ y →
                              DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y)) →
            ∀ K : S → Prop, (∀ y : S, K y → Φ K y) → ∀ y : S, K y → V₀ y)
           ((∀ K : S → Prop, (∀ y : S, K y → Φ K y) → ∀ y : S, K y → V₀ y) →
            ∀ y : S, DAnd (DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y →
                            DaoliKernelExport.Gfp S Φ y)
                         (DaoliKernelExport.Gfp S Φ y →
                            DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y))

def iter_iff_gfp_iff_bounded_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    (∀ y, Φ V₀ y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) →
      ((∀ y, Becoming.Iteration.iter Φ V₀ all.length y ↔ Becoming.Kernel.Modal.Gfp Φ y) ↔
        ∀ K : S → Prop, (∀ y, K y → Φ K y) → ∀ y, K y → V₀ y)

theorem iter_iff_gfp_iff_bounded_wen_witness : iter_iff_gfp_iff_bounded_wen_stmt.{u} :=
  fun Φ V₀ mono start all within =>
    DaoliKernelExport.iter_iff_gfp_iff_bounded _ Φ V₀ mono start all within

theorem iter_iff_gfp_iff_bounded_becoming_witness : iter_iff_gfp_iff_bounded_becoming_stmt.{u} :=
  fun {_ _ _} mono start {_} within => Becoming.Iteration.iter_iff_gfp_iff_bounded mono start within

theorem iter_iff_gfp_iff_bounded_equiv :
    iter_iff_gfp_iff_bounded_wen_stmt.{u} ↔ iter_iff_gfp_iff_bounded_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono start all within
    have hMono := monoToWen mono
    have hD := dand_iff_and.mp
      (h Φ V₀ hMono start (listToWen all) (fun x hx => (mem_iff_listToWen x all).mpr (within x hx)))
    constructor
    · intro hEquiv
      refine hD.1 (fun y => ?_)
      have hY := hEquiv y
      rw [length_listToWen]
      exact dand_iff_and.mpr
        ⟨fun hi => (gfp_iff Φ y).mpr (hY.1 ((@iter_dn_iff S Φ V₀ hMono all.length y).mp hi)),
         fun hg => (@iter_dn_iff S Φ V₀ hMono all.length y).mpr (hY.2 ((gfp_iff Φ y).mp hg))⟩
    · intro hBnd y
      have hY := dand_iff_and.mp (hD.2 hBnd y)
      rw [length_listToWen] at hY
      exact ⟨fun hi => (gfp_iff Φ y).mp (hY.1 ((@iter_dn_iff S Φ V₀ hMono all.length y).mpr hi)),
             fun hg => (@iter_dn_iff S Φ V₀ hMono all.length y).mp (hY.2 ((gfp_iff Φ y).mpr hg))⟩
  · intro h S Φ V₀ mono start all within
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    have hB := @h S Φ V₀ hMono start (listToLean all)
      (fun x hx => (mem_iff_listToLean x all).mp (within x hx))
    refine dand_iff_and.mpr ⟨?_, ?_⟩
    · intro hEquiv
      refine hB.1 (fun y => ?_)
      have hY := dand_iff_and.mp (hEquiv y)
      rw [← length_listToLean all]
      exact ⟨fun hi => (gfp_iff Φ y).mp (hY.1 ((@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mpr hi)),
             fun hg => (@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mp (hY.2 ((gfp_iff Φ y).mpr hg))⟩
    · intro hBnd y
      have hY := hB.2 hBnd y
      rw [← length_listToLean all] at hY
      exact dand_iff_and.mpr
        ⟨fun hi => (gfp_iff Φ y).mpr (hY.1 ((@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mp hi)),
         fun hg => (@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mpr (hY.2 ((gfp_iff Φ y).mp hg))⟩

-- 18. iter_iff_gfp
def iter_iff_gfp_wen_stmt : Prop :=
  ∀ {S : Type u} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Φ →
    (∀ (X : S → Prop) (y : S), Φ X y → V₀ y) →
    ∀ (all : DaoliKernelExport.List S),
      (∀ x : S, V₀ x → DaoliKernelExport.Mem S x all) →
      ∀ y : S,
        DAnd (DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y →
                DaoliKernelExport.Gfp S Φ y)
             (DaoliKernelExport.Gfp S Φ y →
                DaoliKernelExport.iter S Φ V₀ (DaoliKernelExport.length S all) y)

def iter_iff_gfp_becoming_stmt : Prop :=
  ∀ {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Φ →
    (∀ (X : S → Prop) (y : S), Φ X y → V₀ y) →
    ∀ {all : _root_.List S}, (∀ x, V₀ x → x ∈ all) → ∀ y : S,
      Becoming.Iteration.iter Φ V₀ all.length y ↔ Becoming.Kernel.Modal.Gfp Φ y

theorem iter_iff_gfp_wen_witness : iter_iff_gfp_wen_stmt.{u} :=
  fun Φ V₀ mono inside all within y =>
    DaoliKernelExport.iter_iff_gfp _ Φ V₀ mono inside all within y

theorem iter_iff_gfp_becoming_witness : iter_iff_gfp_becoming_stmt.{u} :=
  fun {_ _ _} mono inside {_} within y => Becoming.Iteration.iter_iff_gfp mono inside within y

theorem iter_iff_gfp_equiv : iter_iff_gfp_wen_stmt.{u} ↔ iter_iff_gfp_becoming_stmt.{u} := by
  constructor
  · intro h S Φ V₀ mono inside all within y
    have hMono := monoToWen mono
    have hD := dand_iff_and.mp
      (h Φ V₀ hMono inside (listToWen all) (fun x hx => (mem_iff_listToWen x all).mpr (within x hx)) y)
    rw [length_listToWen] at hD
    exact ⟨fun hi => (gfp_iff Φ y).mp (hD.1 ((@iter_dn_iff S Φ V₀ hMono all.length y).mpr hi)),
           fun hg => (@iter_dn_iff S Φ V₀ hMono all.length y).mp (hD.2 ((gfp_iff Φ y).mpr hg))⟩
  · intro h S Φ V₀ mono inside all within y
    have hMono : Becoming.Iteration.MonotoneStep Φ := monoToLean mono
    have hB := @h S Φ V₀ hMono inside (listToLean all) (fun x hx => (mem_iff_listToLean x all).mp (within x hx)) y
    rw [← length_listToLean all] at hB
    exact dand_iff_and.mpr
      ⟨fun hi => (gfp_iff Φ y).mpr (hB.1 ((@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mp hi)),
       fun hg => (@iter_nat_iff S Φ V₀ mono (DaoliKernelExport.length S all) y).mpr (hB.2 ((gfp_iff Φ y).mp hg))⟩

-- 19. gives_mono
def gives_mono_wen_stmt : Prop :=
  ∀ {S : Type u} (Ψ : (S → Prop) → S → Prop) (G : Prop),
    DaoliKernelExport.MonotoneStep S Ψ →
    DaoliKernelExport.MonotoneStep S (DaoliKernelExport.givesStep S Ψ G)

def gives_mono_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {G : Prop},
    Becoming.Iteration.MonotoneStep Ψ →
    Becoming.Iteration.MonotoneStep (Becoming.Iteration.givesStep Ψ G)

theorem gives_mono_wen_witness : gives_mono_wen_stmt.{u} :=
  fun Ψ G mono => DaoliKernelExport.gives_mono _ Ψ G mono

theorem gives_mono_becoming_witness : gives_mono_becoming_stmt.{u} :=
  fun {_ _ _} mono => Becoming.Iteration.gives_mono mono

theorem gives_mono_equiv : gives_mono_wen_stmt.{u} ↔ gives_mono_becoming_stmt.{u} :=
  ⟨fun h _ Ψ G mono {_ _} hSub z hG => h Ψ G (monoToWen mono) _ _ hSub z hG,
   fun h _ Ψ G mono _ _ hSub z hG => @h _ Ψ G (monoToLean mono) _ _ hSub z hG⟩

-- 20. imp_iff_iter_gives
def imp_iff_iter_gives_wen_stmt : Prop :=
  ∀ {S : Type u} (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop) (G : Prop),
    DaoliKernelExport.MonotoneStep S Ψ →
    DaoliKernelExport.CommutesWithImplication S Ψ G →
    ∀ (n : DNat) (z : S),
      DAnd ((DaoliKernelExport.iter S Ψ W₀ n z → G) →
              DaoliKernelExport.iter S (DaoliKernelExport.givesStep S Ψ G) (fun x => W₀ x → G) n z)
           (DaoliKernelExport.iter S (DaoliKernelExport.givesStep S Ψ G) (fun x => W₀ x → G) n z →
              (DaoliKernelExport.iter S Ψ W₀ n z → G))

def imp_iff_iter_gives_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop} {G : Prop},
    Becoming.Iteration.MonotoneStep Ψ →
    Becoming.Iteration.CommutesWithImplication Ψ G →
    ∀ n z, (Becoming.Iteration.iter Ψ W₀ n z → G) ↔
      Becoming.Iteration.iter (Becoming.Iteration.givesStep Ψ G) (fun x => W₀ x → G) n z

theorem imp_iff_iter_gives_wen_witness : imp_iff_iter_gives_wen_stmt.{u} :=
  fun Ψ W₀ G mono comm n z =>
    DaoliKernelExport.imp_iff_iter_gives _ Ψ W₀ G mono comm n z

theorem imp_iff_iter_gives_becoming_witness : imp_iff_iter_gives_becoming_stmt.{u} :=
  fun {_ _ _ _} mono comm n z => Becoming.Iteration.imp_iff_iter_gives mono comm n z

theorem imp_iff_iter_gives_equiv :
    imp_iff_iter_gives_wen_stmt.{u} ↔ imp_iff_iter_gives_becoming_stmt.{u} := by
  constructor
  · intro h S Ψ W₀ G mono comm n z
    have hMono := monoToWen mono
    have hD := dand_iff_and.mp (h Ψ W₀ G hMono comm (dnOfNat n) z)
    have hG : G ↔ G := Iff.rfl
    constructor
    · intro hImp
      refine (iter_gives_dn_iff mono W₀ hG n z).mp (hD.1 (fun hi => hImp ((@iter_dn_iff S Ψ W₀ hMono n z).mp hi)))
    · intro hGiv hi
      exact hD.2 ((iter_gives_dn_iff mono W₀ hG n z).mpr hGiv) ((@iter_dn_iff S Ψ W₀ hMono n z).mpr hi)
  · intro h S Ψ W₀ G mono comm n z
    have hMono : Becoming.Iteration.MonotoneStep Ψ := monoToLean mono
    have hB := @h S Ψ W₀ G hMono comm (natOfDn n) z
    have hG : G ↔ G := Iff.rfl
    refine dand_iff_and.mpr ⟨?_, ?_⟩
    · intro hImp
      exact (iter_gives_nat_iff hMono W₀ hG n z).mpr
        (hB.1 (fun hi => hImp ((@iter_nat_iff S Ψ W₀ mono n z).mpr hi)))
    · intro hGiv hi
      exact hB.2 ((iter_gives_nat_iff hMono W₀ hG n z).mp hGiv) ((@iter_nat_iff S Ψ W₀ mono n z).mp hi)

-- 21. iter_succ
def iter_succ_wen_stmt : Prop :=
  ∀ {S : Type u} (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Ψ →
    (∀ y : S, W₀ y → Ψ W₀ y) →
    ∀ (n : DNat) (z : S),
      DaoliKernelExport.iter S Ψ W₀ n z → DaoliKernelExport.iter S Ψ W₀ (DNat.succ n) z

def iter_succ_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Ψ →
    (∀ y, W₀ y → Ψ W₀ y) →
    ∀ n z, Becoming.Iteration.iter Ψ W₀ n z → Becoming.Iteration.iter Ψ W₀ (n + 1) z

theorem iter_succ_wen_witness : iter_succ_wen_stmt.{u} :=
  fun Ψ W₀ mono start n z h => DaoliKernelExport.iter_succ _ Ψ W₀ mono start n z h

theorem iter_succ_becoming_witness : iter_succ_becoming_stmt.{u} :=
  fun {_ _ _} mono start n z h => Becoming.Iteration.iter_succ mono start n z h

theorem iter_succ_equiv : iter_succ_wen_stmt.{u} ↔ iter_succ_becoming_stmt.{u} := by
  constructor
  · intro h S Ψ W₀ mono start n z hz
    have hMono := monoToWen mono
    exact (@iter_dn_iff S Ψ W₀ hMono (n + 1) z).mp
      (h Ψ W₀ hMono start (dnOfNat n) z ((@iter_dn_iff S Ψ W₀ hMono n z).mpr hz))
  · intro h S Ψ W₀ mono start n z hz
    have hMono : Becoming.Iteration.MonotoneStep Ψ := monoToLean mono
    exact (@iter_nat_iff S Ψ W₀ mono (DNat.succ n) z).mpr
      (@h S Ψ W₀ hMono start (natOfDn n) z ((@iter_nat_iff S Ψ W₀ mono n z).mp hz))

-- 22. gives_start
def gives_start_wen_stmt : Prop :=
  ∀ {S : Type u} (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop) (G : Prop),
    DaoliKernelExport.MonotoneStep S Ψ →
    (∀ y : S, W₀ y → Ψ W₀ y) →
    ∀ z : S, DaoliKernelExport.givesStep S Ψ G (fun t => W₀ t → G) z → (W₀ z → G)

def gives_start_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop} {G : Prop},
    Becoming.Iteration.MonotoneStep Ψ →
    (∀ y, W₀ y → Ψ W₀ y) →
    ∀ z : S, Becoming.Iteration.givesStep Ψ G (fun t => W₀ t → G) z → (W₀ z → G)

theorem gives_start_wen_witness : gives_start_wen_stmt.{u} :=
  fun Ψ W₀ G mono start z h => DaoliKernelExport.gives_start _ Ψ W₀ G mono start z h

theorem gives_start_becoming_witness : gives_start_becoming_stmt.{u} :=
  fun {_ _ _ _} mono start z h => Becoming.Iteration.gives_start mono start z h

theorem gives_start_equiv : gives_start_wen_stmt.{u} ↔ gives_start_becoming_stmt.{u} :=
  ⟨fun h _ Ψ W₀ G mono start z hz => h Ψ W₀ G (monoToWen mono) start z hz,
   fun h _ _ _ _ mono start z hz => h (monoToLean mono) start z hz⟩

-- 23. iter_gives_persists
def iter_gives_persists_wen_stmt : Prop :=
  ∀ {S : Type u} (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop) (G : Prop),
    DaoliKernelExport.MonotoneStep S Ψ →
    (∀ y : S, W₀ y → Ψ W₀ y) →
    DaoliKernelExport.CommutesWithImplication S Ψ G →
    ∀ (all : DaoliKernelExport.List S) (y : S),
      (∀ x : S, (W₀ x → G) → DaoliKernelExport.Mem S x all) →
      (DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S all) y → G) →
      DaoliKernelExport.iter S Ψ W₀ (DNat.succ (DaoliKernelExport.length S all)) y → G

def iter_gives_persists_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop} {G : Prop},
    Becoming.Iteration.MonotoneStep Ψ →
    (∀ y, W₀ y → Ψ W₀ y) →
    Becoming.Iteration.CommutesWithImplication Ψ G →
    ∀ {all : _root_.List S} {y : S},
      (∀ x, (W₀ x → G) → x ∈ all) →
      (Becoming.Iteration.iter Ψ W₀ all.length y → G) →
      Becoming.Iteration.iter Ψ W₀ (all.length + 1) y → G

theorem iter_gives_persists_wen_witness : iter_gives_persists_wen_stmt.{u} :=
  fun Ψ W₀ G mono start comm all y within h1 h2 =>
    DaoliKernelExport.iter_gives_persists _ Ψ W₀ G mono start comm all y within h1 h2

theorem iter_gives_persists_becoming_witness : iter_gives_persists_becoming_stmt.{u} :=
  fun {_ _ _ _} mono start comm {_ _} within h1 h2 =>
    Becoming.Iteration.iter_gives_persists mono start comm within h1 h2

theorem iter_gives_persists_equiv :
    iter_gives_persists_wen_stmt.{u} ↔ iter_gives_persists_becoming_stmt.{u} := by
  constructor
  · intro h S Ψ W₀ G mono start comm all y within h1 h2
    have hMono := monoToWen mono
    have h1' : DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S (listToWen all)) y → G := by
      rw [length_listToWen]
      exact fun hi => h1 ((@iter_dn_iff S Ψ W₀ hMono all.length y).mp hi)
    have h2' : DaoliKernelExport.iter S Ψ W₀ (DNat.succ (DaoliKernelExport.length S (listToWen all))) y := by
      rw [length_listToWen]
      exact (@iter_dn_iff S Ψ W₀ hMono (all.length + 1) y).mpr h2
    exact h Ψ W₀ G hMono start comm (listToWen all) y
      (fun x hx => (mem_iff_listToWen x all).mpr (within x hx)) h1' h2'
  · intro h S Ψ W₀ G mono start comm all y within h1 h2
    have hMono : Becoming.Iteration.MonotoneStep Ψ := monoToLean mono
    have h1' : Becoming.Iteration.iter Ψ W₀ (listToLean all).length y → G := by
      rw [← length_listToLean all]
      exact fun hi => h1 ((@iter_nat_iff S Ψ W₀ mono (DaoliKernelExport.length S all) y).mpr hi)
    have h2' : Becoming.Iteration.iter Ψ W₀ ((listToLean all).length + 1) y := by
      rw [← length_listToLean all]
      exact (@iter_nat_iff S Ψ W₀ mono (DNat.succ (DaoliKernelExport.length S all)) y).mp h2
    exact @h S Ψ W₀ G hMono start comm (listToLean all) y
      (fun x hx => (mem_iff_listToLean x all).mp (within x hx)) h1' h2'

-- 24. iter_shortens
def iter_shortens_wen_stmt : Prop :=
  ∀ {S : Type u} (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Ψ →
    (∀ y : S, W₀ y → Ψ W₀ y) →
    ∀ (all : DaoliKernelExport.List S) (y : S),
      DaoliKernelExport.CommutesWithImplication S Ψ
        (DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S all) y) →
      (∀ x : S, (W₀ x → DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S all) y) →
        DaoliKernelExport.Mem S x all) →
      DaoliKernelExport.iter S Ψ W₀ (DNat.succ (DaoliKernelExport.length S all)) y →
      DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S all) y

def iter_shortens_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Ψ →
    (∀ y, W₀ y → Ψ W₀ y) →
    ∀ {all : _root_.List S} {y : S},
      Becoming.Iteration.CommutesWithImplication Ψ (Becoming.Iteration.iter Ψ W₀ all.length y) →
      (∀ x, (W₀ x → Becoming.Iteration.iter Ψ W₀ all.length y) → x ∈ all) →
      Becoming.Iteration.iter Ψ W₀ (all.length + 1) y →
      Becoming.Iteration.iter Ψ W₀ all.length y

theorem iter_shortens_wen_witness : iter_shortens_wen_stmt.{u} :=
  fun Ψ W₀ mono start all y comm within h =>
    DaoliKernelExport.iter_shortens _ Ψ W₀ mono start all y comm within h

theorem iter_shortens_becoming_witness : iter_shortens_becoming_stmt.{u} :=
  fun {_ _ _} mono start {_ _} comm within h =>
    Becoming.Iteration.iter_shortens mono start comm within h

theorem iter_shortens_equiv : iter_shortens_wen_stmt.{u} ↔ iter_shortens_becoming_stmt.{u} := by
  constructor
  · intro h S Ψ W₀ mono start all y comm within hy
    have hMono := monoToWen mono
    have hIff : DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S (listToWen all)) y ↔
        Becoming.Iteration.iter Ψ W₀ all.length y := by
      rw [length_listToWen]
      exact @iter_dn_iff S Ψ W₀ hMono all.length y
    have comm' := (commutes_iff mono hIff).mpr comm
    have within' : ∀ x : S,
        (W₀ x → DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S (listToWen all)) y) →
        DaoliKernelExport.Mem S x (listToWen all) :=
      fun x hx => (mem_iff_listToWen x all).mpr (within x (fun hw => hIff.mp (hx hw)))
    have hy' : DaoliKernelExport.iter S Ψ W₀ (DNat.succ (DaoliKernelExport.length S (listToWen all))) y := by
      rw [length_listToWen]
      exact (@iter_dn_iff S Ψ W₀ hMono (all.length + 1) y).mpr hy
    exact hIff.mp (h Ψ W₀ hMono start (listToWen all) y comm' within' hy')
  · intro h S Ψ W₀ mono start all y comm within hy
    have hMono : Becoming.Iteration.MonotoneStep Ψ := monoToLean mono
    have hIff : DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S all) y ↔
        Becoming.Iteration.iter Ψ W₀ (listToLean all).length y := by
      rw [← length_listToLean all]
      exact @iter_nat_iff S Ψ W₀ mono (DaoliKernelExport.length S all) y
    have comm' := (commutes_iff hMono hIff).mp comm
    have within' : ∀ x,
        (W₀ x → Becoming.Iteration.iter Ψ W₀ (listToLean all).length y) → x ∈ listToLean all :=
      fun x hx => (mem_iff_listToLean x all).mp (within x (fun hw => hIff.mpr (hx hw)))
    have hy' : Becoming.Iteration.iter Ψ W₀ ((listToLean all).length + 1) y := by
      rw [← length_listToLean all]
      exact (@iter_nat_iff S Ψ W₀ mono (DNat.succ (DaoliKernelExport.length S all)) y).mp hy
    exact hIff.mpr (@h S Ψ W₀ hMono start (listToLean all) y comm' within' hy')

-- 25. iter_within_length
def iter_within_length_wen_stmt : Prop :=
  ∀ {S : Type u} (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Ψ →
    (∀ y : S, W₀ y → Ψ W₀ y) →
    ∀ (all : DaoliKernelExport.List S) (y : S),
      DaoliKernelExport.CommutesWithImplication S Ψ
        (DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S all) y) →
      (∀ x : S, (W₀ x → DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S all) y) →
        DaoliKernelExport.Mem S x all) →
      ∀ n : DNat,
        DaoliKernelExport.iter S Ψ W₀ n y →
        DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S all) y

def iter_within_length_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Ψ →
    (∀ y, W₀ y → Ψ W₀ y) →
    ∀ {all : _root_.List S} {y : S},
      Becoming.Iteration.CommutesWithImplication Ψ (Becoming.Iteration.iter Ψ W₀ all.length y) →
      (∀ x, (W₀ x → Becoming.Iteration.iter Ψ W₀ all.length y) → x ∈ all) →
      ∀ n, Becoming.Iteration.iter Ψ W₀ n y → Becoming.Iteration.iter Ψ W₀ all.length y

theorem iter_within_length_wen_witness : iter_within_length_wen_stmt.{u} :=
  fun Ψ W₀ mono start all y comm within n h =>
    DaoliKernelExport.iter_within_length _ Ψ W₀ mono start all y comm within n h

theorem iter_within_length_becoming_witness : iter_within_length_becoming_stmt.{u} :=
  fun {_ _ _} mono start {_ _} comm within n h =>
    Becoming.Iteration.iter_within_length mono start comm within n h

theorem iter_within_length_equiv :
    iter_within_length_wen_stmt.{u} ↔ iter_within_length_becoming_stmt.{u} := by
  constructor
  · intro h S Ψ W₀ mono start all y comm within n hy
    have hMono := monoToWen mono
    have hIff : DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S (listToWen all)) y ↔
        Becoming.Iteration.iter Ψ W₀ all.length y := by
      rw [length_listToWen]
      exact @iter_dn_iff S Ψ W₀ hMono all.length y
    have comm' := (commutes_iff mono hIff).mpr comm
    have within' : ∀ x : S,
        (W₀ x → DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S (listToWen all)) y) →
        DaoliKernelExport.Mem S x (listToWen all) :=
      fun x hx => (mem_iff_listToWen x all).mpr (within x (fun hw => hIff.mp (hx hw)))
    exact hIff.mp (h Ψ W₀ hMono start (listToWen all) y comm' within' (dnOfNat n)
      ((@iter_dn_iff S Ψ W₀ hMono n y).mpr hy))
  · intro h S Ψ W₀ mono start all y comm within n hy
    have hMono : Becoming.Iteration.MonotoneStep Ψ := monoToLean mono
    have hIff : DaoliKernelExport.iter S Ψ W₀ (DaoliKernelExport.length S all) y ↔
        Becoming.Iteration.iter Ψ W₀ (listToLean all).length y := by
      rw [← length_listToLean all]
      exact @iter_nat_iff S Ψ W₀ mono (DaoliKernelExport.length S all) y
    have comm' := (commutes_iff hMono hIff).mp comm
    have within' : ∀ x,
        (W₀ x → Becoming.Iteration.iter Ψ W₀ (listToLean all).length y) → x ∈ listToLean all :=
      fun x hx => (mem_iff_listToLean x all).mp (within x (fun hw => hIff.mpr (hx hw)))
    exact hIff.mpr (@h S Ψ W₀ hMono start (listToLean all) y comm' within' (natOfDn n) ((@iter_nat_iff S Ψ W₀ mono n y).mp hy))

-- 26. iter_within_pred_length
def iter_within_pred_length_wen_stmt : Prop :=
  ∀ {S : Type u} (Ψ : (S → Prop) → S → Prop) (W₀ : S → Prop),
    DaoliKernelExport.MonotoneStep S Ψ →
    (∀ y : S, W₀ y → Ψ W₀ y) →
    ∀ (all : DaoliKernelExport.List S) (y : S) (n : DNat),
      (∀ x : S, DaoliKernelExport.Mem S x all) →
      DEq DNat (DaoliKernelExport.length S all) (DNat.succ n) →
      DaoliKernelExport.CommutesWithImplication S Ψ (DaoliKernelExport.iter S Ψ W₀ n y) →
      (∀ z : S,
        DAnd ((W₀ z → DaoliKernelExport.iter S Ψ W₀ n y) →
                DaoliKernelExport.givesStep S Ψ (DaoliKernelExport.iter S Ψ W₀ n y) (fun _ => DTrue) z)
             (DaoliKernelExport.givesStep S Ψ (DaoliKernelExport.iter S Ψ W₀ n y) (fun _ => DTrue) z →
                (W₀ z → DaoliKernelExport.iter S Ψ W₀ n y))) →
      ∀ m : DNat, DaoliKernelExport.iter S Ψ W₀ m y → DaoliKernelExport.iter S Ψ W₀ n y

def iter_within_pred_length_becoming_stmt : Prop :=
  ∀ {S : Type u} {Ψ : (S → Prop) → S → Prop} {W₀ : S → Prop},
    Becoming.Iteration.MonotoneStep Ψ →
    (∀ y, W₀ y → Ψ W₀ y) →
    ∀ {all : _root_.List S} {y : S} {n : Nat},
      (∀ x, x ∈ all) →
      all.length = n + 1 →
      Becoming.Iteration.CommutesWithImplication Ψ (Becoming.Iteration.iter Ψ W₀ n y) →
      (∀ z, (W₀ z → Becoming.Iteration.iter Ψ W₀ n y) ↔
        Becoming.Iteration.givesStep Ψ (Becoming.Iteration.iter Ψ W₀ n y) (fun _ => True) z) →
      ∀ m, Becoming.Iteration.iter Ψ W₀ m y → Becoming.Iteration.iter Ψ W₀ n y

theorem iter_within_pred_length_wen_witness : iter_within_pred_length_wen_stmt.{u} :=
  fun Ψ W₀ mono start all y n every len comm first m h =>
    DaoliKernelExport.iter_within_pred_length _ Ψ W₀ mono start all y n every len comm first m h

theorem iter_within_pred_length_becoming_witness : iter_within_pred_length_becoming_stmt.{u} :=
  fun {_ _ _} mono start {_ _ _} every len comm first m h =>
    Becoming.Iteration.iter_within_pred_length mono start every len comm first m h

theorem iter_within_pred_length_equiv :
    iter_within_pred_length_wen_stmt.{u} ↔ iter_within_pred_length_becoming_stmt.{u} := by
  constructor
  · intro h S Ψ W₀ mono start all y n every len comm first m hm
    have hMono := monoToWen mono
    have hIff := @iter_dn_iff S Ψ W₀ hMono n y
    have comm' := (commutes_iff mono hIff).mpr comm
    have len' : DEq DNat (DaoliKernelExport.length S (listToWen all)) (DNat.succ (dnOfNat n)) := by
      refine deq_iff_eq.mpr ?_
      rw [length_listToWen]
      exact congrArg dnOfNat len
    have hGiv : ∀ z : S,
        DaoliKernelExport.givesStep S Ψ (DaoliKernelExport.iter S Ψ W₀ (dnOfNat n) y) (fun _ => DTrue) z ↔
          Becoming.Iteration.givesStep Ψ (Becoming.Iteration.iter Ψ W₀ n y) (fun _ => True) z :=
      fun z => givesStep_iff mono hIff (fun _ => dtrue_iff_true) z
    have first' : ∀ z : S,
        DAnd ((W₀ z → DaoliKernelExport.iter S Ψ W₀ (dnOfNat n) y) →
                DaoliKernelExport.givesStep S Ψ (DaoliKernelExport.iter S Ψ W₀ (dnOfNat n) y) (fun _ => DTrue) z)
             (DaoliKernelExport.givesStep S Ψ (DaoliKernelExport.iter S Ψ W₀ (dnOfNat n) y) (fun _ => DTrue) z →
                (W₀ z → DaoliKernelExport.iter S Ψ W₀ (dnOfNat n) y)) := by
      intro z
      refine dand_iff_and.mpr ⟨?_, ?_⟩
      · intro hw
        exact (hGiv z).mpr ((first z).mp (fun h0 => hIff.mp (hw h0)))
      · intro hg hw
        exact hIff.mpr ((first z).mpr ((hGiv z).mp hg) hw)
    exact hIff.mp
      (h Ψ W₀ hMono start (listToWen all) y (dnOfNat n)
        (fun x => (mem_iff_listToWen x all).mpr (every x)) len' comm' first' (dnOfNat m)
        ((@iter_dn_iff S Ψ W₀ hMono m y).mpr hm))
  · intro h S Ψ W₀ mono start all y n every len comm first m hm
    have hMono : Becoming.Iteration.MonotoneStep Ψ := monoToLean mono
    have hIff := @iter_nat_iff S Ψ W₀ mono n y
    have comm' := (commutes_iff hMono hIff).mp comm
    have len' : (listToLean all).length = natOfDn n + 1 := by
      rw [← length_listToLean all]
      exact congrArg natOfDn (deq_iff_eq.mp len)
    have hGiv : ∀ z : S,
        DaoliKernelExport.givesStep S Ψ (DaoliKernelExport.iter S Ψ W₀ n y) (fun _ => DTrue) z ↔
          Becoming.Iteration.givesStep Ψ (Becoming.Iteration.iter Ψ W₀ (natOfDn n) y) (fun _ => True) z :=
      fun z => givesStep_iff hMono hIff (fun _ => dtrue_iff_true) z
    have first' : ∀ z,
        (W₀ z → Becoming.Iteration.iter Ψ W₀ (natOfDn n) y) ↔
          Becoming.Iteration.givesStep Ψ (Becoming.Iteration.iter Ψ W₀ (natOfDn n) y) (fun _ => True) z := by
      intro z
      have fz := dand_iff_and.mp (first z)
      constructor
      · intro hw
        exact (hGiv z).mp (fz.1 (fun h0 => hIff.mpr (hw h0)))
      · intro hg hw
        exact hIff.mp (fz.2 ((hGiv z).mpr hg) hw)
    exact hIff.mpr
      (@h S Ψ W₀ hMono start (listToLean all) y (natOfDn n) (fun x => (mem_iff_listToLean x all).mp (every x)) len' comm' first'
        (natOfDn m) ((@iter_nat_iff S Ψ W₀ mono m y).mp hm))

-- Bonus bridge for decidable iterate evaluator `iterDecidable`
noncomputable def iterDecidable_equiv {S : Type _} (Φ : (S → Prop) → S → Prop) (V₀ : S → Prop)
    (hMono : Becoming.Iteration.MonotoneStep Φ)
    (startW : ∀ y : S, Dec (V₀ y))
    (stepW : ∀ X : S → Prop, (∀ y : S, Dec (X y)) → ∀ y : S, Dec (Φ X y))
    (n : DNat) (y : S) :
    Decidable (Becoming.Iteration.iter Φ V₀ (natOfDn n) y) :=
  match DaoliKernelExport.iterDecidable S Φ V₀ startW stepW n y with
  | Dec.isTrue h => isTrue ((@iter_nat_iff S Φ V₀ (monoToWen hMono) n y).mp h)
  | Dec.isFalse h => isFalse (fun hi => (nomatch h ((@iter_nat_iff S Φ V₀ (monoToWen hMono) n y).mpr hi)))

-- ============================================================================
-- 4. Axiom Hygiene Audit Checks
-- ============================================================================

#print axioms remove_mem_equiv
#print axioms gather_listed_equiv
#print axioms iter_iff_stages_equiv
#print axioms iter_pred_equiv
#print axioms prefixed_above_iter_equiv
#print axioms iter_within_equiv
#print axioms extend_at_places_equiv
#print axioms iter_persists_equiv
#print axioms iter_postfixed_equiv
#print axioms postfixed_in_iter_equiv
#print axioms iter_iff_all_equiv
#print axioms iter_largest_equiv
#print axioms iter_shift_equiv
#print axioms iter_persists_from_all_equiv
#print axioms not_iter_of_not_succ_equiv
#print axioms iter_iff_gfp_of_bounded_equiv
#print axioms iter_iff_gfp_iff_bounded_equiv
#print axioms iter_iff_gfp_equiv
#print axioms gives_mono_equiv
#print axioms imp_iff_iter_gives_equiv
#print axioms iter_succ_equiv
#print axioms gives_start_equiv
#print axioms iter_gives_persists_equiv
#print axioms iter_shortens_equiv
#print axioms iter_within_length_equiv
#print axioms iter_within_pred_length_equiv
#print axioms iterDecidable_equiv

end WenEquivalence.PredicateIteration
