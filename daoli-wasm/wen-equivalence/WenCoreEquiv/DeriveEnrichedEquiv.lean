import Becoming.Kernel.Enriched
import WenCoreExport.DeriveEnrichedExport

set_option autoImplicit false

namespace WenCoreEquiv.DeriveEnriched

open DaoliKernelExport

universe u v w

/-!
Pure `Init`-only (axiom-free, hole-free, zero `propext`/`funext`/`simp`) equivalence bridge
between `Becoming.Kernel.Enriched` and `WenCoreExport/DeriveEnrichedExport.lean`
(`导/合阻导.wen`, 14 theorems: anti-scalarity + bounded-rank & antitone stabilization).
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

theorem dadd_eq_add (a b : DNat) : natOfDn (dadd a b) = natOfDn a + natOfDn b := by
  induction a with
  | zero => exact (Nat.zero_add (natOfDn b)).symm
  | succ a ih =>
    change natOfDn (dadd a b) + 1 = (natOfDn a + 1) + natOfDn b
    rw [ih, Nat.succ_add]

theorem pred_eq_pred (n : DNat) : natOfDn (p3_pred n) = Nat.pred (natOfDn n) := by
  cases n <;> rfl

theorem sub_eq_sub (a b : DNat) : natOfDn (p3_sub a b) = natOfDn a - natOfDn b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change natOfDn (p3_pred (p3_sub a b)) = natOfDn a - (natOfDn b + 1)
    rw [pred_eq_pred, ih]
    rfl

theorem dn_sub_eq (a b : Nat) : dnOfNat (a - b) = p3_sub (dnOfNat a) (dnOfNat b) :=
  natOfDn_inj ((nat_roundtrip _).trans ((congrArg₂ (· - ·) (nat_roundtrip a).symm (nat_roundtrip b).symm).trans (sub_eq_sub _ _).symm))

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

theorem dlt_iff_lt_dn (a b : DNat) : p3_Lt a b ↔ natOfDn a < natOfDn b :=
  dle_iff_le_dn (DNat.succ a) b

theorem dlt_iff_lt (a b : Nat) : p3_Lt (dnOfNat a) (dnOfNat b) ↔ a < b :=
  dle_iff_le (a + 1) b

theorem deq_iff_eq {α : Sort _} (a b : α) : DEq α a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by cases h; exact DEq.refl⟩

theorem dfalse_iff_false : DFalse ↔ False :=
  ⟨fun h => (nomatch h), fun h => False.elim h⟩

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

def poToLean {S : Type u} (P : Preorder.{u} S) : Becoming.Kernel.Enriched.Preorder S where
  le := PR_le.{u} S P
  refl := fun s => match P with | Preorder.mk _ hr _ => hr s
  trans := fun {a b c} h1 h2 => match P with | Preorder.mk _ _ ht => ht a b c h1 h2

def poToWen {S : Type u} (P : Becoming.Kernel.Enriched.Preorder S) : Preorder.{u} S :=
  Preorder.mk P.le P.refl (fun _ _ _ h1 h2 => P.trans h1 h2)

def tpToLean {S : Type u} (P : TotalPreorder.{u} S) : Becoming.Kernel.Enriched.TotalPreorder S where
  le := TP_le.{u} S P
  refl := fun s => match P with | TotalPreorder.mk _ hr _ _ => hr s
  trans := fun {a b c} h1 h2 => match P with | TotalPreorder.mk _ _ ht _ => ht a b c h1 h2
  total := fun s t => match P with | TotalPreorder.mk _ _ _ htot => (dor_iff_or _ _).mp (htot s t)

def tpToWen {S : Type u} (P : Becoming.Kernel.Enriched.TotalPreorder S) : TotalPreorder.{u} S :=
  TotalPreorder.mk P.le P.refl (fun _ _ _ h1 h2 => P.trans h1 h2)
    (fun s t => (dor_iff_or _ _).mpr (P.total s t))

noncomputable def brcToLean {N : DNat} (C : BoundedRankChain N) :
    Becoming.Kernel.Enriched.BoundedRankChain (natOfDn N) where
  rank := fun k => natOfDn (BRC_rank N C (dnOfNat k))
  mono := fun k => match C with | BoundedRankChain.mk _ hm _ => natLe_of_dnatLe (hm (dnOfNat k))
  bound := fun k => match C with | BoundedRankChain.mk _ _ hb => natLe_of_dnatLe (hb (dnOfNat k))

def brcToWen {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N) :
    BoundedRankChain (dnOfNat N) :=
  BoundedRankChain.mk (fun k => dnOfNat (C.rank (natOfDn k)))
    (fun k => dnatLe_of_natLe (C.mono (natOfDn k)))
    (fun k => dnatLe_of_natLe (C.bound (natOfDn k)))

theorem nestedProfiles_iff {C : Type u} {S : Type v} (live : C → S → Prop) :
    NestedProfiles.{u, v} C S live ↔ Becoming.Kernel.Enriched.NestedProfiles live :=
  ⟨fun h s t => (dor_iff_or _ _).mp (h s t),
   fun h s t => (dor_iff_or _ _).mpr (h s t)⟩

-- ============================================================================
-- 2. Section 1: Anti-Ranking / Anti-Scalarity (4 theorems)
-- ============================================================================

-- (1) total_refutes_crossed_relations

def total_refutes_crossed_relations_wen_stmt : Prop :=
  ∀ (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop),
    (∀ x y, DOr (le x y) (le y x)) →
    ∀ (c d : C) (a b : S),
      live c a → (live c b → DFalse) → live d b → (live d a → DFalse) →
      (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y) → DFalse

def total_refutes_crossed_relations_becoming_stmt : Prop :=
  ∀ {C : Type u} {S : Type v} (live : C → S → Prop) (le : S → S → Prop),
    (∀ x y, le x y ∨ le y x) →
    ∀ {c d : C} {a b : S},
      live c a → ¬ live c b → live d b → ¬ live d a →
      ¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y)

theorem total_refutes_crossed_relations_wen_witness :
    total_refutes_crossed_relations_wen_stmt.{u, v} :=
  @DaoliKernelExport.total_refutes_crossed_relations.{u, v}

theorem total_refutes_crossed_relations_becoming_witness :
    total_refutes_crossed_relations_becoming_stmt.{u, v} :=
  fun {_ _} live le hTot {_ _ _ _} hCA hCnB hDB hDnA =>
    Becoming.Kernel.Enriched.total_refutes_crossed_relations live le hTot hCA hCnB hDB hDnA

theorem total_refutes_crossed_relations_equiv :
    total_refutes_crossed_relations_wen_stmt.{u, v} ↔
      total_refutes_crossed_relations_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _} live le hTot {c d a b} hCA hCnB hDB hDnA hSafe =>
    (dfalse_iff_false).mp (hWen _ _ live le (fun x y => (dor_iff_or _ _).mpr (hTot x y))
      c d a b hCA (fun h => (dfalse_iff_false).mpr (hCnB h))
      hDB (fun h => (dfalse_iff_false).mpr (hDnA h)) hSafe),
   fun hBec C S live le hTot c d a b hCA hCnB hDB hDnA hSafe =>
    (dfalse_iff_false).mpr (hBec live le (fun x y => (dor_iff_or _ _).mp (hTot x y))
      hCA (fun h => (dfalse_iff_false).mp (hCnB h))
      hDB (fun h => (dfalse_iff_false).mp (hDnA h)) hSafe)⟩

-- (2) total_safe_iff_nested

def total_safe_iff_nested_wen_stmt : Prop :=
  ∀ (C : Type u) (S : Type v) (live : C → S → Prop),
    DAnd (DaoliKernelExport.Exists.{v + 2} (TotalPreorder.{v} S)
            (fun P => SafeOrder.{u, v} C S live (TP_le.{v} S P)) →
          NestedProfiles.{u, v} C S live)
         (NestedProfiles.{u, v} C S live →
          DaoliKernelExport.Exists.{v + 2} (TotalPreorder.{v} S)
            (fun P => SafeOrder.{u, v} C S live (TP_le.{v} S P)))

def total_safe_iff_nested_becoming_stmt : Prop :=
  ∀ {C : Type u} {S : Type v} (live : C → S → Prop),
    (∃ P : Becoming.Kernel.Enriched.TotalPreorder S, Becoming.Kernel.Enriched.SafeOrder live P.le) ↔
      Becoming.Kernel.Enriched.NestedProfiles live

theorem total_safe_iff_nested_wen_witness : total_safe_iff_nested_wen_stmt.{u, v} :=
  @DaoliKernelExport.total_safe_iff_nested.{u, v}

theorem total_safe_iff_nested_becoming_witness : total_safe_iff_nested_becoming_stmt.{u, v} :=
  fun {_ _} live => Becoming.Kernel.Enriched.total_safe_iff_nested live

theorem total_safe_iff_nested_equiv :
    total_safe_iff_nested_wen_stmt.{u, v} ↔ total_safe_iff_nested_becoming_stmt.{u, v} := by
  constructor
  · intro hWen C S live
    have hRaw := (dand_iff_and _ _).mp (hWen C S live)
    constructor
    · intro ⟨P, hSafe⟩
      exact (nestedProfiles_iff live).mp (hRaw.1 (DaoliKernelExport.Exists.mk (tpToWen P) hSafe))
    · intro hNest
      have ⟨P, hSafe⟩ := (dexists_iff_exists _).mp (hRaw.2 ((nestedProfiles_iff live).mpr hNest))
      exact ⟨tpToLean P, hSafe⟩
  · intro hBec C S live
    have hRaw := @hBec C S live
    refine (dand_iff_and _ _).mpr ⟨fun hEx => ?_, fun hNest => ?_⟩
    · have ⟨P, hSafe⟩ := (dexists_iff_exists _).mp hEx
      exact (nestedProfiles_iff live).mpr (hRaw.mp ⟨tpToLean P, hSafe⟩)
    · have ⟨P, hSafe⟩ := hRaw.mpr ((nestedProfiles_iff live).mp hNest)
      exact DaoliKernelExport.Exists.mk (tpToWen P) hSafe

-- (3) monotone_scalar_collapse

def monotone_scalar_collapse_wen_stmt : Prop :=
  ∀ (α : Type u) (V : Type v) (P : TotalPreorder.{v} V) (Viab : α → α → Prop)
    (a b : α), Viab a b → (Viab a a → DFalse) → (Viab b b → DFalse) →
    ∀ (J : α → V) (Cert : V → V → Prop),
      UpwardClosed.{v} V P Cert →
      DAnd (∀ x y, Viab x y → Cert (J x) (J y)) (∀ x y, Cert (J x) (J y) → Viab x y) → DFalse

def monotone_scalar_collapse_becoming_stmt : Prop :=
  ∀ {α : Type u} {V : Type v} (P : Becoming.Kernel.Enriched.TotalPreorder V) (Viab : α → α → Prop)
    {a b : α}, Viab a b → ¬ Viab a a → ¬ Viab b b →
    ∀ (J : α → V) (Cert : V → V → Prop),
      Becoming.Kernel.Enriched.UpwardClosed P Cert →
      ¬ ((∀ x y, Viab x y → Cert (J x) (J y)) ∧ (∀ x y, Cert (J x) (J y) → Viab x y))

theorem monotone_scalar_collapse_wen_witness : monotone_scalar_collapse_wen_stmt.{u, v} :=
  @DaoliKernelExport.monotone_scalar_collapse.{u, v}

theorem monotone_scalar_collapse_becoming_witness : monotone_scalar_collapse_becoming_stmt.{u, v} :=
  fun {_ _} P Viab {_ _} hComp hA hB J Cert hUp =>
    Becoming.Kernel.Enriched.monotone_scalar_collapse P Viab hComp hA hB J Cert hUp

theorem monotone_scalar_collapse_equiv :
    monotone_scalar_collapse_wen_stmt.{u, v} ↔ monotone_scalar_collapse_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _} P Viab {a b} hComp hA hB J Cert hUp hEquiv =>
    (dfalse_iff_false).mp (hWen _ _ (tpToWen P) Viab a b hComp
      ((dnot_iff_not _).mpr hA) ((dnot_iff_not _).mpr hB) J Cert hUp
      ((dand_iff_and _ _).mpr hEquiv)),
   fun hBec α V P Viab a b hComp hA hB J Cert hUp hEquiv =>
    (dfalse_iff_false).mpr (hBec (tpToLean P) Viab hComp
      ((dnot_iff_not _).mp hA) ((dnot_iff_not _).mp hB) J Cert hUp
      ((dand_iff_and _ _).mp hEquiv))⟩

-- (4) monotone_aggregator_clone_dominates

def monotone_aggregator_clone_dominates_wen_stmt : Prop :=
  ∀ (α : Type u) (V : Type v) (W : Type w) (P : TotalPreorder.{v} V) (Q : Preorder.{w} W)
    (G : V → V → W),
    (∀ x1 x2 y1 y2, TP_le.{v} V P x1 x2 → TP_le.{v} V P y1 y2 → PR_le.{w} W Q (G x1 y1) (G x2 y2)) →
    ∀ (J : α → V) (a b : α),
      DOr (PR_le.{w} W Q (G (J a) (J b)) (G (J a) (J a)))
          (PR_le.{w} W Q (G (J a) (J b)) (G (J b) (J b)))

def monotone_aggregator_clone_dominates_becoming_stmt : Prop :=
  ∀ {α : Type u} {V : Type v} {W : Type w}
    (P : Becoming.Kernel.Enriched.TotalPreorder V) (Q : Becoming.Kernel.Enriched.Preorder W)
    (G : V → V → W),
    (∀ x1 x2 y1 y2, P.le x1 x2 → P.le y1 y2 → Q.le (G x1 y1) (G x2 y2)) →
    ∀ (J : α → V) (a b : α),
      Q.le (G (J a) (J b)) (G (J a) (J a)) ∨ Q.le (G (J a) (J b)) (G (J b) (J b))

theorem monotone_aggregator_clone_dominates_wen_witness :
    monotone_aggregator_clone_dominates_wen_stmt.{u, v, w} :=
  @DaoliKernelExport.monotone_aggregator_clone_dominates.{u, v, w}

theorem monotone_aggregator_clone_dominates_becoming_witness :
    monotone_aggregator_clone_dominates_becoming_stmt.{u, v, w} :=
  fun {_ _ _} P Q G hMono J a b =>
    Becoming.Kernel.Enriched.monotone_aggregator_clone_dominates P Q G hMono J a b

theorem monotone_aggregator_clone_dominates_equiv :
    monotone_aggregator_clone_dominates_wen_stmt.{u, v, w} ↔
      monotone_aggregator_clone_dominates_becoming_stmt.{u, v, w} :=
  ⟨fun hWen {_ _ _} P Q G hMono J a b =>
    (dor_iff_or _ _).mp (hWen _ _ _ (tpToWen P) (poToWen Q) G hMono J a b),
   fun hBec α V W P Q G hMono J a b =>
    (dor_iff_or _ _).mpr (hBec (tpToLean P) (poToLean Q) G hMono J a b)⟩

-- ============================================================================
-- 3. Section 2: Witnessed Rank, BoundedRankChain & Antitone Stabilization (10 theorems)
-- ============================================================================

-- (5) witnessed_rank_steady_or_grown

def witnessed_rank_steady_or_grown_wen_stmt : Prop :=
  ∀ (G : DNat → DNat → Prop) (Steady : DNat → Prop) (N : DNat),
    (∀ j m, G j m → Le m N) →
    (∀ j m, G j m → DOr (Steady j) (G (DNat.succ j) (DNat.succ m))) →
    ∀ c, G DNat.zero c → ∀ j,
      DOr (DaoliKernelExport.Exists.{1} DNat fun k => DAnd (Le (dadd k c) N) (Steady k))
          (DaoliKernelExport.Exists.{1} DNat fun m => DAnd (Le (dadd j c) m) (G j m))

def witnessed_rank_steady_or_grown_becoming_stmt : Prop :=
  ∀ {G : Nat → Nat → Prop} {Steady : Nat → Prop} {N : Nat},
    (∀ j m, G j m → m ≤ N) →
    (∀ j m, G j m → Steady j ∨ G (j + 1) (m + 1)) →
    ∀ {c : Nat}, G 0 c → ∀ j : Nat,
      (∃ k, k + c ≤ N ∧ Steady k) ∨ (∃ m, j + c ≤ m ∧ G j m)

theorem witnessed_rank_steady_or_grown_wen_witness : witnessed_rank_steady_or_grown_wen_stmt :=
  DaoliKernelExport.witnessed_rank_steady_or_grown

theorem witnessed_rank_steady_or_grown_becoming_witness :
    witnessed_rank_steady_or_grown_becoming_stmt :=
  fun {_ _ _} hB hS {_} h0 j => Becoming.Kernel.Enriched.witnessed_rank_steady_or_grown hB hS h0 j

theorem witnessed_rank_steady_or_grown_equiv :
    witnessed_rank_steady_or_grown_wen_stmt ↔ witnessed_rank_steady_or_grown_becoming_stmt := by
  constructor
  · intro hWen G Steady N hB hS c h0 j
    have hB' : ∀ j m, G (natOfDn j) (natOfDn m) → Le m (dnOfNat N) :=
      fun j m h => dnatLe_of_natLe (hB (natOfDn j) (natOfDn m) h)
    have hS' : ∀ j m, G (natOfDn j) (natOfDn m) →
        DOr (Steady (natOfDn j)) (G (natOfDn (DNat.succ j)) (natOfDn (DNat.succ m))) :=
      fun j m h => (dor_iff_or _ _).mpr (hS (natOfDn j) (natOfDn m) h)
    have h0' : G (natOfDn DNat.zero) (natOfDn (dnOfNat c)) := by rw [nat_roundtrip]; exact h0
    match (dor_iff_or _ _).mp
        (hWen (fun j m => G (natOfDn j) (natOfDn m)) (fun k => Steady (natOfDn k))
          (dnOfNat N) hB' hS' (dnOfNat c) h0' (dnOfNat j)) with
    | Or.inl hEx =>
      have ⟨k, hk⟩ := (dexists_iff_exists _).mp hEx
      have ⟨hle, hst⟩ := (dand_iff_and _ _).mp hk
      refine Or.inl ⟨natOfDn k, ?_, hst⟩
      have h1 := natLe_of_dnatLe hle
      rw [dadd_eq_add, nat_roundtrip, nat_roundtrip] at h1
      exact h1
    | Or.inr hEx =>
      have ⟨m, hm⟩ := (dexists_iff_exists _).mp hEx
      have ⟨hle, hgm⟩ := (dand_iff_and _ _).mp hm
      refine Or.inr ⟨natOfDn m, ?_, hgm⟩
      have h1 := natLe_of_dnatLe hle
      rw [dadd_eq_add, nat_roundtrip, nat_roundtrip] at h1
      exact h1
  · intro hBec G Steady N hB hS c h0 j
    have hB' : ∀ j m, G (dnOfNat j) (dnOfNat m) → m ≤ natOfDn N :=
      fun j m h => by have h1 := natLe_of_dnatLe (hB _ _ h); rw [nat_roundtrip] at h1; exact h1
    have hS' : ∀ j m, G (dnOfNat j) (dnOfNat m) → Steady (dnOfNat j) ∨ G (dnOfNat (j + 1)) (dnOfNat (m + 1)) :=
      fun j m h => (dor_iff_or _ _).mp (hS _ _ h)
    have h0' : G (dnOfNat 0) (dnOfNat (natOfDn c)) := by rw [dnat_roundtrip]; exact h0
    apply (dor_iff_or _ _).mpr
    match hBec hB' hS' h0' (natOfDn j) with
    | Or.inl ⟨k, hle, hst⟩ =>
      refine Or.inl (DaoliKernelExport.Exists.mk (dnOfNat k) ((dand_iff_and _ _).mpr ⟨?_, hst⟩))
      have h1 := dnatLe_of_natLe hle
      rw [dnat_roundtrip] at h1
      apply (dle_iff_le_dn _ _).mpr
      rw [dadd_eq_add, nat_roundtrip]
      exact hle
    | Or.inr ⟨m, hle, hgm⟩ =>
      refine Or.inr (DaoliKernelExport.Exists.mk (dnOfNat m) ((dand_iff_and _ _).mpr ⟨?_, hgm⟩))
      apply (dle_iff_le_dn _ _).mpr
      rw [dadd_eq_add, nat_roundtrip]
      exact hle

-- (6) witnessed_rank_stabilizes

def witnessed_rank_stabilizes_wen_stmt : Prop :=
  ∀ (G : DNat → DNat → Prop) (Steady : DNat → Prop) (N : DNat),
    (∀ j m, G j m → Le m N) →
    (∀ j m, G j m → DOr (Steady j) (G (DNat.succ j) (DNat.succ m))) →
    ∀ c, G DNat.zero c →
      DaoliKernelExport.Exists.{1} DNat fun k => DAnd (Le (dadd k c) N) (Steady k)

def witnessed_rank_stabilizes_becoming_stmt : Prop :=
  ∀ {G : Nat → Nat → Prop} {Steady : Nat → Prop} {N : Nat},
    (∀ j m, G j m → m ≤ N) →
    (∀ j m, G j m → Steady j ∨ G (j + 1) (m + 1)) →
    ∀ {c : Nat}, G 0 c → ∃ k, k + c ≤ N ∧ Steady k

theorem witnessed_rank_stabilizes_wen_witness : witnessed_rank_stabilizes_wen_stmt :=
  DaoliKernelExport.witnessed_rank_stabilizes

theorem witnessed_rank_stabilizes_becoming_witness : witnessed_rank_stabilizes_becoming_stmt :=
  fun {_ _ _} hB hS {_} h0 => Becoming.Kernel.Enriched.witnessed_rank_stabilizes hB hS h0

theorem witnessed_rank_stabilizes_equiv :
    witnessed_rank_stabilizes_wen_stmt ↔ witnessed_rank_stabilizes_becoming_stmt := by
  constructor
  · intro hWen G Steady N hB hS c h0
    have hB' : ∀ j m, G (natOfDn j) (natOfDn m) → Le m (dnOfNat N) :=
      fun j m h => dnatLe_of_natLe (hB (natOfDn j) (natOfDn m) h)
    have hS' : ∀ j m, G (natOfDn j) (natOfDn m) →
        DOr (Steady (natOfDn j)) (G (natOfDn (DNat.succ j)) (natOfDn (DNat.succ m))) :=
      fun j m h => (dor_iff_or _ _).mpr (hS (natOfDn j) (natOfDn m) h)
    have h0' : G (natOfDn DNat.zero) (natOfDn (dnOfNat c)) := by rw [nat_roundtrip]; exact h0
    have ⟨k, hk⟩ := (dexists_iff_exists _).mp
      (hWen (fun j m => G (natOfDn j) (natOfDn m)) (fun k => Steady (natOfDn k)) (dnOfNat N) hB' hS' (dnOfNat c) h0')
    have ⟨hle, hst⟩ := (dand_iff_and _ _).mp hk
    have h1 := natLe_of_dnatLe hle
    rw [dadd_eq_add, nat_roundtrip, nat_roundtrip] at h1
    exact ⟨natOfDn k, h1, hst⟩
  · intro hBec G Steady N hB hS c h0
    have hB' : ∀ j m, G (dnOfNat j) (dnOfNat m) → m ≤ natOfDn N :=
      fun j m h => by have h1 := natLe_of_dnatLe (hB _ _ h); rw [nat_roundtrip] at h1; exact h1
    have hS' : ∀ j m, G (dnOfNat j) (dnOfNat m) → Steady (dnOfNat j) ∨ G (dnOfNat (j + 1)) (dnOfNat (m + 1)) :=
      fun j m h => (dor_iff_or _ _).mp (hS _ _ h)
    have h0' : G (dnOfNat 0) (dnOfNat (natOfDn c)) := by rw [dnat_roundtrip]; exact h0
    have ⟨k, hle, hst⟩ := hBec hB' hS' h0'
    refine DaoliKernelExport.Exists.mk (dnOfNat k) ((dand_iff_and _ _).mpr ⟨?_, hst⟩)
    apply (dle_iff_le_dn _ _).mpr
    rw [dadd_eq_add, nat_roundtrip]
    exact hle

-- (7) monotone_chain_stabilizes_within

def monotone_chain_stabilizes_within_wen_stmt : Prop :=
  ∀ (f : DNat → DNat) (N : DNat),
    (∀ k, Le (f k) (f (DNat.succ k))) →
    (∀ k, Le (f k) N) →
    ∀ s j, Le (p3_sub N (f j)) s →
      DaoliKernelExport.Exists.{1} DNat fun k => DAnd (Le k (dadd j s)) (DEq.{1} DNat (f k) (f (DNat.succ k)))

def monotone_chain_stabilizes_within_becoming_stmt : Prop :=
  ∀ (f : Nat → Nat) (N : Nat),
    (∀ k, f k ≤ f (k + 1)) →
    (∀ k, f k ≤ N) →
    ∀ (s j : Nat), N - f j ≤ s → ∃ k, k ≤ j + s ∧ f k = f (k + 1)

theorem monotone_chain_stabilizes_within_wen_witness : monotone_chain_stabilizes_within_wen_stmt :=
  DaoliKernelExport.monotone_chain_stabilizes_within

theorem monotone_chain_stabilizes_within_becoming_witness :
    monotone_chain_stabilizes_within_becoming_stmt :=
  Becoming.Kernel.Enriched.monotone_chain_stabilizes_within

theorem monotone_chain_stabilizes_within_equiv :
    monotone_chain_stabilizes_within_wen_stmt ↔ monotone_chain_stabilizes_within_becoming_stmt := by
  constructor
  · intro hWen f N hMono hB s j hs
    have hMono' : ∀ k, Le (dnOfNat (f (natOfDn k))) (dnOfNat (f (natOfDn (DNat.succ k)))) :=
      fun k => dnatLe_of_natLe (hMono (natOfDn k))
    have hB' : ∀ k, Le (dnOfNat (f (natOfDn k))) (dnOfNat N) :=
      fun k => dnatLe_of_natLe (hB (natOfDn k))
    have hs' : Le (p3_sub (dnOfNat N) (dnOfNat (f (natOfDn (dnOfNat j))))) (dnOfNat s) := by
      apply (dle_iff_le_dn _ _).mpr
      rw [sub_eq_sub, nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip]
      exact hs
    have ⟨k, hk⟩ := (dexists_iff_exists _).mp
      (hWen (fun k => dnOfNat (f (natOfDn k))) (dnOfNat N) hMono' hB' (dnOfNat s) (dnOfNat j) hs')
    have ⟨hle, heq⟩ := (dand_iff_and _ _).mp hk
    have hle' := natLe_of_dnatLe hle
    rw [dadd_eq_add, nat_roundtrip, nat_roundtrip] at hle'
    have heq' := congrArg natOfDn ((deq_iff_eq _ _).mp heq)
    rw [nat_roundtrip, nat_roundtrip] at heq'
    exact ⟨natOfDn k, hle', heq'⟩
  · intro hBec f N hMono hB s j hs
    have hMono' : ∀ k, natOfDn (f (dnOfNat k)) ≤ natOfDn (f (dnOfNat (k + 1))) :=
      fun k => natLe_of_dnatLe (hMono (dnOfNat k))
    have hB' : ∀ k, natOfDn (f (dnOfNat k)) ≤ natOfDn N :=
      fun k => natLe_of_dnatLe (hB (dnOfNat k))
    have hs' : natOfDn N - natOfDn (f (dnOfNat (natOfDn j))) ≤ natOfDn s := by
      rw [dnat_roundtrip, ← sub_eq_sub]
      exact natLe_of_dnatLe hs
    have ⟨k, hle, heq⟩ := hBec (fun k => natOfDn (f (dnOfNat k))) (natOfDn N) hMono' hB' (natOfDn s) (natOfDn j) hs'
    refine DaoliKernelExport.Exists.mk (dnOfNat k) ((dand_iff_and _ _).mpr ⟨?_, ?_⟩)
    · apply (dle_iff_le_dn _ _).mpr
      rw [dadd_eq_add, nat_roundtrip]
      exact hle
    · exact (deq_iff_eq _ _).mpr (natOfDn_inj heq)

-- (8) BoundedRankChain.stabilizes_within_slack

def BoundedRankChain_stabilizes_within_slack_wen_stmt : Prop :=
  ∀ (N : DNat) (C : BoundedRankChain N),
    DaoliKernelExport.Exists.{1} DNat fun k =>
      DAnd (Le k (p3_sub N (BRC_rank N C DNat.zero)))
           (DEq.{1} DNat (BRC_rank N C k) (BRC_rank N C (DNat.succ k)))

def BoundedRankChain_stabilizes_within_slack_becoming_stmt : Prop :=
  ∀ {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N),
    ∃ k, k ≤ N - C.rank 0 ∧ C.rank k = C.rank (k + 1)

theorem BoundedRankChain_stabilizes_within_slack_wen_witness :
    BoundedRankChain_stabilizes_within_slack_wen_stmt :=
  DaoliKernelExport.BoundedRankChain.stabilizes_within_slack

theorem BoundedRankChain_stabilizes_within_slack_becoming_witness :
    BoundedRankChain_stabilizes_within_slack_becoming_stmt :=
  fun {_} C => Becoming.Kernel.Enriched.BoundedRankChain.stabilizes_within_slack C

theorem BoundedRankChain_stabilizes_within_slack_equiv :
    BoundedRankChain_stabilizes_within_slack_wen_stmt ↔
      BoundedRankChain_stabilizes_within_slack_becoming_stmt := by
  constructor
  · intro hWen N C
    have ⟨k, hk⟩ := (dexists_iff_exists _).mp (hWen (dnOfNat N) (brcToWen C))
    have ⟨hle, heq⟩ := (dand_iff_and _ _).mp hk
    have hle' : natOfDn k ≤ N - C.rank 0 := by
      have h0 := natLe_of_dnatLe hle
      rw [sub_eq_sub, nat_roundtrip] at h0
      exact Eq.subst (motive := fun z => natOfDn k ≤ N - z) (nat_roundtrip (C.rank 0)) h0
    have heq' : C.rank (natOfDn k) = C.rank (natOfDn k + 1) := by
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp heq)
      change natOfDn (dnOfNat (C.rank (natOfDn k))) = natOfDn (dnOfNat (C.rank (natOfDn (DNat.succ k)))) at h1
      rw [nat_roundtrip, nat_roundtrip] at h1
      exact h1
    exact ⟨natOfDn k, hle', heq'⟩
  · intro hBec N C
    have ⟨k, hle, heq⟩ := hBec (brcToLean C)
    have hle' : Le (dnOfNat k) (p3_sub N (BRC_rank N C DNat.zero)) := by
      have h1 := dnatLe_of_natLe hle
      rw [dn_sub_eq, dnat_roundtrip] at h1
      change Le (dnOfNat k) (p3_sub N (dnOfNat (natOfDn (BRC_rank N C DNat.zero)))) at h1
      rw [dnat_roundtrip] at h1
      exact h1
    exact DaoliKernelExport.Exists.mk (dnOfNat k)
      ((dand_iff_and _ _).mpr ⟨hle', (deq_iff_eq _ _).mpr (natOfDn_inj heq)⟩)

-- (9) BoundedRankChain.stabilizes

def BoundedRankChain_stabilizes_wen_stmt : Prop :=
  ∀ (N : DNat) (C : BoundedRankChain N),
    DaoliKernelExport.Exists.{1} DNat fun k =>
      DAnd (Le k N) (DEq.{1} DNat (BRC_rank N C k) (BRC_rank N C (DNat.succ k)))

def BoundedRankChain_stabilizes_becoming_stmt : Prop :=
  ∀ {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N),
    ∃ k, k ≤ N ∧ C.rank k = C.rank (k + 1)

theorem BoundedRankChain_stabilizes_wen_witness : BoundedRankChain_stabilizes_wen_stmt :=
  DaoliKernelExport.BoundedRankChain.stabilizes

theorem BoundedRankChain_stabilizes_becoming_witness : BoundedRankChain_stabilizes_becoming_stmt :=
  fun {_} C => Becoming.Kernel.Enriched.BoundedRankChain.stabilizes C

theorem BoundedRankChain_stabilizes_equiv :
    BoundedRankChain_stabilizes_wen_stmt ↔ BoundedRankChain_stabilizes_becoming_stmt := by
  constructor
  · intro hWen N C
    have ⟨k, hk⟩ := (dexists_iff_exists _).mp (hWen (dnOfNat N) (brcToWen C))
    have ⟨hle, heq⟩ := (dand_iff_and _ _).mp hk
    have hle' := natLe_of_dnatLe hle
    rw [nat_roundtrip] at hle'
    have heq' := congrArg natOfDn ((deq_iff_eq _ _).mp heq)
    change natOfDn (dnOfNat (C.rank (natOfDn k))) = natOfDn (dnOfNat (C.rank (natOfDn (DNat.succ k)))) at heq'
    rw [nat_roundtrip, nat_roundtrip] at heq'
    exact ⟨natOfDn k, hle', heq'⟩
  · intro hBec N C
    have ⟨k, hle, heq⟩ := hBec (brcToLean C)
    have hle' : Le (dnOfNat k) N := by
      have h1 := dnatLe_of_natLe hle
      rw [dnat_roundtrip] at h1
      exact h1
    exact DaoliKernelExport.Exists.mk (dnOfNat k)
      ((dand_iff_and _ _).mpr ⟨hle', (deq_iff_eq _ _).mpr (natOfDn_inj heq)⟩)

-- (10) BoundedRankChain.stabilizes_pred

def BoundedRankChain_stabilizes_pred_wen_stmt : Prop :=
  ∀ (N : DNat) (C : BoundedRankChain N),
    Le (DNat.succ DNat.zero) (BRC_rank N C DNat.zero) →
    DaoliKernelExport.Exists.{1} DNat fun k =>
      DAnd (Le k (p3_sub N (DNat.succ DNat.zero)))
           (DEq.{1} DNat (BRC_rank N C k) (BRC_rank N C (DNat.succ k)))

def BoundedRankChain_stabilizes_pred_becoming_stmt : Prop :=
  ∀ {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N),
    1 ≤ C.rank 0 → ∃ k, k ≤ N - 1 ∧ C.rank k = C.rank (k + 1)

theorem BoundedRankChain_stabilizes_pred_wen_witness : BoundedRankChain_stabilizes_pred_wen_stmt :=
  DaoliKernelExport.BoundedRankChain.stabilizes_pred

theorem BoundedRankChain_stabilizes_pred_becoming_witness :
    BoundedRankChain_stabilizes_pred_becoming_stmt :=
  fun {_} C hPos => Becoming.Kernel.Enriched.BoundedRankChain.stabilizes_pred C hPos

theorem BoundedRankChain_stabilizes_pred_equiv :
    BoundedRankChain_stabilizes_pred_wen_stmt ↔ BoundedRankChain_stabilizes_pred_becoming_stmt := by
  constructor
  · intro hWen N C hPos
    have ⟨k, hk⟩ := (dexists_iff_exists _).mp
      (hWen (dnOfNat N) (brcToWen C) (dnatLe_of_natLe hPos))
    have ⟨hle, heq⟩ := (dand_iff_and _ _).mp hk
    have hle' := natLe_of_dnatLe hle
    rw [sub_eq_sub, nat_roundtrip] at hle'
    have heq' := congrArg natOfDn ((deq_iff_eq _ _).mp heq)
    change natOfDn (dnOfNat (C.rank (natOfDn k))) = natOfDn (dnOfNat (C.rank (natOfDn (DNat.succ k)))) at heq'
    rw [nat_roundtrip, nat_roundtrip] at heq'
    exact ⟨natOfDn k, hle', heq'⟩
  · intro hBec N C hPos
    have ⟨k, hle, heq⟩ := hBec (brcToLean C) (natLe_of_dnatLe hPos)
    have hle' : Le (dnOfNat k) (p3_sub N (DNat.succ DNat.zero)) := by
      have h1 := dnatLe_of_natLe hle
      rw [dn_sub_eq, dnat_roundtrip] at h1
      exact h1
    exact DaoliKernelExport.Exists.mk (dnOfNat k)
      ((dand_iff_and _ _).mpr ⟨hle', (deq_iff_eq _ _).mpr (natOfDn_inj heq)⟩)

-- (11) BoundedRankChain.strict_ascent_lower_bound

def BoundedRankChain_strict_ascent_lower_bound_wen_stmt : Prop :=
  ∀ (N : DNat) (C : BoundedRankChain N) (L : DNat),
    (∀ k, p3_Lt k L → p3_Lt (BRC_rank N C k) (BRC_rank N C (DNat.succ k))) →
    Le (dadd (BRC_rank N C DNat.zero) L) (BRC_rank N C L)

def BoundedRankChain_strict_ascent_lower_bound_becoming_stmt : Prop :=
  ∀ {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N) (L : Nat),
    (∀ k, k < L → C.rank k < C.rank (k + 1)) → C.rank 0 + L ≤ C.rank L

theorem BoundedRankChain_strict_ascent_lower_bound_wen_witness :
    BoundedRankChain_strict_ascent_lower_bound_wen_stmt :=
  DaoliKernelExport.BoundedRankChain.strict_ascent_lower_bound

theorem BoundedRankChain_strict_ascent_lower_bound_becoming_witness :
    BoundedRankChain_strict_ascent_lower_bound_becoming_stmt :=
  fun {_} C L hStrict => Becoming.Kernel.Enriched.BoundedRankChain.strict_ascent_lower_bound C L hStrict

theorem BoundedRankChain_strict_ascent_lower_bound_equiv :
    BoundedRankChain_strict_ascent_lower_bound_wen_stmt ↔
      BoundedRankChain_strict_ascent_lower_bound_becoming_stmt := by
  constructor
  · intro hWen N C L hStrict
    have hSt' : ∀ k, p3_Lt k (dnOfNat L) →
        p3_Lt (dnOfNat (C.rank (natOfDn k))) (dnOfNat (C.rank (natOfDn (DNat.succ k)))) :=
      fun k hLt => (dlt_iff_lt _ _).mpr (hStrict (natOfDn k) (by
        have h0 := (dlt_iff_lt_dn _ _).mp hLt
        rw [nat_roundtrip] at h0
        exact h0))
    have h0 := natLe_of_dnatLe (hWen (dnOfNat N) (brcToWen C) (dnOfNat L) hSt')
    change natOfDn (dadd (dnOfNat (C.rank 0)) (dnOfNat L)) ≤ natOfDn (dnOfNat (C.rank (natOfDn (dnOfNat L)))) at h0
    rw [dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip] at h0
    exact h0
  · intro hBec N C L hStrict
    have hSt' : ∀ k, k < natOfDn L → natOfDn (BRC_rank N C (dnOfNat k)) < natOfDn (BRC_rank N C (dnOfNat (k + 1))) :=
      fun k hLt => (dlt_iff_lt_dn _ _).mp (hStrict (dnOfNat k) (by
        apply (dlt_iff_lt_dn _ _).mpr
        rw [nat_roundtrip]
        exact hLt))
    have h0 := hBec (brcToLean C) (natOfDn L) hSt'
    apply (dle_iff_le_dn _ _).mpr
    rw [dadd_eq_add]
    change natOfDn (BRC_rank N C (dnOfNat 0)) + natOfDn L ≤ natOfDn (BRC_rank N C (dnOfNat (natOfDn L))) at h0
    rw [dnat_roundtrip] at h0
    exact h0

-- (12) BoundedRankChain.strict_ascent_length_le

def BoundedRankChain_strict_ascent_length_le_wen_stmt : Prop :=
  ∀ (N : DNat) (C : BoundedRankChain N) (L : DNat),
    (∀ k, p3_Lt k L → p3_Lt (BRC_rank N C k) (BRC_rank N C (DNat.succ k))) → Le L N

def BoundedRankChain_strict_ascent_length_le_becoming_stmt : Prop :=
  ∀ {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N) {L : Nat},
    (∀ k, k < L → C.rank k < C.rank (k + 1)) → L ≤ N

theorem BoundedRankChain_strict_ascent_length_le_wen_witness :
    BoundedRankChain_strict_ascent_length_le_wen_stmt :=
  DaoliKernelExport.BoundedRankChain.strict_ascent_length_le

theorem BoundedRankChain_strict_ascent_length_le_becoming_witness :
    BoundedRankChain_strict_ascent_length_le_becoming_stmt :=
  fun {_} C {_} hStrict => Becoming.Kernel.Enriched.BoundedRankChain.strict_ascent_length_le C hStrict

theorem BoundedRankChain_strict_ascent_length_le_equiv :
    BoundedRankChain_strict_ascent_length_le_wen_stmt ↔
      BoundedRankChain_strict_ascent_length_le_becoming_stmt := by
  constructor
  · intro hWen N C L hStrict
    have hSt' : ∀ k, p3_Lt k (dnOfNat L) →
        p3_Lt (dnOfNat (C.rank (natOfDn k))) (dnOfNat (C.rank (natOfDn (DNat.succ k)))) :=
      fun k hLt => (dlt_iff_lt _ _).mpr (hStrict (natOfDn k) (by
        have h0 := (dlt_iff_lt_dn _ _).mp hLt
        rw [nat_roundtrip] at h0
        exact h0))
    exact (dle_iff_le L N).mp (hWen (dnOfNat N) (brcToWen C) (dnOfNat L) hSt')
  · intro hBec N C L hStrict
    have hSt' : ∀ k, k < natOfDn L → natOfDn (BRC_rank N C (dnOfNat k)) < natOfDn (BRC_rank N C (dnOfNat (k + 1))) :=
      fun k hLt => (dlt_iff_lt_dn _ _).mp (hStrict (dnOfNat k) (by
        apply (dlt_iff_lt_dn _ _).mpr
        rw [nat_roundtrip]
        exact hLt))
    exact (dle_iff_le_dn L N).mpr (hBec (brcToLean C) hSt')

-- (13) antitone_le_zero

def antitone_le_zero_wen_stmt : Prop :=
  ∀ (f : DNat → DNat), (∀ k, Le (f (DNat.succ k)) (f k)) → ∀ k, Le (f k) (f DNat.zero)

def antitone_le_zero_becoming_stmt : Prop :=
  ∀ (f : Nat → Nat), (∀ k, f (k + 1) ≤ f k) → ∀ k : Nat, f k ≤ f 0

theorem antitone_le_zero_wen_witness : antitone_le_zero_wen_stmt :=
  DaoliKernelExport.antitone_le_zero

theorem antitone_le_zero_becoming_witness : antitone_le_zero_becoming_stmt :=
  Becoming.Kernel.Enriched.antitone_le_zero

theorem antitone_le_zero_equiv : antitone_le_zero_wen_stmt ↔ antitone_le_zero_becoming_stmt :=
  ⟨fun hWen f hAnti k =>
    (dle_iff_le (f k) (f 0)).mp
      (hWen (fun j => dnOfNat (f (natOfDn j))) (fun j => dnatLe_of_natLe (hAnti (natOfDn j))) (dnOfNat k)),
   fun hBec f hAnti k => by
    have h0 := hBec (fun j => natOfDn (f (dnOfNat j))) (fun j => natLe_of_dnatLe (hAnti (dnOfNat j))) (natOfDn k)
    apply (dle_iff_le_dn _ _).mpr
    rw [dnat_roundtrip] at h0
    exact h0⟩

-- (14) antitone_chain_stabilizes

def antitone_chain_stabilizes_wen_stmt : Prop :=
  ∀ (f : DNat → DNat), (∀ k, Le (f (DNat.succ k)) (f k)) →
    DaoliKernelExport.Exists.{1} DNat fun k =>
      DAnd (Le k (f DNat.zero)) (DEq.{1} DNat (f (DNat.succ k)) (f k))

def antitone_chain_stabilizes_becoming_stmt : Prop :=
  ∀ (f : Nat → Nat), (∀ k, f (k + 1) ≤ f k) → ∃ k, k ≤ f 0 ∧ f (k + 1) = f k

theorem antitone_chain_stabilizes_wen_witness : antitone_chain_stabilizes_wen_stmt :=
  DaoliKernelExport.antitone_chain_stabilizes

theorem antitone_chain_stabilizes_becoming_witness : antitone_chain_stabilizes_becoming_stmt :=
  Becoming.Kernel.Enriched.antitone_chain_stabilizes

theorem antitone_chain_stabilizes_equiv :
    antitone_chain_stabilizes_wen_stmt ↔ antitone_chain_stabilizes_becoming_stmt := by
  constructor
  · intro hWen f hAnti
    have ⟨k, hk⟩ := (dexists_iff_exists _).mp
      (hWen (fun j => dnOfNat (f (natOfDn j))) (fun j => dnatLe_of_natLe (hAnti (natOfDn j))))
    have ⟨hle, heq⟩ := (dand_iff_and _ _).mp hk
    have hle' := natLe_of_dnatLe hle
    rw [nat_roundtrip] at hle'
    have heq' := congrArg natOfDn ((deq_iff_eq _ _).mp heq)
    rw [nat_roundtrip, nat_roundtrip] at heq'
    exact ⟨natOfDn k, hle', heq'⟩
  · intro hBec f hAnti
    have ⟨k, hle, heq⟩ := hBec (fun j => natOfDn (f (dnOfNat j))) (fun j => natLe_of_dnatLe (hAnti (dnOfNat j)))
    refine DaoliKernelExport.Exists.mk (dnOfNat k) ((dand_iff_and _ _).mpr ⟨?_, ?_⟩)
    · exact (dle_iff_le_dn (dnOfNat k) (f DNat.zero)).mpr (by rw [nat_roundtrip]; exact hle)
    · exact (deq_iff_eq _ _).mpr (natOfDn_inj heq)

#print axioms total_refutes_crossed_relations_wen_witness
#print axioms total_refutes_crossed_relations_becoming_witness
#print axioms total_refutes_crossed_relations_equiv
#print axioms total_safe_iff_nested_wen_witness
#print axioms total_safe_iff_nested_becoming_witness
#print axioms total_safe_iff_nested_equiv
#print axioms monotone_scalar_collapse_wen_witness
#print axioms monotone_scalar_collapse_becoming_witness
#print axioms monotone_scalar_collapse_equiv
#print axioms monotone_aggregator_clone_dominates_wen_witness
#print axioms monotone_aggregator_clone_dominates_becoming_witness
#print axioms monotone_aggregator_clone_dominates_equiv
#print axioms witnessed_rank_steady_or_grown_wen_witness
#print axioms witnessed_rank_steady_or_grown_becoming_witness
#print axioms witnessed_rank_steady_or_grown_equiv
#print axioms witnessed_rank_stabilizes_wen_witness
#print axioms witnessed_rank_stabilizes_becoming_witness
#print axioms witnessed_rank_stabilizes_equiv
#print axioms monotone_chain_stabilizes_within_wen_witness
#print axioms monotone_chain_stabilizes_within_becoming_witness
#print axioms monotone_chain_stabilizes_within_equiv
#print axioms BoundedRankChain_stabilizes_within_slack_wen_witness
#print axioms BoundedRankChain_stabilizes_within_slack_becoming_witness
#print axioms BoundedRankChain_stabilizes_within_slack_equiv
#print axioms BoundedRankChain_stabilizes_wen_witness
#print axioms BoundedRankChain_stabilizes_becoming_witness
#print axioms BoundedRankChain_stabilizes_equiv
#print axioms BoundedRankChain_stabilizes_pred_wen_witness
#print axioms BoundedRankChain_stabilizes_pred_becoming_witness
#print axioms BoundedRankChain_stabilizes_pred_equiv
#print axioms BoundedRankChain_strict_ascent_lower_bound_wen_witness
#print axioms BoundedRankChain_strict_ascent_lower_bound_becoming_witness
#print axioms BoundedRankChain_strict_ascent_lower_bound_equiv
#print axioms BoundedRankChain_strict_ascent_length_le_wen_witness
#print axioms BoundedRankChain_strict_ascent_length_le_becoming_witness
#print axioms BoundedRankChain_strict_ascent_length_le_equiv
#print axioms antitone_le_zero_wen_witness
#print axioms antitone_le_zero_becoming_witness
#print axioms antitone_le_zero_equiv
#print axioms antitone_chain_stabilizes_wen_witness
#print axioms antitone_chain_stabilizes_becoming_witness
#print axioms antitone_chain_stabilizes_equiv

end WenCoreEquiv.DeriveEnriched
