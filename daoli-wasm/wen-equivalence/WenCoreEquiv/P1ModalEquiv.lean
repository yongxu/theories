import Becoming.Kernel.Modal
import WenCoreExport.P1ModalExport

set_option autoImplicit false

namespace WenCoreEquiv.P1Modal

open DaoliKernelExport

universe u v w

/-!
Pure `Init`-only (axiom-free, hole-free, zero `propext`/`funext`/`simp`) equivalence bridge
between `Becoming.Kernel.Modal` and `WenCoreExport/P1ModalExport.lean` (`一观盲.wen`, 16/16
irreducible Pillar 1 mother theorems).
-/

-- ============================================================================
-- 1. Core Logic & Data Bridges
-- ============================================================================

theorem deq_iff_eq {A : Type u} (a b : A) : DEq.{u + 1} A a b ↔ a = b :=
  ⟨fun h => @DEq.rec.{0, u + 1} A a (fun c _ => a = c) rfl b h,
   fun h => by subst h; exact DEq.refl⟩

theorem dand_iff_and (A B : Prop) : DAnd A B ↔ A ∧ B :=
  ⟨fun h => @DAnd.rec.{0} A B (fun _ => A ∧ B) (fun ha hb => ⟨ha, hb⟩) h,
   fun ⟨ha, hb⟩ => DAnd.conj ha hb⟩

theorem dand_to_iff {A B : Prop} (h : DAnd (A → B) (B → A)) : A ↔ B :=
  ⟨@DAnd.rec.{0} (A → B) (B → A) (fun _ => A → B) (fun f _ => f) h,
   @DAnd.rec.{0} (A → B) (B → A) (fun _ => B → A) (fun _ g => g) h⟩

theorem iff_to_dand {A B : Prop} (h : A ↔ B) : DAnd (A → B) (B → A) :=
  DAnd.conj h.mp h.mpr

theorem dnot_iff_not (A : Prop) : (A → DFalse) ↔ ¬ A :=
  ⟨fun h a => DFalse.rec (fun _ => False) (h a), fun h a => False.elim (h a)⟩

theorem dexists_iff_exists {α : Type u} (P : α → Prop) :
    DaoliKernelExport.Exists.{u + 1} α P ↔ _root_.Exists P :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{u + 1} α P (fun _ => _root_.Exists P) (fun w hw => ⟨w, hw⟩) h,
   fun ⟨w, hw⟩ => DaoliKernelExport.Exists.mk w hw⟩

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

theorem listToLean_leanToList {A : Type u} :
    ∀ xs : _root_.List A, listToLean (leanToList xs) = xs
  | [] => rfl
  | _ :: tl => congrArg _ (listToLean_leanToList tl)

theorem mem_of_dmem {A : Type u} {x : A} {xs : DaoliKernelExport.List.{u} A}
    (h : DaoliKernelExport.Mem.{u} A x xs) : x ∈ listToLean xs :=
  @DaoliKernelExport.Mem.rec.{u} A x (fun ys _ => x ∈ listToLean ys)
    (fun _ => .head _) (fun _ _ _ ih => .tail _ ih) xs h

theorem dmem_of_mem {A : Type u} {x : A} :
    ∀ {xs : _root_.List A}, x ∈ xs → DaoliKernelExport.Mem.{u} A x (leanToList xs)
  | _ :: tl, .head _ => DaoliKernelExport.Mem.head (leanToList tl)
  | hd :: tl, .tail _ h => DaoliKernelExport.Mem.tail hd (leanToList tl) (dmem_of_mem h)

noncomputable def decToDecidable {P : Prop} : Dec P → Decidable P
  | Dec.isTrue h => isTrue h
  | Dec.isFalse h => isFalse (fun hp => DFalse.rec (fun _ => False) (h hp))

noncomputable def decidableToDec {P : Prop} : Decidable P → Dec P
  | isTrue h => Dec.isTrue h
  | isFalse h => Dec.isFalse (fun hp => False.elim (h hp))

noncomputable def procToLean {S : Type u} {A : Type v}
    (P : DaoliKernelExport.Process.{u, v} S A) : Generative.Process S A :=
  ⟨fun s a t => DaoliKernelExport.Process.step.{u, v} S A P s a t⟩

noncomputable def leanToProc {S : Type u} {A : Type v}
    (P : Generative.Process S A) : DaoliKernelExport.Process.{u, v} S A :=
  DaoliKernelExport.Process.mk P.step

theorem stepRel_iff {S : Type u} {A : Type v} (P : Generative.Process S A) (s t : S) :
    DaoliKernelExport.StepRel.{u, v} S A (leanToProc P) s t ↔
      Becoming.Kernel.Modal.procStepRel P s t :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{v + 1} A (fun a => P.step s a t)
      (fun _ => Becoming.Kernel.Modal.procStepRel P s t) (fun a ha => ⟨a, ha⟩) h,
   fun ⟨a, ha⟩ => DaoliKernelExport.Exists.mk a ha⟩

theorem fiberDecode_iff {S : Type u} {Q : Type v} (q : S → Q) (P : S → Prop) (z : Q) :
    DaoliKernelExport.FiberDecode.{u, v} S Q q P z ↔
      Becoming.Kernel.Modal.fiberDecode q P z :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{u + 1} S
      (fun s => DAnd (DEq.{(v + 1)} Q (q s) z) (P s))
      (fun _ => Becoming.Kernel.Modal.fiberDecode q P z)
      (fun s hs =>
        let ⟨heq, hp⟩ := (dand_iff_and _ _).mp hs
        ⟨s, (deq_iff_eq _ _).mp heq, hp⟩) h,
   fun ⟨s, heq, hp⟩ =>
     DaoliKernelExport.Exists.mk s ((dand_iff_and _ _).mpr ⟨(deq_iff_eq _ _).mpr heq, hp⟩)⟩

theorem fiberSplit_iff {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (P : S₁ → Prop) :
    DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P ↔
      Becoming.Kernel.Modal.FiberSplit proj P := by
  constructor
  · intro h
    refine @DaoliKernelExport.Exists.rec.{u + 1} S₁ _ (fun _ => Becoming.Kernel.Modal.FiberSplit proj P) ?_ h
    intro x hx
    refine @DaoliKernelExport.Exists.rec.{u + 1} S₁ _ (fun _ => Becoming.Kernel.Modal.FiberSplit proj P) ?_ hx
    intro y hy
    have ⟨heq, rest⟩ := (dand_iff_and _ _).mp hy
    have ⟨hxP, hyNP⟩ := (dand_iff_and _ _).mp rest
    exact ⟨x, y, (deq_iff_eq _ _).mp heq, hxP, (dnot_iff_not _).mp hyNP⟩
  · intro ⟨x, y, heq, hxP, hyNP⟩
    exact DaoliKernelExport.Exists.mk x (DaoliKernelExport.Exists.mk y
      ((dand_iff_and _ _).mpr ⟨(deq_iff_eq _ _).mpr heq,
        (dand_iff_and _ _).mpr ⟨hxP, (dnot_iff_not _).mpr hyNP⟩⟩))

theorem bestSound_def_iff {U : Type u} (Agree : U → U → Prop) (T : U → Prop) (z : U) :
    DaoliKernelExport.BestSound.{u} U Agree T z ↔
      Becoming.Kernel.Modal.BestSound Agree T z := by
  constructor
  · intro h
    refine @DaoliKernelExport.Exists.rec.{u + 1} (U → Prop) _
      (fun _ => Becoming.Kernel.Modal.BestSound Agree T z) ?_ h
    intro S hS
    have ⟨hCl, rest⟩ := (dand_iff_and _ _).mp hS
    have ⟨hSub, hSz⟩ := (dand_iff_and _ _).mp rest
    exact ⟨S, fun x hx => ⟨hSub x hx, hCl x hx⟩, hSz⟩
  · intro ⟨S, hPost, hSz⟩
    exact DaoliKernelExport.Exists.mk S
      ((dand_iff_and _ _).mpr
        ⟨fun x hx y hxy => (hPost x hx).2 y hxy,
         (dand_iff_and _ _).mpr ⟨fun x hx => (hPost x hx).1, hSz⟩⟩)

-- ============================================================================
-- 2. All 16 Irreducible Mother Theorems (16/16 = 100%)
-- ============================================================================

-- 1. box_mono
def box_mono_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P Q : S → Prop),
    (∀ x, P x → Q x) → ∀ (z : S),
      DaoliKernelExport.Box.{u} S R P z → DaoliKernelExport.Box.{u} S R Q z

def box_mono_becoming_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P Q : S → Prop),
    (∀ x, P x → Q x) → ∀ (z : S),
      Becoming.Kernel.Modal.Box R P z → Becoming.Kernel.Modal.Box R Q z

theorem box_mono_wen_witness : box_mono_wen_stmt.{u} := @DaoliKernelExport.box_mono.{u}
theorem box_mono_becoming_witness : box_mono_becoming_stmt.{u} :=
  fun S R P Q hSub z hBox => @Becoming.Kernel.Modal.box_mono.{u} S R P Q hSub z hBox
theorem box_mono_equiv : box_mono_wen_stmt.{u} ↔ box_mono_becoming_stmt.{u} := Iff.rfl

-- 2. closed_antitone_rel
def closed_antitone_rel_wen_stmt : Prop :=
  ∀ (S : Type u) (R R' : S → S → Prop),
    (∀ a b, R' a b → R a b) → ∀ (P : S → Prop),
      DaoliKernelExport.Closed.{u} S R P → DaoliKernelExport.Closed.{u} S R' P

def closed_antitone_rel_becoming_stmt : Prop :=
  ∀ (S : Type u) (R R' : S → S → Prop),
    (∀ a b, R' a b → R a b) → ∀ (P : S → Prop),
      Becoming.Kernel.Modal.Closed R P → Becoming.Kernel.Modal.Closed R' P

theorem closed_antitone_rel_wen_witness : closed_antitone_rel_wen_stmt.{u} :=
  @DaoliKernelExport.closed_antitone_rel.{u}
theorem closed_antitone_rel_becoming_witness : closed_antitone_rel_becoming_stmt.{u} :=
  fun S R R' hRef P hC => @Becoming.Kernel.Modal.closed_antitone_rel.{u} S R R' hRef P hC
theorem closed_antitone_rel_equiv :
    closed_antitone_rel_wen_stmt.{u} ↔ closed_antitone_rel_becoming_stmt.{u} := Iff.rfl

-- 3. closed_iff_respects
def closed_iff_respects_wen_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P : S → Prop),
    DAnd (DaoliKernelExport.Closed.{u} S R P → DaoliKernelExport.Respecting.{u} S R P)
         (DaoliKernelExport.Respecting.{u} S R P → DaoliKernelExport.Closed.{u} S R P)

def closed_iff_respects_becoming_stmt : Prop :=
  ∀ (S : Type u) (R : S → S → Prop) (P : S → Prop),
    Becoming.Kernel.Modal.Closed R P ↔ ∀ a b, R a b → P a → P b

theorem closed_iff_respects_wen_witness : closed_iff_respects_wen_stmt.{u} :=
  @DaoliKernelExport.closed_iff_respects.{u}
theorem closed_iff_respects_becoming_witness : closed_iff_respects_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.closed_iff_respects.{u}
theorem closed_iff_respects_equiv :
    closed_iff_respects_wen_stmt.{u} ↔ closed_iff_respects_becoming_stmt.{u} :=
  ⟨fun h S R P => dand_to_iff (h S R P),
   fun h S R P => iff_to_dand (h S R P)⟩

-- 4. closed_iff_process_invariant
def closed_iff_process_invariant_wen_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : DaoliKernelExport.Process.{u, v} S A) (I : S → Prop),
    DAnd (DaoliKernelExport.Closed.{u} S (DaoliKernelExport.StepRel.{u, v} S A P) I →
            ∀ s a t, DaoliKernelExport.Process.step.{u, v} S A P s a t → I s → I t)
         ((∀ s a t, DaoliKernelExport.Process.step.{u, v} S A P s a t → I s → I t) →
            DaoliKernelExport.Closed.{u} S (DaoliKernelExport.StepRel.{u, v} S A P) I)

def closed_iff_process_invariant_becoming_stmt : Prop :=
  ∀ (S : Type u) (A : Type v) (P : Generative.Process S A) (I : S → Prop),
    Becoming.Kernel.Modal.Closed (Becoming.Kernel.Modal.procStepRel P) I ↔
    ∀ s a t, P.step s a t → I s → I t

theorem closed_iff_process_invariant_wen_witness :
    closed_iff_process_invariant_wen_stmt.{u, v} :=
  @DaoliKernelExport.closed_iff_process_invariant.{u, v}
theorem closed_iff_process_invariant_becoming_witness :
    closed_iff_process_invariant_becoming_stmt.{u, v} :=
  fun S A P I => @Becoming.Kernel.Modal.closed_iff_process_invariant.{u, v} S A P I
theorem closed_iff_process_invariant_equiv :
    closed_iff_process_invariant_wen_stmt.{u, v} ↔
    closed_iff_process_invariant_becoming_stmt.{u, v} := by
  constructor
  · intro h S A P I
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S A (leanToProc P) I)
    exact ⟨fun hc => h1 (fun s hs t ht => hc s hs t ((stepRel_iff P s t).mp ht)),
           fun hi s hs t ht => h2 hi s hs t ((stepRel_iff P s t).mpr ht)⟩
  · intro h S A P
    cases P with
    | mk stepFn =>
      intro I
      have ⟨h1, h2⟩ := h S A ⟨stepFn⟩ I
      exact (dand_iff_and _ _).mpr
        ⟨fun hc => h1 (fun s hs t ht => hc s hs t ((dexists_iff_exists _).mpr ht)),
         fun hi s hs t ht => h2 hi s hs t ((dexists_iff_exists _).mp ht)⟩

-- 5. respecting_reads_alike
def respecting_reads_alike_wen_stmt : Prop :=
  ∀ (U : Type u) (W : Type v) (V : Type w) (R : U → U → Prop)
    (reads : W → V → Prop) (same : V → V → Prop),
    (∀ y a b, reads y a → reads y b → same a b) →
    ∀ (j : U → W) (u1 u2 : U), R u1 u2 → ∀ a b,
      (R u1 u2 → reads (j u1) a → reads (j u2) a) →
      reads (j u1) a → reads (j u2) b → same a b

def respecting_reads_alike_becoming_stmt : Prop := respecting_reads_alike_wen_stmt.{u, v, w}

theorem respecting_reads_alike_wen_witness : respecting_reads_alike_wen_stmt.{u, v, w} :=
  @DaoliKernelExport.respecting_reads_alike.{u, v, w}
theorem respecting_reads_alike_becoming_witness : respecting_reads_alike_becoming_stmt.{u, v, w} :=
  fun U W V R reads same hOne j u1 u2 hR a b hPass ha hb =>
    @Becoming.Kernel.Modal.respecting_reads_alike.{u, v, w}
      U W V R reads same hOne j u1 u2 hR a b hPass ha hb
theorem respecting_reads_alike_equiv :
    respecting_reads_alike_wen_stmt.{u, v, w} ↔ respecting_reads_alike_becoming_stmt.{u, v, w} :=
  Iff.rfl

-- 6. Closed.not_entails
def Closed_not_entails_wen_stmt : Prop :=
  ∀ (U : Type u) (R : U → U → Prop) (P Target : U → Prop),
    DaoliKernelExport.Closed.{u} U R P → (∀ z, P z → Target z) →
    ∀ z z0, R z z0 → (Target z0 → DFalse) → P z → DFalse

def Closed_not_entails_becoming_stmt : Prop :=
  ∀ (U : Type u) (R : U → U → Prop) (P Target : U → Prop),
    Becoming.Kernel.Modal.Closed R P → (∀ z, P z → Target z) →
    ∀ z z0, R z z0 → ¬ Target z0 → ¬ P z

theorem Closed_not_entails_wen_witness : Closed_not_entails_wen_stmt.{u} :=
  @DaoliKernelExport.Closed.not_entails.{u}
theorem Closed_not_entails_becoming_witness : Closed_not_entails_becoming_stmt.{u} :=
  fun U R P Target hC hE z z0 hR hF =>
    @Becoming.Kernel.Modal.Closed.not_entails.{u} U R P Target hC hE z z0 hR hF
theorem Closed_not_entails_equiv :
    Closed_not_entails_wen_stmt.{u} ↔ Closed_not_entails_becoming_stmt.{u} :=
  ⟨fun h U R P Target hC hE z z0 hR hF hz =>
     (dnot_iff_not _).mp (h U R P Target hC hE z z0 hR ((dnot_iff_not _).mpr hF)) hz,
   fun h U R P Target hC hE z z0 hR hF hz =>
     (dnot_iff_not _).mpr (h U R P Target hC hE z z0 hR ((dnot_iff_not _).mp hF)) hz⟩

-- 7. Closed.cannot_entail
def Closed_cannot_entail_wen_stmt : Prop :=
  ∀ (U : Type u) (R : U → U → Prop) (P Target : U → Prop),
    DaoliKernelExport.Closed.{u} U R P → ∀ z z0, P z → R z z0 →
    (Target z0 → DFalse) → (∀ y, P y → Target y) → DFalse

def Closed_cannot_entail_becoming_stmt : Prop :=
  ∀ (U : Type u) (R : U → U → Prop) (P Target : U → Prop),
    Becoming.Kernel.Modal.Closed R P → ∀ z z0, P z → R z z0 →
    ¬ Target z0 → ¬ (∀ y, P y → Target y)

theorem Closed_cannot_entail_wen_witness : Closed_cannot_entail_wen_stmt.{u} :=
  @DaoliKernelExport.Closed.cannot_entail.{u}
theorem Closed_cannot_entail_becoming_witness : Closed_cannot_entail_becoming_stmt.{u} :=
  fun U R P Target hC z z0 hH hR hF =>
    @Becoming.Kernel.Modal.Closed.cannot_entail.{u} U R P Target hC z z0 hH hR hF
theorem Closed_cannot_entail_equiv :
    Closed_cannot_entail_wen_stmt.{u} ↔ Closed_cannot_entail_becoming_stmt.{u} :=
  ⟨fun h U R P Target hC z z0 hH hR hF =>
     (dnot_iff_not _).mp (h U R P Target hC z z0 hH hR ((dnot_iff_not _).mpr hF)),
   fun h U R P Target hC z z0 hH hR hF =>
     (dnot_iff_not _).mpr (h U R P Target hC z z0 hH hR ((dnot_iff_not _).mp hF))⟩

-- 8. factorizing_cert_iff_closed
def factorizing_cert_iff_closed_wen_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop),
    DAnd (DaoliKernelExport.Exists.{u + 1} (U → Prop)
            (fun cert => DAnd (DaoliKernelExport.Closed.{u} U Agree cert)
                              (∀ z, DAnd (cert z → PropU z) (PropU z → cert z))) →
            DaoliKernelExport.Closed.{u} U Agree PropU)
         (DaoliKernelExport.Closed.{u} U Agree PropU →
          DaoliKernelExport.Exists.{u + 1} (U → Prop)
            (fun cert => DAnd (DaoliKernelExport.Closed.{u} U Agree cert)
                              (∀ z, DAnd (cert z → PropU z) (PropU z → cert z))))

def factorizing_cert_iff_closed_becoming_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop),
    (∃ cert : U → Prop, Becoming.Kernel.Modal.Closed Agree cert ∧ ∀ z, cert z ↔ PropU z) ↔
    Becoming.Kernel.Modal.Closed Agree PropU

theorem factorizing_cert_iff_closed_wen_witness : factorizing_cert_iff_closed_wen_stmt.{u} :=
  @DaoliKernelExport.factorizing_cert_iff_closed.{u}
theorem factorizing_cert_iff_closed_becoming_witness :
    factorizing_cert_iff_closed_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.factorizing_cert_iff_closed.{u}
theorem factorizing_cert_iff_closed_equiv :
    factorizing_cert_iff_closed_wen_stmt.{u} ↔ factorizing_cert_iff_closed_becoming_stmt.{u} := by
  have helper : ∀ (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop),
      DaoliKernelExport.Exists.{u + 1} (U → Prop)
        (fun cert => DAnd (DaoliKernelExport.Closed.{u} U Agree cert)
                          (∀ z, DAnd (cert z → PropU z) (PropU z → cert z))) ↔
      ∃ cert : U → Prop, Becoming.Kernel.Modal.Closed Agree cert ∧ ∀ z, cert z ↔ PropU z := by
    intro U Agree PropU
    constructor
    · intro h
      rcases (dexists_iff_exists _).mp h with ⟨cert, hc⟩
      have ⟨hCl, hIff⟩ := (dand_iff_and _ _).mp hc
      exact ⟨cert, hCl, fun z => dand_to_iff (hIff z)⟩
    · intro ⟨cert, hCl, hIff⟩
      exact DaoliKernelExport.Exists.mk cert
        ((dand_iff_and _ _).mpr ⟨hCl, fun z => iff_to_dand (hIff z)⟩)
  constructor
  · intro h U Agree PropU
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h U Agree PropU)
    exact ⟨fun hex => h1 ((helper U Agree PropU).mpr hex),
           fun hcl => (helper U Agree PropU).mp (h2 hcl)⟩
  · intro h U Agree PropU
    have ⟨h1, h2⟩ := h U Agree PropU
    exact (dand_iff_and _ _).mpr
      ⟨fun hex => h1 ((helper U Agree PropU).mp hex),
       fun hcl => (helper U Agree PropU).mpr (h2 hcl)⟩

-- 9. agree_refutes_closed_cert
def agree_refutes_closed_cert_wen_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U),
    Agree u1 u2 → PropU u1 → (PropU u2 → DFalse) → ∀ (cert : U → Prop),
      DaoliKernelExport.Closed.{u} U Agree cert →
      DAnd ((∀ z, cert z → PropU z) → cert u1 → DFalse)
        (DAnd ((∀ z, PropU z → cert z) → cert u2)
              (DAnd (∀ z, PropU z → cert z) (∀ z, cert z → PropU z) → DFalse))

def agree_refutes_closed_cert_becoming_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U),
    Agree u1 u2 → PropU u1 → ¬ PropU u2 → ∀ (cert : U → Prop),
      Becoming.Kernel.Modal.Closed Agree cert →
      ((∀ z, cert z → PropU z) → ¬ cert u1) ∧
      ((∀ z, PropU z → cert z) → cert u2) ∧
      ¬ ((∀ z, PropU z → cert z) ∧ (∀ z, cert z → PropU z))

theorem agree_refutes_closed_cert_wen_witness : agree_refutes_closed_cert_wen_stmt.{u} :=
  @DaoliKernelExport.agree_refutes_closed_cert.{u}
theorem agree_refutes_closed_cert_becoming_witness :
    agree_refutes_closed_cert_becoming_stmt.{u} :=
  fun U Agree PropU u1 u2 hA hY hN cert hC =>
    @Becoming.Kernel.Modal.agree_refutes_closed_cert.{u} U Agree PropU u1 u2 hA hY hN cert hC
theorem agree_refutes_closed_cert_equiv :
    agree_refutes_closed_cert_wen_stmt.{u} ↔ agree_refutes_closed_cert_becoming_stmt.{u} := by
  constructor
  · intro h U Agree PropU u1 u2 hA hY hN cert hC
    have ⟨h1, rest⟩ := (dand_iff_and _ _).mp
      (h U Agree PropU u1 u2 hA hY ((dnot_iff_not _).mpr hN) cert hC)
    have ⟨h2, h3⟩ := (dand_iff_and _ _).mp rest
    exact ⟨fun hs hc => (dnot_iff_not _).mp (h1 hs) hc, h2,
      fun hb => (dnot_iff_not _).mp h3 ((dand_iff_and _ _).mpr hb)⟩
  · intro h U Agree PropU u1 u2 hA hY hN cert hC
    have ⟨h1, h2, h3⟩ := h U Agree PropU u1 u2 hA hY ((dnot_iff_not _).mp hN) cert hC
    exact (dand_iff_and _ _).mpr
      ⟨fun hs hc => (dnot_iff_not _).mpr (h1 hs) hc,
       (dand_iff_and _ _).mpr ⟨h2, (dnot_iff_not _).mpr fun hb => h3 ((dand_iff_and _ _).mp hb)⟩⟩

-- 10. fiberDecode_exact_iff
def fiberDecode_exact_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (q : S → Q) (P : S → Prop),
    DAnd ((∀ s, DAnd (DaoliKernelExport.FiberDecode.{u, v} S Q q P (q s) → P s)
                     (P s → DaoliKernelExport.FiberDecode.{u, v} S Q q P (q s))) →
            ∀ s t, DEq.{(v + 1)} Q (q s) (q t) → P s → P t)
         ((∀ s t, DEq.{(v + 1)} Q (q s) (q t) → P s → P t) →
            ∀ s, DAnd (DaoliKernelExport.FiberDecode.{u, v} S Q q P (q s) → P s)
                      (P s → DaoliKernelExport.FiberDecode.{u, v} S Q q P (q s)))

def fiberDecode_exact_iff_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (q : S → Q) (P : S → Prop),
    (∀ s, Becoming.Kernel.Modal.fiberDecode q P (q s) ↔ P s) ↔
    ∀ s t, q s = q t → P s → P t

theorem fiberDecode_exact_iff_wen_witness : fiberDecode_exact_iff_wen_stmt.{u, v} :=
  @DaoliKernelExport.fiberDecode_exact_iff.{u, v}
theorem fiberDecode_exact_iff_becoming_witness : fiberDecode_exact_iff_becoming_stmt.{u, v} :=
  @Becoming.Kernel.Modal.fiberDecode_exact_iff.{u, v}
theorem fiberDecode_exact_iff_equiv :
    fiberDecode_exact_iff_wen_stmt.{u, v} ↔ fiberDecode_exact_iff_becoming_stmt.{u, v} := by
  have helper : ∀ (S : Type u) (Q : Type v) (q : S → Q) (P : S → Prop),
      (∀ s, DAnd (DaoliKernelExport.FiberDecode.{u, v} S Q q P (q s) → P s)
                 (P s → DaoliKernelExport.FiberDecode.{u, v} S Q q P (q s))) ↔
      (∀ s, Becoming.Kernel.Modal.fiberDecode q P (q s) ↔ P s) := by
    intro S Q q P
    constructor
    · intro h s
      have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h s)
      exact ⟨fun hd => h1 ((fiberDecode_iff q P (q s)).mpr hd),
             fun hp => (fiberDecode_iff q P (q s)).mp (h2 hp)⟩
    · intro h s
      have ⟨h1, h2⟩ := h s
      exact (dand_iff_and _ _).mpr
        ⟨fun hd => h1 ((fiberDecode_iff q P (q s)).mp hd),
         fun hp => (fiberDecode_iff q P (q s)).mpr (h2 hp)⟩
  constructor
  · intro h S Q q P
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S Q q P)
    exact ⟨fun ha s t hq => h1 ((helper S Q q P).mpr ha) s t ((deq_iff_eq _ _).mpr hq),
           fun hb => (helper S Q q P).mp (h2 fun s t hq => hb s t ((deq_iff_eq _ _).mp hq))⟩
  · intro h S Q q P
    have ⟨h1, h2⟩ := h S Q q P
    exact (dand_iff_and _ _).mpr
      ⟨fun ha s t hq => h1 ((helper S Q q P).mp ha) s t ((deq_iff_eq _ _).mp hq),
       fun hb => (helper S Q q P).mpr (h2 fun s t hq => hb s t ((deq_iff_eq _ _).mpr hq))⟩

-- 11. exactSummary_iff_closed_fibers
def exactSummary_iff_closed_fibers_wen_stmt : Prop :=
  ∀ (C : Type u) (S : Type v) (Q : Type w) (live : C → S → Prop) (q : S → Q),
    DAnd (DaoliKernelExport.ExactSummary.{u, v, w} C S Q live q →
            ∀ c, DaoliKernelExport.Closed.{v} S (fun s t => DEq.{(w + 1)} Q (q s) (q t)) (live c))
         ((∀ c, DaoliKernelExport.Closed.{v} S (fun s t => DEq.{(w + 1)} Q (q s) (q t)) (live c)) →
            DaoliKernelExport.ExactSummary.{u, v, w} C S Q live q)

def exactSummary_iff_closed_fibers_becoming_stmt : Prop :=
  ∀ (C : Type u) (S : Type v) (Q : Type w) (live : C → S → Prop) (q : S → Q),
    Becoming.Kernel.Modal.ExactSummary live q ↔
    ∀ c, Becoming.Kernel.Modal.Closed (fun s t => q s = q t) (live c)

theorem exactSummary_iff_closed_fibers_wen_witness :
    exactSummary_iff_closed_fibers_wen_stmt.{u, v, w} :=
  @DaoliKernelExport.exactSummary_iff_closed_fibers.{u, v, w}
theorem exactSummary_iff_closed_fibers_becoming_witness :
    exactSummary_iff_closed_fibers_becoming_stmt.{u, v, w} :=
  @Becoming.Kernel.Modal.exactSummary_iff_closed_fibers.{u, v, w}
theorem exactSummary_iff_closed_fibers_equiv :
    exactSummary_iff_closed_fibers_wen_stmt.{u, v, w} ↔
    exactSummary_iff_closed_fibers_becoming_stmt.{u, v, w} := by
  have exactSumIff : ∀ (C : Type u) (S : Type v) (Q : Type w) (live : C → S → Prop) (q : S → Q),
      DaoliKernelExport.ExactSummary.{u, v, w} C S Q live q ↔
      Becoming.Kernel.Modal.ExactSummary live q := by
    intro C S Q live q
    constructor
    · intro h
      refine @DaoliKernelExport.Exists.rec.{(max u w) + 1} (C → Q → Prop) _
        (fun _ => Becoming.Kernel.Modal.ExactSummary live q) ?_ h
      intro sumLive hSum
      exact ⟨sumLive, fun c s => dand_to_iff (hSum c s)⟩
    · intro ⟨sumLive, hSum⟩
      exact DaoliKernelExport.Exists.mk sumLive (fun c s => iff_to_dand (hSum c s))
  constructor
  · intro h C S Q live q
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h C S Q live q)
    exact ⟨fun hs c s hs' t hq => h1 ((exactSumIff C S Q live q).mpr hs) c s hs' t ((deq_iff_eq _ _).mpr hq),
           fun hc => (exactSumIff C S Q live q).mp (h2 fun c s hs' t hq => hc c s hs' t ((deq_iff_eq _ _).mp hq))⟩
  · intro h C S Q live q
    have ⟨h1, h2⟩ := h C S Q live q
    exact (dand_iff_and _ _).mpr
      ⟨fun hs c s hs' t hq => h1 ((exactSumIff C S Q live q).mp hs) c s hs' t ((deq_iff_eq _ _).mp hq),
       fun hc => (exactSumIff C S Q live q).mpr (h2 fun c s hs' t hq => hc c s hs' t ((deq_iff_eq _ _).mpr hq))⟩

-- 12. realized_quotient_exists_iff
def realized_quotient_exists_iff_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (A : Type w)
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S),
    (∀ k, DEq.{(v + 1)} Q (q (sectionMap k)) k) →
    DAnd
      (DaoliKernelExport.Exists.{(max v w) + 1} (Q → A → Q)
        (fun reduced => ∀ s a, DEq.{(v + 1)} Q (q (next s a)) (reduced (q s) a)) →
       ∀ s t, DEq.{(v + 1)} Q (q s) (q t) → ∀ a, DEq.{(v + 1)} Q (q (next s a)) (q (next t a)))
      ((∀ s t, DEq.{(v + 1)} Q (q s) (q t) → ∀ a, DEq.{(v + 1)} Q (q (next s a)) (q (next t a))) →
       DaoliKernelExport.Exists.{(max v w) + 1} (Q → A → Q)
        (fun reduced => ∀ s a, DEq.{(v + 1)} Q (q (next s a)) (reduced (q s) a)))

def realized_quotient_exists_iff_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (A : Type w)
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S),
    (∀ k, q (sectionMap k) = k) →
    ((∃ reduced : Q → A → Q, ∀ s a, q (next s a) = reduced (q s) a) ↔
     ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a))

theorem realized_quotient_exists_iff_wen_witness :
    realized_quotient_exists_iff_wen_stmt.{u, v, w} :=
  @DaoliKernelExport.realized_quotient_exists_iff.{u, v, w}
theorem realized_quotient_exists_iff_becoming_witness :
    realized_quotient_exists_iff_becoming_stmt.{u, v, w} :=
  @Becoming.Kernel.Modal.realized_quotient_exists_iff.{u, v, w}
theorem realized_quotient_exists_iff_equiv :
    realized_quotient_exists_iff_wen_stmt.{u, v, w} ↔
    realized_quotient_exists_iff_becoming_stmt.{u, v, w} := by
  have exIff : ∀ (S : Type u) (Q : Type v) (A : Type w) (next : S → A → S) (q : S → Q),
      DaoliKernelExport.Exists.{(max v w) + 1} (Q → A → Q)
        (fun reduced => ∀ s a, DEq.{(v + 1)} Q (q (next s a)) (reduced (q s) a)) ↔
      (∃ reduced : Q → A → Q, ∀ s a, q (next s a) = reduced (q s) a) := by
    intro S Q A next q
    constructor
    · intro h
      refine @DaoliKernelExport.Exists.rec.{(max v w) + 1} (Q → A → Q) _
        (fun _ => ∃ reduced : Q → A → Q, ∀ s a, q (next s a) = reduced (q s) a) ?_ h
      intro reduced hr
      exact ⟨reduced, fun s a => (deq_iff_eq _ _).mp (hr s a)⟩
    · intro ⟨reduced, hr⟩
      exact DaoliKernelExport.Exists.mk reduced (fun s a => (deq_iff_eq _ _).mpr (hr s a))
  constructor
  · intro h S Q A next q sectionMap hBack
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S Q A next q sectionMap (fun k => (deq_iff_eq _ _).mpr (hBack k)))
    exact ⟨fun hex s t hq a => (deq_iff_eq _ _).mp (h1 ((exIff S Q A next q).mpr hex) s t ((deq_iff_eq _ _).mpr hq) a),
           fun hfib => (exIff S Q A next q).mp (h2 fun s t hq a => (deq_iff_eq _ _).mpr (hfib s t ((deq_iff_eq _ _).mp hq) a))⟩
  · intro h S Q A next q sectionMap hBack
    have ⟨h1, h2⟩ := h S Q A next q sectionMap (fun k => (deq_iff_eq _ _).mp (hBack k))
    exact (dand_iff_and _ _).mpr
      ⟨fun hex s t hq a => (deq_iff_eq _ _).mpr (h1 ((exIff S Q A next q).mp hex) s t ((deq_iff_eq _ _).mp hq) a),
       fun hfib => (exIff S Q A next q).mpr (h2 fun s t hq a => (deq_iff_eq _ _).mp (hfib s t ((deq_iff_eq _ _).mpr hq) a))⟩

-- 13. paramIndep_iff_closed
def paramIndep_iff_closed_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DAnd (DaoliKernelExport.ParamIndep.{u, v} D V law →
            DaoliKernelExport.Closed.{(max u v)} (DaoliKernelExport.Prod.{u, v} D V)
              (fun p q => DEq.{(u + 1)} D (DaoliKernelExport.Prod.fst.{u, v} D V p)
                                          (DaoliKernelExport.Prod.fst.{u, v} D V q))
              (fun p => law (DaoliKernelExport.Prod.fst.{u, v} D V p)
                            (DaoliKernelExport.Prod.snd.{u, v} D V p)))
         (DaoliKernelExport.Closed.{(max u v)} (DaoliKernelExport.Prod.{u, v} D V)
            (fun p q => DEq.{(u + 1)} D (DaoliKernelExport.Prod.fst.{u, v} D V p)
                                        (DaoliKernelExport.Prod.fst.{u, v} D V q))
            (fun p => law (DaoliKernelExport.Prod.fst.{u, v} D V p)
                          (DaoliKernelExport.Prod.snd.{u, v} D V p)) →
          DaoliKernelExport.ParamIndep.{u, v} D V law)

def paramIndep_iff_closed_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.Kernel.Modal.ParamIndep law ↔
    Becoming.Kernel.Modal.Closed (fun (p q : D × V) => p.1 = q.1) (fun p => law p.1 p.2)

theorem paramIndep_iff_closed_wen_witness : paramIndep_iff_closed_wen_stmt.{u, v} :=
  @DaoliKernelExport.paramIndep_iff_closed.{u, v}
theorem paramIndep_iff_closed_becoming_witness : paramIndep_iff_closed_becoming_stmt.{u, v} :=
  @Becoming.Kernel.Modal.paramIndep_iff_closed.{u, v}
theorem paramIndep_iff_closed_equiv :
    paramIndep_iff_closed_wen_stmt.{u, v} ↔ paramIndep_iff_closed_becoming_stmt.{u, v} := by
  have helper : ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
      DaoliKernelExport.Closed.{(max u v)} (DaoliKernelExport.Prod.{u, v} D V)
        (fun p q => DEq.{(u + 1)} D (DaoliKernelExport.Prod.fst.{u, v} D V p)
                                    (DaoliKernelExport.Prod.fst.{u, v} D V q))
        (fun p => law (DaoliKernelExport.Prod.fst.{u, v} D V p)
                      (DaoliKernelExport.Prod.snd.{u, v} D V p)) ↔
      Becoming.Kernel.Modal.Closed (fun (p q : D × V) => p.1 = q.1) (fun p => law p.1 p.2) := by
    intro D V law
    constructor
    · intro h p hp q hEq
      exact h (leanToProd p) hp (leanToProd q) ((deq_iff_eq _ _).mpr hEq)
    · intro h p hp q hEq
      exact h (prodToLean p) hp (prodToLean q) ((deq_iff_eq _ _).mp hEq)
  constructor
  · intro h D V law
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h D V law)
    exact ⟨fun hi => (helper D V law).mp (h1 hi),
           fun hc => h2 ((helper D V law).mpr hc)⟩
  · intro h D V law
    have ⟨h1, h2⟩ := h D V law
    exact (dand_iff_and _ _).mpr
      ⟨fun hi => (helper D V law).mpr (h1 hi),
       fun hc => h2 ((helper D V law).mp hc)⟩

-- 14. ParamIndep.cannot_entail
def ParamIndep_cannot_entail_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.ParamIndep.{u, v} D V law → ∀ (Target : V → Prop) (d : D) (a : V),
      law d a → ∀ a0, (Target a0 → DFalse) → (∀ d' a', law d' a' → Target a') → DFalse

def ParamIndep_cannot_entail_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.Kernel.Modal.ParamIndep law → ∀ (Target : V → Prop) (d : D) (a : V),
      law d a → ∀ a0, ¬ Target a0 → ¬ (∀ d' a', law d' a' → Target a')

theorem ParamIndep_cannot_entail_wen_witness : ParamIndep_cannot_entail_wen_stmt.{u, v} :=
  @DaoliKernelExport.ParamIndep.cannot_entail.{u, v}
theorem ParamIndep_cannot_entail_becoming_witness : ParamIndep_cannot_entail_becoming_stmt.{u, v} :=
  fun D V law ind Target d a holds a0 fails =>
    @Becoming.Kernel.Modal.ParamIndep.cannot_entail.{u, v} D V law ind Target d a holds a0 fails
theorem ParamIndep_cannot_entail_equiv :
    ParamIndep_cannot_entail_wen_stmt.{u, v} ↔ ParamIndep_cannot_entail_becoming_stmt.{u, v} :=
  ⟨fun h D V law ind Target d a holds a0 fails =>
     (dnot_iff_not _).mp (h D V law ind Target d a holds a0 ((dnot_iff_not _).mpr fails)),
   fun h D V law ind Target d a holds a0 fails =>
     (dnot_iff_not _).mpr (h D V law ind Target d a holds a0 ((dnot_iff_not _).mp fails))⟩

-- 15. fiberSplit_iff_not_closed
def fiberSplit_iff_not_closed_wen_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
    (∀ s, Dec (P s)) →
    (∀ a b : S₂, Dec (DEq.{(v + 1)} S₂ a b)) →
    ∀ (all : DaoliKernelExport.List.{u} S₁),
      (∀ s, DaoliKernelExport.Mem.{u} S₁ s all) →
      DAnd (DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P →
              (DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P → DFalse))
           ((DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P → DFalse) →
              DaoliKernelExport.FiberSplit.{u, v} S₁ S₂ proj P)

def fiberSplit_iff_not_closed_becoming_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
    (∀ s, Decidable (P s)) →
    DecidableEq S₂ →
    ∀ (all : _root_.List S₁),
      (∀ s, s ∈ all) →
      (Becoming.Kernel.Modal.FiberSplit proj P ↔
       ¬ Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) P)

theorem fiberSplit_iff_not_closed_wen_witness :
    fiberSplit_iff_not_closed_wen_stmt.{u, v} :=
  @DaoliKernelExport.fiberSplit_iff_not_closed.{u, v}

theorem fiberSplit_iff_not_closed_becoming_witness :
    fiberSplit_iff_not_closed_becoming_stmt.{u, v} :=
  fun _ _ proj P decP decEq _ hAll =>
    @Becoming.Kernel.Modal.fiberSplit_iff_not_closed _ _ proj P decP decEq _ hAll

theorem fiberSplit_iff_not_closed_equiv :
    fiberSplit_iff_not_closed_wen_stmt.{u, v} ↔ fiberSplit_iff_not_closed_becoming_stmt.{u, v} := by
  have clIff : ∀ (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop),
      DaoliKernelExport.Closed.{u} S₁ (fun x y => DEq.{(v + 1)} S₂ (proj x) (proj y)) P ↔
      Becoming.Kernel.Modal.Closed (fun x y => proj x = proj y) P := by
    intro S₁ S₂ proj P
    exact ⟨fun hc x hx y hEq => hc x hx y ((deq_iff_eq _ _).mpr hEq),
           fun hc x hx y hEq => hc x hx y ((deq_iff_eq _ _).mp hEq)⟩
  constructor
  · intro h S₁ S₂ proj P decP decEq all hAll
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h S₁ S₂ proj P
      (fun s => decidableToDec (decP s))
      (fun a b => match decEq a b with
        | isTrue hab => Dec.isTrue ((deq_iff_eq _ _).mpr hab)
        | isFalse hnab => Dec.isFalse (fun hd => False.elim (hnab ((deq_iff_eq _ _).mp hd))))
      (leanToList all) (fun s => dmem_of_mem (hAll s)))
    exact ⟨fun hs hc => (dnot_iff_not _).mp (h1 ((fiberSplit_iff proj P).mpr hs)) ((clIff S₁ S₂ proj P).mpr hc),
           fun hnc => (fiberSplit_iff proj P).mp (h2 ((dnot_iff_not _).mpr fun hc => hnc ((clIff S₁ S₂ proj P).mp hc)))⟩
  · intro h S₁ S₂ proj P decP decEq all hAll
    have ⟨h1, h2⟩ := h S₁ S₂ proj P
      (fun s => decToDecidable (decP s))
      (fun a b => match decToDecidable (decEq a b) with
        | isTrue hab => isTrue ((deq_iff_eq _ _).mp hab)
        | isFalse hnab => isFalse (fun hEq => hnab ((deq_iff_eq _ _).mpr hEq)))
      (listToLean all) (fun s => mem_of_dmem (hAll s))
    exact (dand_iff_and _ _).mpr
      ⟨fun hs => (dnot_iff_not _).mpr fun hc => h1 ((fiberSplit_iff proj P).mp hs) ((clIff S₁ S₂ proj P).mp hc),
       fun hnc => (fiberSplit_iff proj P).mpr (h2 fun hc => (dnot_iff_not _).mp hnc ((clIff S₁ S₂ proj P).mpr hc))⟩

-- 16. bestSound_sound
def bestSound_sound_wen_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (T : U → Prop),
    DAnd (DaoliKernelExport.Closed.{u} U Agree (DaoliKernelExport.BestSound.{u} U Agree T))
         (∀ u, DaoliKernelExport.BestSound.{u} U Agree T u → T u)

def bestSound_sound_becoming_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (T : U → Prop),
    Becoming.Kernel.Modal.SoundFor Agree (Becoming.Kernel.Modal.BestSound Agree T) T

theorem bestSound_sound_wen_witness : bestSound_sound_wen_stmt.{u} :=
  @DaoliKernelExport.bestSound_sound.{u}
theorem bestSound_sound_becoming_witness : bestSound_sound_becoming_stmt.{u} :=
  @Becoming.Kernel.Modal.best_soundFor.{u}
theorem bestSound_sound_equiv :
    bestSound_sound_wen_stmt.{u} ↔ bestSound_sound_becoming_stmt.{u} := by
  constructor
  · intro h U Agree T
    have ⟨hCl, hSub⟩ := (dand_iff_and _ _).mp (h U Agree T)
    exact ⟨fun x hx y hxy => (bestSound_def_iff Agree T y).mp
             (hCl x ((bestSound_def_iff Agree T x).mpr hx) y hxy),
           fun x hx => hSub x ((bestSound_def_iff Agree T x).mpr hx)⟩
  · intro h U Agree T
    have ⟨hCl, hSub⟩ := h U Agree T
    exact (dand_iff_and _ _).mpr
      ⟨fun x hx y hxy => (bestSound_def_iff Agree T y).mpr
         (hCl x ((bestSound_def_iff Agree T x).mp hx) y hxy),
       fun x hx => hSub x ((bestSound_def_iff Agree T x).mp hx)⟩

#print axioms box_mono_wen_witness
#print axioms box_mono_becoming_witness
#print axioms box_mono_equiv
#print axioms closed_antitone_rel_wen_witness
#print axioms closed_antitone_rel_becoming_witness
#print axioms closed_antitone_rel_equiv
#print axioms closed_iff_respects_wen_witness
#print axioms closed_iff_respects_becoming_witness
#print axioms closed_iff_respects_equiv
#print axioms closed_iff_process_invariant_wen_witness
#print axioms closed_iff_process_invariant_becoming_witness
#print axioms closed_iff_process_invariant_equiv
#print axioms respecting_reads_alike_wen_witness
#print axioms respecting_reads_alike_becoming_witness
#print axioms respecting_reads_alike_equiv
#print axioms Closed_not_entails_wen_witness
#print axioms Closed_not_entails_becoming_witness
#print axioms Closed_not_entails_equiv
#print axioms Closed_cannot_entail_wen_witness
#print axioms Closed_cannot_entail_becoming_witness
#print axioms Closed_cannot_entail_equiv
#print axioms factorizing_cert_iff_closed_wen_witness
#print axioms factorizing_cert_iff_closed_becoming_witness
#print axioms factorizing_cert_iff_closed_equiv
#print axioms agree_refutes_closed_cert_wen_witness
#print axioms agree_refutes_closed_cert_becoming_witness
#print axioms agree_refutes_closed_cert_equiv
#print axioms fiberDecode_exact_iff_wen_witness
#print axioms fiberDecode_exact_iff_becoming_witness
#print axioms fiberDecode_exact_iff_equiv
#print axioms exactSummary_iff_closed_fibers_wen_witness
#print axioms exactSummary_iff_closed_fibers_becoming_witness
#print axioms exactSummary_iff_closed_fibers_equiv
#print axioms realized_quotient_exists_iff_wen_witness
#print axioms realized_quotient_exists_iff_becoming_witness
#print axioms realized_quotient_exists_iff_equiv
#print axioms paramIndep_iff_closed_wen_witness
#print axioms paramIndep_iff_closed_becoming_witness
#print axioms paramIndep_iff_closed_equiv
#print axioms ParamIndep_cannot_entail_wen_witness
#print axioms ParamIndep_cannot_entail_becoming_witness
#print axioms ParamIndep_cannot_entail_equiv
#print axioms fiberSplit_iff_not_closed_wen_witness
#print axioms fiberSplit_iff_not_closed_becoming_witness
#print axioms fiberSplit_iff_not_closed_equiv
#print axioms bestSound_sound_wen_witness
#print axioms bestSound_sound_becoming_witness
#print axioms bestSound_sound_equiv

end WenCoreEquiv.P1Modal
