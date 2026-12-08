import Becoming.Kernel.Modal
import WenIdealExport.ModalIdealExport

set_option autoImplicit false

namespace WenIdealEquivalence.Modal

open DaoliKernelExport
open Becoming.Kernel.Modal

universe u v

-- ============================================================================
-- Core Init-only structural bridges (0-axiom, zero extensionality)
-- ============================================================================

theorem deq_iff_eq {A : Type u} (a b : A) : DEq.{u + 1} A a b ↔ a = b :=
  ⟨fun h => @DEq.rec.{0, u + 1} A a (fun c _ => a = c) rfl b h,
   fun h => by subst h; exact DEq.refl⟩

theorem dand_iff_and {P Q : Prop} : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => ⟨fstP P Q h, @DAnd.rec P Q (fun _ => Q) (fun _ hq => hq) h⟩,
   fun ⟨a, b⟩ => DAnd.conj a b⟩

theorem dfalse_iff_false : DFalse ↔ False :=
  ⟨fun h => DFalse.rec (fun _ => False) h, fun h => False.elim h⟩

theorem dexists_iff_exists {A : Type u} (P : A → Prop) :
    DaoliKernelExport.Exists.{u + 1} A P ↔ ∃ y : A, P y :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{u + 1} A P (fun _ => ∃ y : A, P y) (fun z hz => ⟨z, hz⟩) h,
   fun ⟨z, hz⟩ => DaoliKernelExport.Exists.mk z hz⟩

-- ============================================================================
-- Statement Equivalences (WenIdeal ↔ Becoming.Kernel.Modal)
-- ============================================================================

theorem box_iff {S : Type u} (R : S → S → Prop) (P : S → Prop) (x : S) :
    DaoliKernelExport.Box.{u} S R P x ↔ Becoming.Kernel.Modal.Box R P x :=
  ⟨fun h y r => h y r, fun h y r => h y r⟩

theorem closed_iff {S : Type u} (R : S → S → Prop) (P : S → Prop) :
    DaoliKernelExport.Closed.{u} S R P ↔ Becoming.Kernel.Modal.Closed R P :=
  ⟨fun h x px y r => h x px y r, fun h x px y r => h x px y r⟩

-- ============================================================================
-- Witness & Bidirectional Equivalence Theorems
-- ============================================================================

theorem closed_iff_respects_wen_witness {S : Type u} (R : S → S → Prop) (P : S → Prop) :
    DAnd (DaoliKernelExport.Closed.{u} S R P → ∀ x y : S, R x y → P x → P y)
         ((∀ x y : S, R x y → P x → P y) → DaoliKernelExport.Closed.{u} S R P) :=
  DaoliKernelExport.closed_iff_respects.{u} S R P

theorem closed_iff_respects_becoming_witness {S : Type u} (R : S → S → Prop) (P : S → Prop) :
    Becoming.Kernel.Modal.Closed R P ↔ (∀ x y : S, R x y → P x → P y) :=
  @Becoming.Kernel.Modal.closed_iff_respects.{u} S R P

theorem closed_iff_respects_equiv {S : Type u} (R : S → S → Prop) (P : S → Prop) :
    DAnd (DaoliKernelExport.Closed.{u} S R P → ∀ x y : S, R x y → P x → P y)
         ((∀ x y : S, R x y → P x → P y) → DaoliKernelExport.Closed.{u} S R P) ↔
    (Becoming.Kernel.Modal.Closed R P ↔ ∀ x y : S, R x y → P x → P y) := by
  constructor
  · intro h
    exact ⟨fun hc x y r px => fstP _ _ h hc x y r px,
           fun hr x px y r => @DAnd.rec _ _ (fun _ => _) (fun _ h2 => h2) h hr x px y r⟩
  · intro hb
    exact DAnd.conj (fun hc x y r px => hb.mp hc x y r px)
                    (fun hr x px y r => hb.mpr hr x px y r)

theorem exactSummary_iff_closed_fibers_wen_witness {S : Type u} {A : Type v}
    (q : S → A) (P : S → Prop) :
    DAnd (DaoliKernelExport.Closed.{u} S (fun x y => DEq.{v + 1} A (q x) (q y)) P →
           ∀ x y : S, DEq.{v + 1} A (q x) (q y) → DAnd (P x → P y) (P y → P x))
         ((∀ x y : S, DEq.{v + 1} A (q x) (q y) → DAnd (P x → P y) (P y → P x)) →
           DaoliKernelExport.Closed.{u} S (fun x y => DEq.{v + 1} A (q x) (q y)) P) :=
  DaoliKernelExport.exactSummary_iff_closed_fibers.{u, v} S A q P

theorem exactSummary_iff_closed_fibers_becoming_witness {S : Type u} {A : Type v}
    (q : S → A) (P : S → Prop) :
    Becoming.Kernel.Modal.Closed (fun x y => q x = q y) P ↔
      (∀ x y : S, q x = q y → (P x ↔ P y)) :=
  ⟨fun hc x y hxy => (Becoming.Kernel.Modal.exactSummary_iff_fibers (fun _ : PUnit.{1} => P) q).mp
      ((Becoming.Kernel.Modal.exactSummary_iff_closed_fibers (fun _ : PUnit.{1} => P) q).mpr (fun _ => hc)) x y hxy PUnit.unit,
   fun hb => (Becoming.Kernel.Modal.exactSummary_iff_closed_fibers (fun _ : PUnit.{1} => P) q).mp
      ((Becoming.Kernel.Modal.exactSummary_iff_fibers (fun _ : PUnit.{1} => P) q).mpr (fun _ _ hst _ => hb _ _ hst)) PUnit.unit⟩

theorem exactSummary_iff_closed_fibers_equiv {S : Type u} {A : Type v}
    (q : S → A) (P : S → Prop) :
    DAnd (DaoliKernelExport.Closed.{u} S (fun x y => DEq.{v + 1} A (q x) (q y)) P →
           ∀ x y : S, DEq.{v + 1} A (q x) (q y) → DAnd (P x → P y) (P y → P x))
         ((∀ x y : S, DEq.{v + 1} A (q x) (q y) → DAnd (P x → P y) (P y → P x)) →
           DaoliKernelExport.Closed.{u} S (fun x y => DEq.{v + 1} A (q x) (q y)) P) ↔
    (Becoming.Kernel.Modal.Closed (fun x y => q x = q y) P ↔
      ∀ x y : S, q x = q y → (P x ↔ P y)) := by
  constructor
  · intro h
    constructor
    · intro hc x y hxy
      have hc' : DaoliKernelExport.Closed.{u} S (fun a b => DEq.{v + 1} A (q a) (q b)) P :=
        fun a pa b hab => hc a pa b ((deq_iff_eq _ _).mp hab)
      have d := fstP _ _ h hc' x y ((deq_iff_eq _ _).mpr hxy)
      exact ⟨fstP _ _ d, @DAnd.rec _ _ (fun _ => _) (fun _ h2 => h2) d⟩
    · intro he x px y hxy
      have he' : ∀ a b : S, DEq.{v + 1} A (q a) (q b) → DAnd (P a → P b) (P b → P a) :=
        fun a b hab => DAnd.conj (he a b ((deq_iff_eq _ _).mp hab)).mp (he a b ((deq_iff_eq _ _).mp hab)).mpr
      exact (@DAnd.rec _ _ (fun _ => _) (fun _ h2 => h2) h he') x px y ((deq_iff_eq _ _).mpr hxy)
  · intro hb
    refine DAnd.conj ?_ ?_
    · intro hc x y hxy
      have hc' : Becoming.Kernel.Modal.Closed (fun a b => q a = q b) P :=
        fun a pa b hab => hc a pa b ((deq_iff_eq _ _).mpr hab)
      have e := hb.mp hc' x y ((deq_iff_eq _ _).mp hxy)
      exact DAnd.conj e.mp e.mpr
    · intro he x px y hxy
      have he' : ∀ a b : S, q a = q b → (P a ↔ P b) :=
        fun a b hab =>
          let d := he a b ((deq_iff_eq _ _).mpr hab)
          ⟨fstP _ _ d, @DAnd.rec _ _ (fun _ => _) (fun _ h2 => h2) d⟩
      exact (hb.mpr he') x px y ((deq_iff_eq _ _).mp hxy)

theorem paramIndep_witness_split_wen_witness {D : Type u} {V : Type v}
    (l g : D → V → Prop) (d : D) (v1 v2 : V)
    (h1 : l d v1) (h2 : l d v2) (hg1 : g d v1) (hg2 : g d v2 → DFalse) :
    (∀ x : D, DaoliKernelExport.Exists.{v + 1} V (fun v => l x v) → ∀ v : V, l x v → g x v) → DFalse :=
  DaoliKernelExport.paramIndep_witness_split.{u, v} D V l g d v1 v2 h1 h2 hg1 hg2

theorem paramIndep_witness_split_becoming_witness {D : Type u} {V : Type v}
    (l g : D → V → Prop) (d : D) (v1 v2 : V)
    (h1 : l d v1) (h2 : l d v2) (_hg1 : g d v1) (hg2 : ¬ g d v2) :
    ¬ (∀ x : D, (∃ v : V, l x v) → ∀ v : V, l x v → g x v) :=
  fun h => hg2 (h d ⟨v1, h1⟩ v2 h2)

theorem paramIndep_witness_split_equiv {D : Type u} {V : Type v}
    (l g : D → V → Prop) (d : D) (v1 v2 : V) :
    (l d v1 → l d v2 → g d v1 → (g d v2 → DFalse) →
      (∀ x : D, DaoliKernelExport.Exists.{v + 1} V (fun v => l x v) → ∀ v : V, l x v → g x v) → DFalse) ↔
    (l d v1 → l d v2 → g d v1 → ¬ g d v2 →
      ¬ (∀ x : D, (∃ v : V, l x v) → ∀ v : V, l x v → g x v)) := by
  constructor
  · intro hw h1 h2 hg1 hg2 h
    have hg2' : g d v2 → DFalse := fun p => False.elim (hg2 p)
    have h' : ∀ x : D, DaoliKernelExport.Exists.{v + 1} V (fun v => l x v) → ∀ v : V, l x v → g x v :=
      fun x ex => h x (dexists_iff_exists _ |>.mp ex)
    exact dfalse_iff_false.mp (hw h1 h2 hg1 hg2' h')
  · intro hb h1 h2 hg1 hg2 h
    have hg2' : ¬ g d v2 := fun p => dfalse_iff_false.mp (hg2 p)
    have h' : ∀ x : D, (∃ v : V, l x v) → ∀ v : V, l x v → g x v :=
      fun x ex => h x (dexists_iff_exists _ |>.mpr ex)
    exact dfalse_iff_false.mpr (hb h1 h2 hg1 hg2' h')

#print axioms closed_iff_respects_wen_witness
#print axioms closed_iff_respects_equiv
#print axioms exactSummary_iff_closed_fibers_wen_witness
#print axioms exactSummary_iff_closed_fibers_equiv
#print axioms paramIndep_witness_split_wen_witness
#print axioms paramIndep_witness_split_equiv
#print axioms Modal_ideal_all

end WenIdealEquivalence.Modal
