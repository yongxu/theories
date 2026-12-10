import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import WenIdealExport.PersistenceIdealExport

set_option autoImplicit false

namespace WenIdealEquivalence.Persistence

open DaoliKernelExport
open Becoming.Kernel.Modal

universe u v

-- ============================================================================
-- Core Init-only structural bridges (0-axiom, zero extensionality)
-- ============================================================================

theorem dand_iff_and {P Q : Prop} : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => ⟨fstP P Q h, sndP P Q h⟩, fun ⟨a, b⟩ => DAnd.conj a b⟩

theorem dexists_iff_exists {A : Type (u + 1)} (P : A → Prop) :
    DaoliKernelExport.Exists.{u + 2} A P ↔ ∃ y : A, P y :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{u + 2} A P (fun _ => ∃ y : A, P y) (fun z hz => ⟨z, hz⟩) h,
   fun ⟨z, hz⟩ => DaoliKernelExport.Exists.mk z hz⟩

-- ============================================================================
-- Statement Equivalences (WenIdeal ↔ Becoming.Kernel.Modal Gfp)
-- ============================================================================

theorem monotoneOp_iff {S : Type u} (F : (S → Prop) → S → Prop) :
    DaoliKernelExport.MonotoneOp.{u} S F ↔ Becoming.Kernel.Modal.MonotoneOp F :=
  ⟨fun h P Q hp x => h P Q hp x, fun h P Q hp x => h P Q hp x⟩

theorem postFixed_iff {S : Type u} (F : (S → Prop) → S → Prop) (P : S → Prop) :
    DaoliKernelExport.PostFixed.{u} S F P ↔ Becoming.Kernel.Modal.PostFixed F P :=
  ⟨fun h x => h x, fun h x => h x⟩

theorem gfp_iff {S : Type u} (F : (S → Prop) → S → Prop) (x : S) :
    DaoliKernelExport.Gfp.{u} S F x ↔ Becoming.Kernel.Modal.Gfp F x :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{u + 1} (S → Prop)
      (fun P => DAnd (DaoliKernelExport.PostFixed.{u} S F P) (P x))
      (fun _ => Becoming.Kernel.Modal.Gfp F x)
      (fun P hp => ⟨P, fstP _ _ hp, sndP _ _ hp⟩) h,
   fun ⟨P, hp, px⟩ => DaoliKernelExport.Exists.mk P (DAnd.conj hp px)⟩

-- ============================================================================
-- Witness & Bidirectional Equivalence Theorems
-- ============================================================================

theorem gfp_greatest_wen_witness {S : Type u} (F : (S → Prop) → S → Prop) (P : S → Prop)
    (hp : DaoliKernelExport.PostFixed.{u} S F P) (x : S) (hx : P x) :
    DaoliKernelExport.Gfp.{u} S F x :=
  DaoliKernelExport.gfp_greatest.{u} S F P hp x hx

theorem gfp_greatest_becoming_witness {S : Type u} (F : (S → Prop) → S → Prop) (P : S → Prop)
    (hp : Becoming.Kernel.Modal.PostFixed F P) (x : S) (hx : P x) :
    Becoming.Kernel.Modal.Gfp F x :=
  @Becoming.Kernel.Modal.gfp_greatest.{u} S F P hp x hx

theorem gfp_greatest_equiv {S : Type u} (F : (S → Prop) → S → Prop) (P : S → Prop) (x : S) :
    (DaoliKernelExport.PostFixed.{u} S F P → P x → DaoliKernelExport.Gfp.{u} S F x) ↔
    (Becoming.Kernel.Modal.PostFixed F P → P x → Becoming.Kernel.Modal.Gfp F x) := by
  constructor
  · intro hw hp hx
    exact (gfp_iff F x).mp (hw hp hx)
  · intro hb hp hx
    exact (gfp_iff F x).mpr (hb hp hx)

theorem gfp_postfixed_wen_witness {S : Type u} (F : (S → Prop) → S → Prop)
    (hm : DaoliKernelExport.MonotoneOp.{u} S F) :
    DaoliKernelExport.PostFixed.{u} S F (DaoliKernelExport.Gfp.{u} S F) :=
  DaoliKernelExport.gfp_postfixed.{u} S F hm

theorem gfp_postfixed_becoming_witness {S : Type u} (F : (S → Prop) → S → Prop)
    (hm : Becoming.Kernel.Modal.MonotoneOp F) :
    Becoming.Kernel.Modal.PostFixed F (Becoming.Kernel.Modal.Gfp F) :=
  @Becoming.Kernel.Modal.gfp_postfixed.{u} S F hm

theorem gfp_postfixed_equiv {S : Type u} (F : (S → Prop) → S → Prop) :
    (DaoliKernelExport.MonotoneOp.{u} S F →
      DaoliKernelExport.PostFixed.{u} S F (DaoliKernelExport.Gfp.{u} S F)) ↔
    (Becoming.Kernel.Modal.MonotoneOp F →
      Becoming.Kernel.Modal.PostFixed F (Becoming.Kernel.Modal.Gfp F)) := by
  constructor
  · intro hw hm x hx
    have hgx := hw hm x ((gfp_iff F x).mpr hx)
    exact hm (DaoliKernelExport.Gfp.{u} S F) (Becoming.Kernel.Modal.Gfp F)
      (fun y hy => (gfp_iff F y).mp hy) x hgx
  · intro hb hm x hx
    have hbx := hb hm x ((gfp_iff F x).mp hx)
    exact hm (Becoming.Kernel.Modal.Gfp F) (DaoliKernelExport.Gfp.{u} S F)
      (fun y hy => (gfp_iff F y).mpr hy) x hbx

theorem gfp_fixed_wen_witness {S : Type u} (F : (S → Prop) → S → Prop)
    (hm : DaoliKernelExport.MonotoneOp.{u} S F) (x : S) :
    DAnd (DaoliKernelExport.Gfp.{u} S F x → F (DaoliKernelExport.Gfp.{u} S F) x)
         (F (DaoliKernelExport.Gfp.{u} S F) x → DaoliKernelExport.Gfp.{u} S F x) :=
  DaoliKernelExport.gfp_fixed.{u} S F hm x

theorem gfp_fixed_becoming_witness {S : Type u} (F : (S → Prop) → S → Prop)
    (hm : Becoming.Kernel.Modal.MonotoneOp F) (x : S) :
    Becoming.Kernel.Modal.Gfp F x ↔ F (Becoming.Kernel.Modal.Gfp F) x :=
  @Becoming.Kernel.Modal.gfp_fixed.{u} S F hm x

theorem gfp_fixed_equiv {S : Type u} (F : (S → Prop) → S → Prop) (x : S) :
    (DaoliKernelExport.MonotoneOp.{u} S F →
      DAnd (DaoliKernelExport.Gfp.{u} S F x → F (DaoliKernelExport.Gfp.{u} S F) x)
           (F (DaoliKernelExport.Gfp.{u} S F) x → DaoliKernelExport.Gfp.{u} S F x)) ↔
    (Becoming.Kernel.Modal.MonotoneOp F →
      (Becoming.Kernel.Modal.Gfp F x ↔ F (Becoming.Kernel.Modal.Gfp F) x)) := by
  constructor
  · intro hw hm
    have d := hw hm
    constructor
    · intro hx
      exact hm _ _ (fun y hy => (gfp_iff F y).mp hy) x (fstP _ _ d ((gfp_iff F x).mpr hx))
    · intro hfx
      exact (gfp_iff F x).mp (sndP _ _ d (hm _ _ (fun y hy => (gfp_iff F y).mpr hy) x hfx))
  · intro hb hm
    have b := hb hm
    refine DAnd.conj ?_ ?_
    · intro hx
      exact hm _ _ (fun y hy => (gfp_iff F y).mpr hy) x (b.mp ((gfp_iff F x).mp hx))
    · intro hfx
      exact (gfp_iff F x).mpr (b.mpr (hm _ _ (fun y hy => (gfp_iff F y).mp hy) x hfx))

theorem gfp_step_viability_wen_witness {S : Type u} (R : S → S → Prop) (g : S → Prop) (x : S)
    (hv : DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.guardBoxOp.{u} S R g) x) :
    DAnd (g x) (∀ y : S, R x y → DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.guardBoxOp.{u} S R g) y) :=
  DaoliKernelExport.gfp_step_viability.{u} S R g x hv

theorem gfp_step_viability_becoming_witness {S : Type u} (R : S → S → Prop) (g : S → Prop) (x : S)
    (hv : Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp R g) x) :
    g x ∧ ∀ y : S, R x y → Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp R g) y :=
  (@Becoming.Kernel.Modal.gfp_fixed.{u} S (Becoming.Kernel.Modal.guardBoxOp R g)
    (Becoming.Kernel.Modal.guardBoxOp_mono R g) x).mp hv

theorem gfp_step_viability_equiv {S : Type u} (R : S → S → Prop) (g : S → Prop) (x : S) :
    (DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.guardBoxOp.{u} S R g) x →
      DAnd (g x) (∀ y : S, R x y → DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.guardBoxOp.{u} S R g) y)) ↔
    (Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp R g) x →
      g x ∧ ∀ y : S, R x y → Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp R g) y) := by
  constructor
  · intro hw hv
    have hv' : DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.guardBoxOp.{u} S R g) x := by
      rcases hv with ⟨P, hp, px⟩
      exact DaoliKernelExport.Exists.mk P (DAnd.conj (fun z pz => DAnd.conj (hp z pz).1 (hp z pz).2) px)
    have d := hw hv'
    refine ⟨fstP _ _ d, fun y ry => ?_⟩
    have gy := sndP _ _ d y ry
    exact @DaoliKernelExport.Exists.rec.{u + 1} (S → Prop)
      (fun P => DAnd (DaoliKernelExport.PostFixed.{u} S (DaoliKernelExport.guardBoxOp.{u} S R g) P) (P y))
      (fun _ => Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp R g) y)
      (fun P hp => ⟨P, fun z pz => ⟨fstP _ _ (fstP _ _ hp z pz), sndP _ _ (fstP _ _ hp z pz)⟩, sndP _ _ hp⟩) gy
  · intro hb hv
    have hv' : Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp R g) x :=
      @DaoliKernelExport.Exists.rec.{u + 1} (S → Prop)
        (fun P => DAnd (DaoliKernelExport.PostFixed.{u} S (DaoliKernelExport.guardBoxOp.{u} S R g) P) (P x))
        (fun _ => Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp R g) x)
        (fun P hp => ⟨P, fun z pz => ⟨fstP _ _ (fstP _ _ hp z pz), sndP _ _ (fstP _ _ hp z pz)⟩, sndP _ _ hp⟩) hv
    have ⟨gx, hstep⟩ := hb hv'
    refine DAnd.conj gx (fun y ry => ?_)
    rcases hstep y ry with ⟨P, hp, py⟩
    exact DaoliKernelExport.Exists.mk P (DAnd.conj (fun z pz => DAnd.conj (hp z pz).1 (hp z pz).2) py)

#print axioms gfp_greatest_wen_witness
#print axioms gfp_greatest_equiv
#print axioms gfp_postfixed_wen_witness
#print axioms gfp_postfixed_equiv
#print axioms gfp_fixed_wen_witness
#print axioms gfp_fixed_equiv
#print axioms gfp_step_viability_wen_witness
#print axioms gfp_step_viability_equiv
#print axioms Persistence_ideal_all

end WenIdealEquivalence.Persistence
