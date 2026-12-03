import DaoliUCIC.Plane1Closure
import DaoliUCIC.TaggedSoundness

set_option warningAsError true
set_option genInjectivity false
set_option backward.match.sparseCases false

/-! Classical discharge of dependent-product closure for the bounded Aczel
universes. Choice selects a representative only for arguments in the domain.
A proposition-indexed union extends those representatives to a total family. -/
namespace DaoliUCIC.ClassicalConsistency

open AczelV AczelConsistency AczelBoundedUniverses

universe u

private def guardedSet (P : Prop) (f : P → AczelV.{u}) : AczelV.{u} :=
  .mk ((p : ULift.{u} (PLift P)) × (f p.down.down).Index)
    (fun i => (f i.1.down.down).child i.2)

private theorem guardedSet_equiv {P : Prop} (f : P → AczelV.{u}) (p : P) :
    guardedSet P f ≈v f p := by
  apply ext.mp
  intro z
  constructor
  · intro ⟨⟨_, i⟩, hi⟩
    exact mem_iff.mpr ⟨i, hi⟩
  · intro hz
    obtain ⟨i, hi⟩ := mem_iff.mp hz
    exact ⟨⟨⟨⟨p⟩⟩, i⟩, hi⟩

/-- Lower the ambient family on its lifted domain. Outside the domain the
guarded union has no children. Its construction needs no decidability test. -/
private theorem represent_family {A : AczelV.{u}}
    {C : AczelV.{u+1} → AczelV.{u+1}} (hc : FamilyExt (liftV A) C)
    (small : ∀ a, a ∈v A → ∃ b, liftV b ≈v C (liftV a)) :
    ∃ B : AczelV.{u} → AczelV.{u}, FamilyExt A B ∧
      ∀ a, a ∈v A → liftV (B a) ≈v C (liftV a) := by
  let pick := fun a ha => Classical.choose (small a ha)
  let B := fun a => guardedSet (a ∈v A) (pick a)
  have agree : ∀ a, a ∈v A → liftV (B a) ≈v C (liftV a) := fun a ha =>
    equiv_trans (liftV_equiv_iff.mpr (guardedSet_equiv (pick a) ha))
      (Classical.choose_spec (small a ha))
  refine ⟨B, ?_, agree⟩
  intro x y hx hy he
  exact liftV_equiv_iff.mp (equiv_trans (agree x hx) (equiv_trans
    (hc _ _ (liftV_mem_iff.mpr hx) (liftV_mem_iff.mpr hy) (liftV_equiv_iff.mpr he))
    (equiv_symm (agree y hy))))

private theorem lower_domain {A : AczelV.{u}} {D : AczelV.{u+1}}
    {C : AczelV.{u+1} → AczelV.{u+1}} (hd : liftV A ≈v D) (hc : FamilyExt D C) :
    FamilyExt (liftV A) C := fun x y hx hy he =>
  hc x y ((mem_congr_right hd).mp hx) ((mem_congr_right hd).mp hy) he

theorem piClosed_typeU : PiClosed (typeU : AczelV.{u+1}) := by
  intro D C hD hc small
  obtain ⟨A, hA⟩ := mem_typeU_iff.mp hD
  have hd := equiv_symm hA
  obtain ⟨B, hb, agree⟩ := represent_family (lower_domain hd hc) (by
    intro a ha
    obtain ⟨b, he⟩ := mem_typeU_iff.mp
      (small (liftV a) ((mem_congr_right hd).mp (liftV_mem_iff.mpr ha)))
    exact ⟨b, equiv_symm he⟩)
  exact pi_mem_typeU_of_representation hd hb hc agree

theorem piClosed_liftV {U : AczelV.{u}} (closed : PiClosed U) : PiClosed (liftV U) := by
  intro D C hD hc small
  obtain ⟨A, hu, hA⟩ := mem_liftV_iff.mp hD
  have hd := equiv_symm hA
  have extC := lower_domain hd hc
  have hsmall := fun a (ha : a ∈v A) =>
    small (liftV a) ((mem_congr_right hd).mp (liftV_mem_iff.mpr ha))
  obtain ⟨B, hb, agree⟩ := represent_family extC (by
    intro a ha
    obtain ⟨b, _, he⟩ := mem_liftV_iff.mp (hsmall a ha)
    exact ⟨b, equiv_symm he⟩)
  have inner := closed A B hu hb (fun a ha =>
    liftV_mem_iff.mp ((mem_congr_left (agree a ha)).mpr (hsmall a ha)))
  have he := equiv_trans (liftV_piSet hb extC agree)
    (piSet_congr extC hc hd (fun x _ => equiv_refl (C x)))
  exact (mem_congr_left he).mp (liftV_mem_iff.mpr inner)

theorem piClosed_sort1 : PiClosed sort1 := piClosed_liftV (piClosed_liftV piClosed_typeU)

theorem piClosed_sort2 : PiClosed sort2 := piClosed_liftV piClosed_typeU

theorem piClosed_sort3 : PiClosed sort3 := piClosed_typeU

theorem boundedTower_classical : Plane1Closure.BoundedTower :=
  ⟨piClosed_sort1, piClosed_sort2, piClosed_sort3⟩

theorem unconditional_castTerm_aczel_sound :
    ∀ ρ, Cast.term.erase = VerifiedEnv.UniverseTransport.castTerm ∧
      Cast.ty.erase = VerifiedEnv.UniverseTransport.castTy ∧
      Denotes (eval Cast.fragment ρ Cast.term) Cast.value ∧
      Denotes (eval Cast.fragment ρ Cast.ty) Cast.typeValue ∧ Cast.value ∈v Cast.typeValue :=
  Cast.castTerm_aczel_sound

theorem topProduct_valid (M : Interpretation) :
    ∀ A f, A ∈v sort3 → f ∈v piSet A (fun _ => sort3) →
      SemValid M (TopProduct.assignment A f) TopProduct.term sort3 :=
  (TopProduct.validity_iff_piClosed M sort3).mpr piClosed_sort3

theorem unconditional_checkClosedTermBounded_consistent (fuel : Nat) (e : Term) (bound : TaintEffect) :
    checkClosedTermBounded 2 fuel VerifiedEnv.standard e (.const 0 [] []) bound = false :=
  TaggedSoundness.CheckerValidity.rejects_empty 2 fuel e bound

end DaoliUCIC.ClassicalConsistency
