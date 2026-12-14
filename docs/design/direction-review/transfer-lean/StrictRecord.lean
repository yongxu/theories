import CommonTest
import Control

/-!
# What does a strict two-way assay rule out?

Use the original recording convention: both alternatives were offered,
one was confirmed and the other explicitly excluded. A tied assay supplies
no such record. We can test arbitrary opportunities, not just identities.
-/
set_option autoImplicit false
namespace StrictRecord

open Concern.Reaction CommonTest ChoiceTests EvidenceClosure
universe u
variable {T : Type u} {W : Bool → T → Prop} {win : Bool → Prop}

def log (win : Bool → Prop) : Concern.History Bool :=
  fun r => ∃ b, win b ∧ r = strict b

def Coherent (win : Bool → Prop) := ¬ (win true ∧ win false)

theorem recorded {b : Bool} (m : win b) : no (log win) (!b) b :=
  ⟨⟨_,b,m,rfl⟩,show (!b) ≠ b by cases b <;> decide,rfl⟩

theorem raw : Raw W (log win) ↔ Coherent win ∧ ∀ b, win b → Apart W b (!b) := by
  rw [rawIff]
  constructor
  · intro all
    constructor
    · rintro ⟨p,q⟩
      obtain ⟨_,yes,n,close⟩ := all _ _ (recorded p)
      exact n (close false true ⟨⟨_,false,q,rfl⟩,rfl,trivial⟩ yes)
    · intro b h
      obtain ⟨t,p,n,_⟩ := all _ _ (recorded h)
      exact ⟨t,p,n⟩
  · rintro ⟨co,all⟩ y x ⟨⟨_,b,h,rfl⟩,r,c⟩
    have ny : y = !b := by
      have ne : y ≠ b := r
      cases y <;> cases b <;> simp_all
    have xb : x = b := c
    obtain ⟨t,p,n⟩ := all b h
    refine ⟨t,xb.symm ▸ p,ny.symm ▸ n,?_⟩
    rintro a _ ⟨⟨_,d,k,rfl⟩,pa,_⟩ _
    have same : d = b := by
      cases d <;> cases b <;> first | rfl | exact (co ⟨h,k⟩).elim | exact (co ⟨k,h⟩).elim
    exact (show a = b from (show a = d from pa).trans same).symm ▸ p

theorem accounts : Accounts W (log win) ↔
    Coherent win ∧ ∀ b, win b → Apart W b (!b) := by
  constructor
  · intro h
    obtain ⟨co,all⟩ := raw.mp (show Raw (Hits W) (log win) from h)
    refine ⟨co,fun b m => ?_⟩
    obtain ⟨g,⟨t,p,n⟩,miss⟩ := all b m
    exact ⟨t,p,fun q => miss ⟨t,q,n⟩⟩
  · exact fun h => expand (raw.mpr h)

theorem fits (d : Bool → T) : Concern.Fits d (log win) ↔
    Coherent win ∧ ∀ b, win b → d b ≠ d (!b) := by
  rw [ConcernTransfer.fits,← ChoiceTests.signsIff,accounts]
  constructor
  · rintro ⟨co,h⟩
    refine ⟨co,fun b m eq => ?_⟩
    obtain ⟨_,p,n⟩ := h b m
    exact n (eq.symm.trans p)
  · rintro ⟨co,h⟩
    exact ⟨co,fun b m => ⟨_,rfl,fun eq => h b m (Eq.symm eq)⟩⟩

theorem names : Concern.Fits id (log win) ↔ Coherent win :=
  (fits _).trans ⟨And.left,fun h => ⟨h,fun b _ => by cases b <;> decide⟩⟩

#print axioms recorded
#print axioms raw
#print axioms accounts
#print axioms fits
#print axioms names

end StrictRecord
