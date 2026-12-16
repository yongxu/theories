import CommonTest

/-!
# What if the protocol only allows two options and one pick?

Decomposition preserves each recorded sign for arbitrary histories.
There can be many (even infinitely many) resulting records. The final
lemma describes the obligations of two linked binary records.
-/
set_option autoImplicit false
namespace BinaryEvidence

open ChoiceTests CommonTest EvidenceClosure
universe u v
variable {X : Type u} {T : Type v} {W : X → T → Prop}
  {H : Concern.History X} {x y : X}

def silent (x y : X) : Concern.Record X :=
  win (fun a => a = x ∨ a = y) (y := x) (.inl rfl)

def Binary (H : Concern.History X) :=
  ∀ o, H o → ∃ a b, o = silent a b ∨ o = pair a b

def split (H : Concern.History X) : Concern.History X :=
  fun o => ∃ a b, (yes H a b ∧ o = silent a b) ∨ (no H b a ∧ o = pair a b)

theorem binary (H : Concern.History X) : Binary (split H) := by
  rintro o ⟨a,b,h⟩
  exact ⟨a,b,h.imp And.right And.right⟩

theorem fromNo (n : no H y x) : yes H x y := by
  obtain ⟨i,ry,p⟩ := n
  exact ⟨i,p,i.val.rejectOffered ry⟩

theorem self (h : yes H x y) : yes H x x := by
  obtain ⟨i,p,_⟩ := h
  exact ⟨i,p,i.val.pickOffered p⟩

theorem positive (H : Concern.History X) : yes (split H) = yes H := by
  funext a b
  apply propext
  constructor
  · rintro ⟨⟨_,x,y,(⟨e,rfl⟩|⟨n,rfl⟩)⟩,px,m⟩
    · cases px
      rcases m with rfl | rfl
      · exact self e
      · exact e
    · cases px
      rcases m with rfl | rfl
      · exact self (fromNo n)
      · exact fromNo n
  · exact fun h => ⟨⟨_,a,b,.inl ⟨h,rfl⟩⟩,rfl,.inr rfl⟩

theorem negative (H : Concern.History X) : no (split H) = no H := by
  funext a b
  apply propext
  constructor
  · rintro ⟨⟨_,x,y,(⟨_,rfl⟩|⟨n,rfl⟩)⟩,r,p⟩
    · exact False.elim r
    · cases r
      cases p
      exact n
  · exact fun h => ⟨⟨_,b,a,.inr ⟨h,rfl⟩⟩,rfl,rfl⟩

theorem same : Raw W (split H) ↔ Raw W H := by
  rw [rawIff,rawIff,positive,negative]

theorem mixed : Accounts W (split H) ↔ Accounts W H :=
  same (W := Hits W)

theorem binaryIff : (∀ H, Binary H → Accounts W H → Raw W H) ↔
    ∀ g, (∃ a, Hits W a g) → (∃ b, ¬ Hits W b g) →
      ∃ t, ∀ z, W z t ↔ Hits W z g := by
  rw [← unionIff]
  exact ⟨fun h H fit => same.mp (h _ (binary H) (mixed.mpr fit)),fun h H _ => h H⟩

/-- First pick x against y and exclude y. Then pick z against x
while leaving x unclassified. -/
def linked (x y z : X) : Concern.History X :=
  fun r => r = pair x y ∨ r = silent z x

theorem linkedIff (x y z : X) :
    Raw W (linked x y z) ↔ ∃ t, W x t ∧ W z t ∧ ¬ W y t := by
  rw [rawIff]
  constructor
  · intro all
    obtain ⟨t,p,m,h⟩ := all y x ⟨⟨_,.inl rfl⟩,rfl,rfl⟩
    exact ⟨t,p,h z x ⟨⟨_,.inr rfl⟩,rfl,.inr rfl⟩ p,m⟩
  · rintro ⟨t,p,h,m⟩ a b ⟨⟨_,ho⟩,r,w⟩
    rcases ho with rfl | rfl
    · cases r
      cases w
      refine ⟨t,p,m,?_⟩
      rintro i j ⟨⟨_,eq⟩,u,_⟩ _
      rcases eq with rfl | rfl
      · cases u
        exact p
      · cases u
        exact h
    · exact False.elim r

#print axioms binary
#print axioms fromNo
#print axioms self
#print axioms positive
#print axioms negative
#print axioms same
#print axioms mixed
#print axioms binaryIff
#print axioms linkedIff

end BinaryEvidence
