import BeyondTheirOwnActions

/-! In a directly read but hidden withdrawal, exactly the farther end sees the missing name before the event. The end that can report it may never have seen that name. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {m : State H} {f : Call H} {n : ℕ}

theorem oneByOne :
    x ∈ near s m ↔ ∃ i ∈ m, x ∈ near s {i} := by
  refine ⟨?_,fun ⟨i,g,b⟩ => nearMono (singleton_subset_iff.mpr g) s b⟩
  intro g
  simp only [near,names,view,mem_union,mem_inter,mem_biUnion,mem_filter,mem_singleton] at g ⊢
  rcases g with (((⟨a,b⟩|⟨j,⟨k,y⟩,r⟩)|⟨j,⟨k,y⟩,r⟩)|⟨j,⟨k,y⟩,r⟩)|⟨j,⟨k,y⟩,r⟩
  · exact ⟨x,a,.inl (.inl (.inl (.inl ⟨rfl,b⟩)))⟩
  · rcases y with a|a|a
    · exact ⟨_,a,.inl (.inl (.inl (.inr ⟨j,⟨k,.inl rfl⟩,r⟩)))⟩
    · exact ⟨_,a,.inl (.inl (.inl (.inr ⟨j,⟨k,.inr (.inl rfl)⟩,r⟩)))⟩
    · exact ⟨_,a,.inl (.inl (.inl (.inr ⟨j,⟨k,.inr (.inr rfl)⟩,r⟩)))⟩
  · rcases y with a|a
    · exact ⟨_,a,.inl (.inl (.inr ⟨j,⟨k,.inl rfl⟩,r⟩))⟩
    · exact ⟨_,a,.inl (.inl (.inr ⟨j,⟨k,.inr rfl⟩,r⟩))⟩
  · rcases y with a|a
    · exact ⟨_,a,.inl (.inr ⟨j,⟨k,.inl rfl⟩,r⟩)⟩
    · exact ⟨_,a,.inl (.inr ⟨j,⟨k,.inr rfl⟩,r⟩)⟩
  · rcases y with a|a
    · exact ⟨_,a,.inr ⟨j,⟨k,.inl rfl⟩,r⟩⟩
    · exact ⟨_,a,.inr ⟨j,⟨k,.inr rfl⟩,r⟩⟩

theorem fartherAlone (c : f ∈ causes s x) (live : x ∈ s.here)
    (far : x ∉ layer s e (n+1)) (hit : incidentTo (layer s e n) f) (v : Visible s f) :
    let separates (i j : H) := i ∈ layer s e n ∧ x ∉ near s {i} ∧
      j ∉ layer s e n ∧ x ∈ near s {j}
    separates f.1 f.2 ∨ separates f.2 f.1 := by
  have no (i : H) (a : i ∈ layer s e n) : x ∉ near s {i} :=
    fun b => far (oneByOne.mpr ⟨i,a,b⟩)
  obtain ⟨h,rfl⟩ := causeFacts c
  obtain ⟨i,a,b⟩ := oneByOne.mp (v h live)
  simp only [pair,mem_insert,mem_singleton] at a
  rcases a with rfl|rfl
  · have k := fun p => no _ p b
    exact .inr ⟨hit.resolve_left k,no _ (hit.resolve_left k),k,b⟩
  · have k := fun p => no _ p b
    exact .inl ⟨hit.resolve_right k,no _ (hit.resolve_right k),k,b⟩

end Composite.Ties.Returns
