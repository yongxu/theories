import OneMorePartner

/-! The two inputs run exactly the same list, without branching
on any feedback. The extra product is also the material for the
next contact. The original items are safe at every prefix. -/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j : ℕ} {L : Script G}

def leavesChoice (d : Two G) (P : Finset ℕ) (i j : ℕ) (L : Script G) :=
  let s := leftWith d P i
  let t := leftWith d P j
  let z := both d P i j
  run s L = insert (extra d i j) z ∧ run t L = z ∧
  retains s d.a s L ∧ retains t d.a t L

theorem covers (ok : leavesChoice d P i j L) : coversBoth d P i j L := by
  have bothIn : ({partner d i,partner d j} : State G) ⊆ both d P i j := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [both,leftWith]
  exact ⟨by rw [ok.1];exact bothIn.trans (subset_insert ..),by rw [ok.2.1];exact bothIn⟩

def shortList (d : Two G) (i j : ℕ) : Script G :=
  [(partner d i,d.mark j),across d j i,(d.mark i,extra d i j)]

def longList (d : Two G) (i j : ℕ) : Script G :=
  [(partner d j,d.mark i),(d.mark j,extra d i j),
   (partner d i,d.mark j),(d.mark i,extra d i j)]

variable (fr : d.Free)
include fr

theorem keepOne (P : Finset ℕ) (i j : ℕ) :
    let s := leftWith d P i
    let u := insert (extra d i j) s
    (s ⊆ u ∧ d.a ∉ u) ∧ (s ⊆ insert (extra d i j) (both d P i j) ∧
      d.a ∉ insert (extra d i j) (both d P i j)) := by
  intro s u
  exact ⟨⟨subset_insert ..,fun m => withoutA fr P i j
    (insert_subset_insert _ (inBoth d P i j) m)⟩,
    ⟨(inBoth ..).trans (subset_insert ..),withoutA fr P i j⟩⟩

theorem withGap (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j) (g : gap P i j) :
    leavesChoice d P i j (shortList d i j) := by
  let c := across d j i
  let u := insert (extra d i j) (leftWith d P i)
  have miss : partner d j ∉ u := by
    exact fun h => notAmong fr P i j (by
      have e := (mem_insert.mp h).resolve_right (missingPartner fr P ne)
      exact e ▸ show partner d j ∈ both d P i j from mem_insert_self ..)
  have inert : step u c.1 c.2 = u := by
    apply if_neg
    intro on
    unfold c across at on
    split at on
    · exact miss on.1
    exact miss on.2.1
  have other : step (leftWith d P j) c.1 c.2 = both d P i j :=
    (makeOther fr ne.symm g.symm).2.2.trans (eitherOrder ..)
  have safe := keepOne fr P i j
  have l : leftWith d P j ⊆ both d P i j := by rw [eitherOrder];exact inBoth ..
  change leavesChoice d P i j [(partner d i,d.mark j),(c.1,c.2),(d.mark i,extra d i j)]
  unfold u at inert
  simp only [leavesChoice,run,retains,fromOne fr mj,fromOther fr P ne,inert,other,
    useExtra fr mi ne,(noExtra fr P i j).1]
  exact ⟨trivial,trivial,⟨⟨Subset.refl _,absent fr _ _⟩,safe.1,safe.1,safe.2⟩,
    ⟨Subset.refl _,absent fr _ _⟩,⟨Subset.refl _,absent fr _ _⟩,
    ⟨l,stillAbsent fr _ _ _⟩,⟨l,stillAbsent fr _ _ _⟩⟩


/-- Even without any direct contact, the same K can change
sides. Whoever just acquired both partners no longer has K. -/
theorem fourSuffice (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j) :
    leavesChoice d P i j (longList d i j) := by
  have add := fromOne fr mi j
  have change := useExtra fr mj ne.symm
  have off := (noExtra fr P j i).2
  have safe := keepOne fr P j i
  rw [symmetric] at add off
  rw [symmetric,eitherOrder] at change safe
  have origI := And.intro (Subset.refl (leftWith d P i)) (absent fr P i)
  have origJ := And.intro (Subset.refl (leftWith d P j)) (absent fr P j)
  have final : leftWith d P j ⊆ both d P i j := by rw [eitherOrder];exact inBoth ..
  have bothJ := And.intro final (stillAbsent fr P i j)
  simp only [leavesChoice,longList,run,retains,fromOther fr P ne.symm,off,
    fromOne fr mj,useExtra fr mi ne,add,change,consume fr mj,(noExtra fr P i j).1]
  have hold := keepOne fr P i j
  exact ⟨trivial,trivial,⟨origI,origI,origI,hold.1,hold.2⟩,origJ,safe.1,safe.2,bothJ,bothJ⟩

theorem fixedTime (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j) (n : ℕ) :
    ((∃ L : Script G, L.length ≤ n ∧ coversBoth d P i j L) ↔ enoughFixed P i j n) ∧
    ((∃ L : Script G, L.length ≤ n ∧ leavesChoice d P i j L) ↔ enoughFixed P i j n) := by
  have need : ∀ L, List.length L ≤ n → coversBoth d P i j L → enoughFixed P i j n := by
    intro L len ok
    rcases minimumFixed fr ne ok with h | ⟨h,g⟩
    · exact .inl (h.trans len)
    exact .inr ⟨h.trans len,g⟩
  have make : enoughFixed P i j n → ∃ L, List.length L ≤ n ∧ leavesChoice d P i j L := by
    rintro (h|⟨h,g⟩)
    · exact ⟨longList d i j,h,fourSuffice fr mi mj ne⟩
    exact ⟨shortList d i j,h,withGap fr mi mj ne g⟩
  refine ⟨⟨fun ⟨L,b,h⟩ => need L b h,fun h => ?_⟩,
    ⟨fun ⟨L,b,h⟩ => need L b (covers h),make⟩⟩
  obtain ⟨L,b,y⟩ := make h
  exact ⟨_,b,covers y⟩

end JointDecision.Hidden
