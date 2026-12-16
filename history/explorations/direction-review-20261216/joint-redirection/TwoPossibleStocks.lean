import CommonPrecursor

/-! What can a participant guarantee in both deliveries, without
knowing which one arrived? A missed attempt may reveal a difference.
That attempt also uses up part of the available time. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
    {s t u goal : State G} {x y z : G} {n m : ℕ}

def serves (s t goal : State G) (n : ℕ) :=
  ∃ tree : Plan G, goal ⊆ finish s n tree ∧ goal ⊆ finish t n tree

theorem servesComm : serves s t goal n ↔ serves t s goal n := by
  unfold serves
  exact exists_congr fun _ => and_comm

theorem stay (s : State G) (n : ℕ) : within s s n :=
  ⟨[],Nat.zero_le _,Subset.rfl⟩

theorem grow (h : within s goal n) : within s (s ∪ goal) n := by
  obtain ⟨L,b,g⟩ := h
  obtain ⟨M,_,len,e⟩ := harvest (Subset.refl s) L
  refine ⟨M,len.trans b,?_⟩
  rw [e]
  exact union_subset_union (Subset.refl _) (g.trans (endSub ..))

theorem thenMake (a : within s t n) (b : within t goal m) :
    within s goal (n+m) := by
  obtain ⟨L,len,haveT⟩ := a
  obtain ⟨M,bound,yes⟩ := more haveT b
  exact ⟨L ++ M,by rw [List.length_append];omega,by rw [Composite.append];exact yes⟩

theorem produce (on : enabled s x y) : within s (insert (x*y) s) 1 := by
  by_cases present : x*y ∈ s
  · rw [insert_eq_of_mem present]
    exact stay ..
  exact ⟨[(x,y)],le_rfl,by rw [run,run,inserted on present]⟩

theorem inOne (h : canMake s z) : within s (insert z s) 1 := by
  obtain ⟨x,here,y,there,diff,rfl⟩ := h
  exact produce ⟨here,there,diff⟩

theorem onlyProduct (t : State G) (x y : G) : step t x y ⊆ insert (x*y) t := by
  intro u h
  by_cases e : u = x*y
  · exact mem_insert.mpr (.inl e)
  exact mem_insert_of_mem ((notChanged t e).mp h)

theorem stillOne (h : within s t 1) (x y : G) :
    within (insert (x*y) s) (step t x y) 1 := by
  obtain ⟨L,b,yes⟩ := grow (more (subset_insert (x*y) s) h)
  refine ⟨L,b,(onlyProduct t x y).trans (Subset.trans ?_ yes)⟩
  exact insert_subset (mem_union.mpr (.inl (mem_insert_self ..))) subset_union_right

/-- Neither alternative takes more than one production from s,
and their common part is already in s. An adaptive protocol cannot
guarantee a new positive result any earlier than s could. Before
the first miss we can follow all shared hits. At a miss we can
afford to make the entire stock of the side that missed. -/
theorem noHeadStart (both : t ∩ u ⊆ s) (left : within s t 1) (right : within s u 1)
    (ok : serves t u goal n) : within s goal n := by
  obtain ⟨tree,l,r⟩ := ok
  induction n generalizing s t u tree with
  | zero => exact ⟨[],le_rfl,fun _ h => both (mem_inter.mpr ⟨l h,r h⟩)⟩
  | succ n ih =>
    cases tree with
    | stop => exact ⟨[],Nat.zero_le _,fun _ h => both (mem_inter.mpr ⟨l h,r h⟩)⟩
    | ask x y yes no =>
      rw [finish,path,run] at l r
      rw [Nat.add_comm]
      by_cases a : enabled t x y
      · rw [if_pos a] at l
        by_cases b : enabled u x y
        · rw [if_pos b] at r
          have on : enabled s x y := ⟨both (mem_inter.mpr ⟨a.1,b.1⟩),
            both (mem_inter.mpr ⟨a.2.1,b.2.1⟩),a.2.2⟩
          have sub : step t x y ∩ step u x y ⊆ insert (x*y) s := by
            intro z hz
            by_cases same : z = x*y
            · exact mem_insert.mpr (.inl same)
            obtain ⟨lt,rt⟩ := mem_inter.mp hz
            exact mem_insert_of_mem (both (mem_inter.mpr ⟨(notChanged _ same).mp lt,
              (notChanged _ same).mp rt⟩))
          exact thenMake (produce on)
            (ih sub (stillOne left x y) (stillOne right x y) yes l r)
        rw [if_neg b,step,if_neg b] at r
        exact thenMake right ⟨_,size ..,r⟩
      rw [if_neg a,step,if_neg a] at l
      exact thenMake left ⟨_,size ..,l⟩

end JointDecision.Attempts.Futures
