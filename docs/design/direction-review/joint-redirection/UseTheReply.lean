import UnequalTime

/-! Let the recovered difference take part in the next contact.
The same pair withdraws the unwanted partner and tells the later
participant which call can finish the job. -/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j n : ℕ} {tree : Plan G}

def leavesOnly (a : G) (s z : State G) (n : ℕ) (tree : Plan G) :=
  finish s n tree = z ∧ retains z a s (path s n tree)

variable (fr : d.Free)
include fr

/-- The miss branch can aim at any result one call away from
the plain delivery, including the same result as the hit branch. -/
theorem twoOffers (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j)
    {z : State G} {x y : G} (h : step z x y = both d P i j)
    (sub : z ⊆ both d P i j) (m : ℕ) :
    let t := both d P i j
    ∃ tree, leavesOnly d.a (insert (extra d i j) t) (leftWith d P i) (m+2) tree ∧
      leavesOnly d.a t z (m+2) tree := by
  let k := extra d i j
  let t := both d P i j
  let u := insert k t
  let ask := Plan.ask (d.mark i) k (fixed [(partner d i,d.mark j)]) (fixed [(x,y)])
  have on : enabled u (d.mark i) k :=
    ⟨mem_insert_of_mem (inBoth _ _ _ _ (mem_insert_of_mem (availableMark fr mi))),
      mem_insert_self ..,(clashMark fr _ _).symm⟩
  have off : ¬enabled t (d.mark i) k := fun e => notAmong fr P i j e.2.1
  have l : path u (m+2) ask = [(d.mark i,k),(partner d i,d.mark j)] := by
    unfold ask
    rw [path,if_pos on,fixedPath _ _ _ (by simp)]
  have r : path t (m+2) ask = [(d.mark i,k),(x,y)] := by
    unfold ask
    rw [path,if_neg off,fixedPath _ _ _ (by simp)]
  have back : step (insert k (leftWith d P i)) (partner d i) (d.mark j) =
      leftWith d P i := by
    unfold k
    rw [← fromOne fr mj i,Composite.undo]
  have away : step t x y = z := by unfold t;rw [← h,Composite.undo]
  have keep : d.a ∉ z := fun e => stillAbsent fr P i j (sub e)
  have p := keepOne fr P i j
  have safe := And.intro sub (stillAbsent fr P i j)
  refine ⟨ask,?_⟩
  change leavesOnly d.a u (leftWith d P i) (m+2) ask ∧ leavesOnly d.a t z (m+2) ask
  have first : step u (d.mark i) k = insert k (leftWith d P i) := (nowOpen fr mi ne).1
  have missed : step t (d.mark i) k = t := (nowOpen fr mi ne).2
  simp only [leavesOnly,finish,l,r,run,retains,first,missed,back,away]
  exact ⟨⟨trivial,p.2,p.1,Subset.refl _,absent fr _ _⟩,
    trivial,safe,safe,Subset.refl _,keep⟩

theorem twoReplies (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j)
    (direct : i+1 ∈ P ∨ gap P i j) (m : ℕ) :
    ∃ tree, keeps d P i j (m+2) tree := by
  obtain ⟨x,y,h⟩ := (firstStep fr ne.symm).mpr (direct.imp_right gap.symm)
  change step (leftWith d P j) x y = both d P j i at h
  rw [eitherOrder] at h
  have sub : leftWith d P j ⊆ both d P i j := by rw [eitherOrder];exact inBoth ..
  obtain ⟨tree,l,r⟩ := twoOffers fr mi mj ne h sub m
  exact ⟨tree,⟨l.1,r.1⟩,l.2,r.2⟩

/-- One unconditional contact interchanges the two deliveries.
It changes neither partner, yet reverses which continuation to use. -/
theorem exchange (mj : j ∈ P) (ok : keeps d P j i n tree) :
    keeps d P i j (n+1) (.ask (partner d i) (d.mark j) tree tree) := by
  have one := consume fr mj i
  have two : step (both d P i j) (partner d i) (d.mark j) =
      insert (extra d i j) (both d P i j) := by
    exact (congrArg (fun s => step s (partner d i) (d.mark j)) one.symm).trans (Composite.undo ..)
  simp only [keeps,chooses,finish,symmetric d j i,eitherOrder d P j i] at ok
  have sub : leftWith d P j ⊆ both d P i j := by rw [eitherOrder];exact inBoth ..
  simp only [keeps,chooses,finish,path,ite_self,retains,run,one,two]
  exact ⟨⟨ok.1.2,ok.1.1⟩,⟨(keepOne fr P i j).2,ok.2.2⟩,⟨sub,stillAbsent fr _ _ _⟩,ok.2.1⟩


theorem laterTime (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j) (n : ℕ) :
    ((∃ tree, chooses d P i j n tree) ↔ enoughLater P i j n) ∧
    ((∃ tree, keeps d P i j n tree) ↔ enoughLater P i j n) := by
  have sufficient : enoughLater P i j n → ∃ tree, keeps d P i j n tree := by
    rintro (h|⟨h,e⟩|⟨h,e⟩)
    · obtain ⟨L,b,x,y,p,q⟩ := (eitherWay fr mi mj ne n).1.mpr (.inl h)
      refine ⟨fixed L,?_⟩
      simp only [keeps,chooses,finish,fixedPath L _ n b]
      exact ⟨⟨x,y⟩,p,q⟩
    · obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
      obtain ⟨t,works⟩ := twoReplies fr mj mi ne.symm (.inl e) m
      exact ⟨_,exchange fr mj works⟩
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    exact twoReplies fr mi mj ne e m
  exact ⟨⟨fun ⟨_,ok⟩ => price fr ne ok,fun e =>
    let ⟨t,ok⟩ := sufficient e
    ⟨t,ok.1⟩⟩,⟨fun ⟨_,ok⟩ => price fr ne ok.1,sufficient⟩⟩

/-- Powers two and three. Both were made available. K is
delivered on the first history. With only two slots remaining,
one later decision can be implemented and the other cannot. -/
theorem oneTick :
    leavesChoice d {0,1} 0 1 (longList d 0 1) ∧
    (∃ tree, keeps d {0,1} 0 1 2 tree) ∧
    (¬∃ tree, chooses d {0,1} 1 0 2 tree) ∧
    (∃ tree, keeps d {0,1} 1 0 3 tree) := by
  have low : 0 ∈ ({0,1} : Finset ℕ) := by decide
  have high : 1 ∈ ({0,1} : Finset ℕ) := by decide
  have ne : (0 : ℕ) ≠ 1 := by decide
  refine ⟨fourSuffice fr low high ne,(laterTime fr low high ne 2).2.mpr ?_,
    mt (laterTime fr high low ne.symm 2).1.mp ?_,(laterTime fr high low ne.symm 3).2.mpr ?_⟩
  · exact .inr (.inr ⟨le_rfl,.inl high⟩)
  · have h : ¬gap {0,1} 1 0 := by rintro ⟨k,_,e⟩;omega
    simp [enoughLater,h]
  exact .inr (.inl ⟨le_rfl,high⟩)

end JointDecision.Hidden
