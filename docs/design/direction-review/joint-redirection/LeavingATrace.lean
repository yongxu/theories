import JustOne

/-! The last contact of the exact correction was spent on
removing K. Omitting this contact keeps the desired items. -/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j n : ℕ} {L : Script G} {a : Plan G}

theorem beforeLast {s t : State G} {z : G} {c : Call G}
    (safe : retains s z s (c::L)) (endState : run s (c::L) = t) :
    retains s z t L.reverse ∧ run t L.reverse = step s c.1 c.2 := by
  obtain ⟨x,y⟩ := c
  rw [← endState,run]
  exact ⟨retainReverse safe.2,rewind ..⟩

variable (fr : d.Free)
include fr

theorem leaveK (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j)
    (enough : enoughLoose P i j n) :
    ∃ L : Script G, L.length ≤ n ∧ gently d P i j L L := by
  rcases enough with h|⟨h,g⟩
  · have good := fourSuffice fr mi mj ne
    let tail : Script G := [(d.mark j,extra d i j),(partner d i,d.mark j),(d.mark i,extra d i j)]
    have left := beforeLast (L := tail) (c := (partner d j,d.mark i)) good.2.2.1 good.1
    have right := beforeLast (L := tail) (c := (partner d j,d.mark i)) good.2.2.2 good.2.1
    refine ⟨tail.reverse,by rw [List.length_reverse];exact h,
      ⟨left.1,.inl (left.2.trans (fromOther fr P ne.symm))⟩,right.1,.inr ?_⟩
    rw [right.2,fromOne fr mi,symmetric d j i]
  have good := withGap fr mi mj ne g
  let tail : Script G := [across d j i,(d.mark i,extra d i j)]
  have left := beforeLast (L := tail) (c := (partner d i,d.mark j)) good.2.2.1 good.1
  have right := beforeLast (L := tail) (c := (partner d i,d.mark j)) good.2.2.2 good.2.1
  exact ⟨tail.reverse,by rw [List.length_reverse];exact h,
    ⟨left.1,.inr (left.2.trans (fromOne fr mj i))⟩,right.1,
    .inl (right.2.trans (fromOther fr P ne))⟩

theorem fixedLoose (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j) (n : ℕ) :
    ((∃ L : Script G, L.length ≤ n ∧ selected d P i j L L) ↔ enoughLoose P i j n) ∧
    ((∃ L : Script G, L.length ≤ n ∧ gently d P i j L L) ↔ enoughLoose P i j n) := by
  have need : ∀ L : Script G, L.length ≤ n → selected d P i j L L →
      enoughLoose P i j n := by
    intro l len ok
    by_cases big : 3 ≤ n
    · exact .inl big
    obtain ⟨two,g⟩ := shortLoose fr mj ne ok (by omega)
    exact .inr ⟨two.trans len,g⟩
  exact ⟨⟨fun ⟨_,len,ok⟩ => need _ len ok,fun h =>
    let ⟨l,b,e⟩ := leaveK fr mi mj ne h
    ⟨l,b,oneLeft fr ne e⟩⟩,⟨fun ⟨_,len,ok⟩ => need _ len (oneLeft fr ne ok),
    leaveK fr mi mj ne⟩⟩

/-- At two calls a branch that misses on the plain stock has
only one effective call with which to remove i. -/
theorem smallReply (mj : j ∈ P) (ne : i ≠ j)
    (ok : withReplies d P i j n a (selected d P i j)) :
    enoughLooseFeedback P i j n := by
  by_cases big : 3 ≤ n
  · exact .inl big
  let t := both d P i j
  let u := insert (extra d i j) t
  change selected d P i j (path u n a) (path t n a) at ok
  by_cases eq : path u n a = path t n a
  · rw [eq] at ok
    have len := size t n a
    obtain ⟨low,g⟩ := shortLoose fr mj ne ok (by omega)
    exact .inr ⟨low.trans len,.inr g⟩
  have two : n = 2 := by
    have h : ¬n ≤ 1 := fun h => eq (noEarlierFeedback _ h)
    omega
  subst n
  have miss : ¬Live t (path t 2 a) := fun live =>
    eq (firstSame (subset_insert _ _) a live).symm
  obtain ⟨l,b,same⟩ := waste miss
  have out : partner d i ∉ run t l := by rw [same];exact ok.2.2
  have prior : partner d i ∈ t := inBoth _ _ _ _ (mem_insert_self ..)
  have bound : l.length < 2 := b.trans_le (size ..)
  have toOne : run t l = leftWith d P j := by
    match l with
    | [] => exact (out prior).elim
    | [(x,y)] =>
      have hit : partner d i = x*y := by simpa [products] using gone prior out
      have on : enabled t x y := by
        by_contra no;rw [run,run,step,if_neg no] at out;exact out prior
      rw [run,run,step,if_pos on,← hit,Composite.flip,if_pos prior]
      unfold t
      rw [eitherOrder,both,erase_insert (missingPartner fr P ne.symm)]
    | _::_::_ => simp at bound;omega
  unfold t at toOne
  rw [eitherOrder] at toOne
  exact .inr ⟨le_rfl,(directRemoval fr ne.symm bound.le toOne).imp_right gap.symm⟩


theorem looseTime (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j) (n : ℕ) :
    ((∃ tree, withReplies d P i j n tree (selected d P i j)) ↔ enoughLooseFeedback P i j n) ∧
    ((∃ tree, withReplies d P i j n tree (gently d P i j)) ↔ enoughLooseFeedback P i j n) := by
  have make : enoughLooseFeedback P i j n →
      ∃ tree, withReplies d P i j n tree (gently d P i j) := by
    rintro (h|⟨h,g⟩)
    · obtain ⟨L,b,ok⟩ := leaveK fr mi mj ne (n := n) (.inl h)
      exact ⟨fixed L,by simp only [withReplies,fixedPath L _ n b];exact ok⟩
    obtain ⟨tree,ok⟩ := (laterTime fr mi mj ne n).2.mpr (.inr (.inr ⟨h,g⟩))
    exact ⟨tree,⟨ok.2.1,.inl ok.1.1⟩,ok.2.2,.inl ok.1.2⟩
  have weak {tree} (h : withReplies d P i j n tree (gently d P i j)) :
      withReplies d P i j n tree (selected d P i j) := oneLeft fr ne h
  exact ⟨⟨fun ⟨_,h⟩ => smallReply fr mj ne h,fun h =>
    let ⟨tree,ok⟩ := make h
    ⟨tree,weak ok⟩⟩,⟨fun ⟨_,h⟩ => smallReply fr mj ne (weak h),make⟩⟩

end JointDecision.Hidden
