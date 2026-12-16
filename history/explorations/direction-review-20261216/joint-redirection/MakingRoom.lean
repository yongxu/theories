import FirstSeparation

/-! Try one pair whose success both changes the stock and
identifies the branch. No extra identifying test before the
attempt. An unavailable pair can be named and costs a slot. -/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j n : ℕ}

theorem chooseAfter {s t z : State G} {x y a : G} {L M : Script G}
    (yes : enabled s x y) (no : ¬enabled t x y) (l : L.length ≤ n) (m : M.length ≤ n)
    (first : away a s ((x,y)::L) ∧ run s ((x,y)::L) = z)
    (second : away a t M ∧ run t M = z) :
    let tree := Plan.ask x y (fixed L) (fixed M)
    sameEnd s t z (n+1) tree ∧ away a s (path s (n+1) tree) ∧ away a t (path t (n+1) tree) := by
  dsimp only [sameEnd]
  rw [path,path,if_pos yes,if_neg no,fixedPath _ _ _ l,fixedPath _ _ _ m]
  have e : step t x y = t := if_neg no
  have a0 : a ∉ t := by
    have h := second.1
    match M with
    | [] => exact h
    | (_,_)::_ => exact h.1
  exact ⟨⟨first.2,by rw [run,e];exact second.2⟩,first.1,
    ⟨a0,by rw [e];exact second.1⟩⟩

variable (fr : d.Free)
include fr

theorem makeOther (ne : i ≠ j) (g : gap P i j) :
    let c := across d i j
    let s := leftWith d P i
    enabled s c.1 c.2 ∧ ¬enabled (leftWith d P j) c.1 c.2 ∧
      step s c.1 c.2 = both d P i j := by
  intro c s
  have h : enabled s c.1 c.2 ∧ c.1*c.2 = partner d j :=
    alongGap fr g (mem_insert_self ..) (fun _ m => mem_insert_of_mem (availableMark fr m))
  refine ⟨h.1,?_,?_⟩
  · intro ok
    unfold c across at ok
    split at ok
    · exact missingPartner fr P (Ne.symm ne) ok.1
    exact missingPartner fr P (Ne.symm ne) ok.2.1
  rw [step,if_pos h.1,h.2,Composite.flip,if_neg (missingPartner fr P ne)]
  rfl

theorem firstUseful (ne : i ≠ j) (g : gap P i j) (len : 2 ≤ n) :
    ∃ a, withoutReturn d P i j n a := by
  obtain _|n := n
  · omega
  let c := across d i j
  let v := across d j i
  obtain ⟨on,off,eq⟩ := makeOther fr ne g
  have second := (makeOther fr (Ne.symm ne) g.symm).2.2
  change step _ v.1 v.2 = _ at second
  rw [eitherOrder] at second
  refine ⟨_,chooseAfter (x := c.1) (y := c.2) (L := []) (M := [(v.1,v.2)])
    on off (Nat.zero_le _) (show 1 ≤ n by omega) ?_ ?_⟩
  · exact ⟨⟨absent fr _ _,by rw [away,eq];exact stillAbsent fr _ _ _⟩,eq⟩
  exact ⟨⟨absent fr _ _,by rw [away,second];exact stillAbsent fr _ _ _⟩,second⟩

theorem useTemporary (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j)
    (len : 3 ≤ n) (budget : 4 ≤ n ∨ i+1 ∈ P) :
    ∃ a, withoutReturn d P i j n a := by
  obtain _|n := n
  · omega
  let s := leftWith d P i
  let t := leftWith d P j
  have first := withoutFirst fr mi mj ne
  let L := [(d.mark i,partner d (i+(j+2))),(partner d i,d.mark j)]
  have off : ¬enabled t (partner d i) (d.mark j) :=
    fun h => missingPartner fr P (Ne.symm ne) h.1
  have fits : 3 ≤ n ∨ 1 ≤ n ∧ (i+1 ∈ P ∨ gap P j i) := by
    rcases budget with h|h
    · exact .inl (by omega)
    exact .inr ⟨by omega,.inl h⟩
  obtain ⟨M,small,_,awayM,eq⟩ := (oneOrThree fr mj mi (Ne.symm ne) n).2.mpr fits
  rw [eitherOrder] at eq
  exact ⟨_,chooseAfter (s := s) (t := t) (L := L) first.1.1 off (show 2 ≤ n by omega)
    small first.2 ⟨awayM,eq⟩⟩

theorem exactTime (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j) (n : ℕ) :
    ((∃ a, meets d P i j n a) ↔ enough P i j n) ∧
    ((∃ a, withoutReturn d P i j n a) ↔ enough P i j n) := by
  have need : (∃ a, meets d P i j n a) → enough P i j n :=
    fun ⟨_,ok⟩ => necessaryTime fr ne ok
  have build : enough P i j n → ∃ a, withoutReturn d P i j n a := by
    rintro (h|⟨l,h|h⟩|⟨l,g⟩)
    · exact useTemporary fr mi mj ne (by omega) (.inl h)
    · exact useTemporary fr mi mj ne l (.inr h)
    · obtain ⟨a,yes⟩ := useTemporary fr mj mi (Ne.symm ne) l (.inr h)
      exact ⟨a,yes.symm⟩
    exact firstUseful fr ne g l
  exact ⟨⟨need,fun h => (build h).imp fun _ p => p.1⟩,
    ⟨fun h => need (h.imp fun _ p => p.1),build⟩⟩

end JointDecision.Hidden
