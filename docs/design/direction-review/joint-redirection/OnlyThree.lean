import FixedChanges

/-! With three attempts to put both alternatives in place,
one of the two required products must be obtainable already
by a contact enabled in exactly the history that needs it. -/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
    {s t : State G} {a b x y : G} {L : Script G}

def separates (s t : State G) (z : G) :=
  ∃ x y, enabled s x y ∧ ¬enabled t x y ∧ x*y = z

theorem oneChance (miss : b ∉ s) (there : b ∈ t)
    (hit : x*y = b) (out : b ∉ products L)
    (l : b ∈ run s ((x,y)::L)) (r : b ∈ run t ((x,y)::L)) :
    enabled s x y ∧ ¬enabled t x y := by
  rw [run,unchangedElsewhere _ out] at l r
  constructor
  · by_contra h
    rw [step,if_neg h] at l
    exact miss l
  intro h
  rw [step,if_pos h,hit,target] at r
  exact r there

theorem notChanged (s : State G) (ne : a ≠ x*y) :
    a ∈ step s x y ↔ a ∈ s := by
  rw [step]
  split
  · exact other _ ne
  rfl

omit [DecidableEq G] in
theorem enabledMore (h : s ⊆ t) (e : enabled s x y) : enabled t x y :=
  ⟨h e.1,h e.2.1,e.2.2⟩

/-- If the first call targeted something else and the second
added b on the left, the right must still have something extra
to complete a on the right alone. Thus the first call cannot
have made the call adding b newly exclusive on the left. -/
theorem pastFirst (c d : Call G) (ne : b ≠ a)
    (ha : a ∉ t) (hb : b ∉ s) (tb : b ∈ t) (sa : a ∈ s)
    (agree : ∀ z, z ≠ a → z ≠ b → (z ∈ s ↔ z ∈ t))
    (one : a ≠ x*y) (two : b ≠ x*y)
    (second : c.1*c.2 = b) (third : d.1*d.2 = a)
    (left : {a,b} ⊆ run s [(x,y),c,d]) (right : {a,b} ⊆ run t [(x,y),c,d]) :
    separates s t b := by
  let u := step s x y
  let v := step t x y
  have mu : b ∉ u := mt (notChanged _ two).mp hb
  have mv : b ∈ v := (notChanged _ two).mpr tb
  have na : a ∉ v := mt (notChanged _ one).mp ha
  have ma : a ∈ u := (notChanged _ one).mpr sa
  have only : enabled u c.1 c.2 ∧ ¬enabled v c.1 c.2 :=
    oneChance (L := [d]) mu mv second (by simp [products,third,ne])
      (left (by simp)) (right (by simp))
  have first : step u c.1 c.2 = insert b u := by
    rw [step,if_pos only.1,second,Composite.flip,if_neg mu]
  have otherSide : step v c.1 c.2 = v := if_neg only.2
  have later : enabled v d.1 d.2 ∧ ¬enabled (insert b u) d.1 d.2 := by
    apply oneChance (L := []) na (mem_insert_of_mem ma) third (by simp [products])
    · rw [← otherSide]
      exact right (by simp)
    rw [← first]
    exact left (by simp)
  have more : ¬v ⊆ insert b u := fun h => later.2 (enabledMore h later.1)
  obtain ⟨z,hz,out⟩ := not_subset.mp more
  have za : z ≠ a := fun h => na (h ▸ hz)
  have zb : z ≠ b := fun h => out (h.symm ▸ mem_insert_self ..)
  have lacks : z ∉ u := fun h => out (mem_insert_of_mem h)
  have eq : z = x*y := by
    by_contra h
    exact lacks ((notChanged s h).mpr ((agree z za zb).mpr ((notChanged t h).mp hz)))
  have sub : u ⊆ s := by
    intro r hr
    exact (notChanged s (show r ≠ x*y from fun h => lacks ((h.trans eq.symm) ▸ hr))).mp hr
  have sup : t ⊆ v := by
    intro r hr
    by_cases h : r = x*y
    · exact (eq.trans h.symm) ▸ hz
    exact (notChanged t h).mpr hr
  exact ⟨_,_,enabledMore sub only.1,fun h => only.2 (enabledMore sup h),second⟩


/-- No hypotheses about the extra products allowed at the end. -/
theorem atThree (ne : a ≠ b)
    (ha : a ∉ t) (hb : b ∉ s) (tb : b ∈ t) (sa : a ∈ s)
    (agree : ∀ z, z ≠ a → z ≠ b → (z ∈ s ↔ z ∈ t))
    (left : {a,b} ⊆ run s L) (right : {a,b} ⊆ run t L)
    (len : L.length ≤ 3) : separates s t b ∨ separates t s a := by
  have low := coveredPair a b ne sa ha hb agree left right
  obtain ⟨x,y,c,d,rfl⟩ : ∃ x y c d, L = [(x,y),c,d] := by
    match L with
    | [] | [_] | [_,_] => simp at low
    | [(x,y),c,d] => exact ⟨_,_,_,_,rfl⟩
    | _::_::_::_::_ => simp at len
  have one : a ∈ products [(x,y),c,d] := needed ha (right (by simp))
  have two : b ∈ products [(x,y),c,d] := needed hb (left (by simp))
  obtain ⟨w,aux,out,_⟩ := changesElsewhere (show s ≠ t from fun e => ha (e ▸ sa)) (by
    intro z h;simp at h;exact agree z h.1 h.2) left right
  simp only [products,List.map_cons,List.map_nil,List.mem_toFinset,List.mem_cons,
    List.not_mem_nil,or_false,mem_insert,mem_singleton] at one two aux out
  by_cases p : b = x*y
  · have h := oneChance (L := [c,d]) hb tb p.symm
      (by simp only [products,List.map_cons,List.map_nil,List.mem_toFinset,List.mem_cons,
        List.not_mem_nil,or_false];grind)
      (left (by simp)) (right (by simp))
    exact .inl ⟨_,_,h.1,h.2,p.symm⟩
  by_cases q : a = x*y
  · have h := oneChance (L := [c,d]) ha sa q.symm
      (by simp only [products,List.map_cons,List.map_nil,List.mem_toFinset,List.mem_cons,
        List.not_mem_nil,or_false];grind)
      (right (by simp)) (left (by simp))
    exact .inr ⟨_,_,h.1,h.2,q.symm⟩
  by_cases u : c.1*c.2 = b
  · have v : d.1*d.2 = a := by grind
    exact .inl (pastFirst c d ne.symm ha hb tb sa agree q p u v left right)
  have r : c.1*c.2 = a := by grind
  have v : d.1*d.2 = b := by grind
  rw [show ({a,b} : Finset G) = {b,a} by ext; simp [or_comm]] at left right
  exact .inr (pastFirst c d ne hb ha sa tb (fun z i j => (agree z j i).symm)
    p q r v right left)

end JointDecision.Attempts
