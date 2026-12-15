import EightRequests

/-! The last required pair now determines the only possible
direction. Nothing here chooses a direction for the participants. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
variable {s t : State M}

theorem passesBothWays {C : State M} {z : M} (out : z ∉ C)
    (pair : (s = C ∧ t = insert z C) ∨ (s = insert z C ∧ t = C))
    {j : Fin 8} (h : serves s t (eight j) 2) : passes C z j := by
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact passOfUse out h
  exact passOfUse out (servesComm.mp h)

theorem earlierFollows (i : Bool) (h : builds s t) (fast : short s t)
    (six : firstSix s t) (last : serves s t (eight (lastIndex i)) 2) :
    retainsUpTo stock s t 1 := by
  obtain ⟨ls,rs⟩ := forcedBase h six fast
  have sub := subset_inter ls rs
  have a : sr 6 ∈ stock := by decide
  have b : sr 4 ∈ stock := by decide
  have ne : (sr 6 : M) ≠ sr 4 := by decide
  have pick := forcedCommon (ls a) (ls b) (rs a) (rs b) ne h.linked fast
  obtain ⟨z,out,_,ua,ub,pos⟩ := eitherShape (sub a) (sub b) ne
    inter_subset_left inter_subset_right pick
  have no : ¬canMake stock z := by
    intro made
    have small : s ∩ t = stock ∨
        ∃ w, w ∉ stock ∧ s ∩ t = insert w stock ∧ canMake stock w := by
      obtain ⟨p,x,y⟩ := h
      rcases pos with ⟨u,v⟩|⟨u,v⟩
      · exact plusOne a sub out ⟨_,b,p,y.trans v⟩ (x.trans u)
      exact plusOne b sub out ⟨_,a,p,x.trans u⟩ (y.trans v)
    have shape : ∃ w ∈ expanded, s ∩ t = insert w stock := by
      rcases small with e|⟨w,_,e,c⟩
      · exact ⟨_,(inRound stock _).mpr (.inl a),e.trans (insert_eq_of_mem a).symm⟩
      exact ⟨w,(inRound stock _).mpr (.inr c),e⟩
    obtain ⟨w,hw,eq⟩ := shape
    have pass : ∀ {j}, serves s t (eight j) 2 → passes (s ∩ t) z j :=
      fun h' => passesBothWays out pos h'
    have keeps : survivesSix (s ∩ t) z :=
      ⟨out,fun j l => pass (six j l),ua,ub⟩
    have zero := firstPossibility w hw z ((inRound stock z).mpr (.inr made)) (eq ▸ keeps)
    have takes := pass last
    rw [eq,zero] at takes
    have reached := takes (by cases i <;> decide)
    have has : direction i ∈ insert (sr 0) (insert w stock) :=
      reached (by cases i <;> decide)
    have inc : insert (sr 0) (insert w stock) ⊆ expanded :=
      insert_subset (by decide) (insert_subset hw subset_union_left)
    exact (by cases i <;> decide : direction i ∉ expanded) (inc has)
  have keeps := (neverInOne sub out).mpr no
  rcases pos with ⟨x,y⟩|⟨x,y⟩
  · exact (congrArg₂ (fun u v => retainsUpTo stock u v 1) x y).mpr keeps
  exact (congrArg₂ (fun u v => retainsUpTo stock u v 1) x y).mpr keeps.symm

theorem missingDirection (i : Bool) (h : builds s t) (fast : short s t)
    (six : firstSix s t) (last : serves s t (eight (lastIndex i)) 2) :
    side s t (direction (!i)) := by
  obtain ⟨sign,act⟩ := onlyTwo ⟨h,earlierFollows i h fast six last⟩ fast
  have ne : sign ≠ i := by
    rintro rfl
    have out : direction sign ∉ enlarged := by cases sign <;> decide
    exact (by cases sign <;> decide : ¬passes enlarged (direction sign) (lastIndex sign))
      (passesBothWays out act last)
  have e : sign = !i := by revert ne;cases sign <;> cases i <;> decide
  exact e ▸ act

theorem cannotPromiseEight (h : builds s t) (fast : short s t) :
    ¬∀ j, serves s t (eight j) 2 := by
  intro all
  have forced := missingDirection false h fast (fun j _ => all j) (all _)
  have bad := passesBothWays (by decide : direction true ∉ enlarged) forced (all 6)
  exact (by decide : ¬passes enlarged (direction true) 6) bad

theorem familyIncludes (i : Bool) (j : Fin 8) (small : j.val < 6) :
    family i ⟨eight j,wasPossible j⟩ := by
  unfold family
  revert small;fin_cases j <;> cases i <;> decide

theorem wholeForces (i : Bool) (h : builds s t) (fast : short s t)
    (one : backs s t i) : side s t (direction (!i)) := by
  apply missingDirection i h fast
  · exact fun j small => one _ (familyIncludes i j small)
  exact one ⟨_,wasPossible (lastIndex i)⟩ (by unfold family;cases i <;> decide)

end InTime.Arrivals.Remainder
