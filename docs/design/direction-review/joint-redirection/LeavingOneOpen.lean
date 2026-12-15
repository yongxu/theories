import AtTheFirstConflict

/-! Leave one partner out of the requirement, retain everything
else, and both choices and all eight pairs fit. All uses have fixed scripts.
The second preparation branches on its first answer. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

def variant (omitFirst : Bool) : State M :=
  if omitFirst then insert (sr 1) stock else insert (sr 8) (insert (sr 1) stock)

def oneOut (omitFirst : Bool) : M := if omitFirst then sr 4 else sr 6

def partialStock (omitFirst first : Bool) :=
  let C := variant omitFirst
  if omitFirst == first then C else C.erase (oneOut omitFirst)

def oneAbsent (omitFirst : Bool) : Plan M :=
  if omitFirst then fixed [(sr 4,r 2),(sr (-1),r 2)]
  else .ask (sr 6) (r 2) (fixed [(sr (-1),r 2),(r 2,sr 6)])
    (fixed [(sr 4,r 4),(sr (-1),r 2)])

theorem furnishBoth (o : Bool) :
    builds (partialStock o true) (partialStock o false) :=
  ⟨oneAbsent o,by cases o <;> decide,by cases o <;> decide⟩

def takeAfter (o old : Bool) : Plan M :=
  if o then
    if old then fixed [(sr 4,r 2)] else fixed [(r 2,sr 6),(sr 4,r 2)]
  else
    if old then fixed [(r 2,sr 6)] else fixed [(sr 4,r 2),(r 2,sr 6)]

theorem chooseAfter (o : Bool) : short (partialStock o true) (partialStock o false) := by
  refine ⟨takeAfter o true,takeAfter o false,?_⟩
  apply outcomes (l := (variant o).erase (sr 6)) (r := (variant o).erase (sr 4))
  · unfold JointDecision.Attempts.Futures.drops;cases o <;> decide
  · unfold JointDecision.Attempts.Futures.drops;cases o <;> decide
  all_goals cases o <;> decide

def whenFirstCanGo : Fin 8 → Script M
  | 0 => [(sr 6,r 4),(sr 10,r 6)]
  | 1 => [(sr 6,r 2),(sr (-1),sr 8)]
  | 2 => [(r 4,sr 6),(r 6,sr 2)]
  | 3 => [(sr 6,sr 1),(sr 1,sr 6)]
  | 4 => [(sr 6,sr (-1)),(sr (-1),sr 6)]
  | 5 => [(sr 6,r 6),(sr 1,sr (-1))]
  | 6 => [(r 6,sr 6),(sr 0,sr 1)]
  | 7 => [(r 6,sr 6),(sr 1,sr 0)]

def whenSecondCanGo : Fin 8 → Script M
  | 0 => [(sr 8,r 2),(sr 10,r 6)]
  | 1 => [(sr (-1),sr 8)]
  | 2 => [(r 2,sr 4),(r 6,sr 2)]
  | 3 => [(sr 4,sr (-1)),(sr (-1),sr 4)]
  | 4 => [(sr 8,sr 1),(sr 1,sr 8)]
  | 5 => [(sr 8,r 4),(sr 1,sr (-1))]
  | 6 => [(r 4,sr 4),(sr 0,sr 1)]
  | 7 => [(r 4,sr 4),(sr 1,sr 0)]

theorem leavingOne (o : Bool) (i : Fin 8) :
    serves (partialStock o true) (partialStock o false)
      (pairAt i ∪ stock.erase (oneOut o)) 2 := by
  let L := if o then whenFirstCanGo i else whenSecondCanGo i
  refine ⟨fixed L,?_,?_⟩ <;> unfold L <;> cases o <;> fin_cases i <;> decide

def keeping (P : State M) :=
  ∃ s t, builds s t ∧ short s t ∧ ∀ i, serves s t (pairAt i ∪ P) 2

theorem bothOrEither {P : State M} (sub : P ⊆ stock) :
    keeping P ↔ ¬partners ⊆ P := by
  constructor
  · rintro ⟨s,t,h,f,get⟩ both
    apply cannotPromiseEight h f
    intro i
    have inc : eight i ⊆ pairAt i ∪ P := union_subset_union (Subset.refl _) both
    obtain ⟨p,l,r⟩ := get i
    exact ⟨p,inc.trans l,inc.trans r⟩
  intro miss
  obtain ⟨a,h,out⟩ := not_subset.mp miss
  obtain ⟨o,rfl⟩ : ∃ o, a = oneOut o := by
    rcases mem_insert.mp h with e|e
    · exact ⟨false,e⟩
    exact ⟨true,mem_singleton.mp e⟩
  refine ⟨_,_,furnishBoth o,chooseAfter o,?_⟩
  intro i
  have inc : P ⊆ stock.erase (oneOut o) := fun x m =>
    mem_erase.mpr ⟨fun e => out (e ▸ m),sub m⟩
  have lift := union_subset_union (Subset.refl (pairAt i)) inc
  obtain ⟨p,l,r⟩ := leavingOne o i
  exact ⟨p,lift.trans l,lift.trans r⟩


/-- Remove the requirement to exhibit H₀. Restore even the other
four original items in every use. Another intermediate now works. -/
def withoutZero : Fin 8 → Script M
  | 6 => [(sr (-1),r 6),(sr 4,bridge)]
  | 7 => [(sr (-1),r 6),(bridge,sr 4)]
  | i => oldScript i

theorem anotherIntermediate :
    builds returnA stock ∧ short returnA stock ∧
      ∀ i, serves returnA stock ((pairAt i).erase (sr 0) ∪ stock) 2 := by
  refine ⟨noEarlierDemand.2.1,noEarlierDemand.2.2.1,fun i => ?_⟩
  exact ⟨fixed (withoutZero i),by fin_cases i <;> decide,by fin_cases i <;> decide⟩


theorem noHelpByDropping {s g : State M} {z : M} (out : z ∉ s) (inc : partners ⊆ s)
    (yes : serves s (insert z s) g 2) : serves s (insert z s) (g ∪ partners) 2 := by
  apply (commonIff out).mpr
  rcases forcedChoice out yes with ⟨L,b,h,no⟩|⟨L,b,h⟩
  · obtain ⟨A,grow,budget,e⟩ := harvest (Subset.refl s) L
    rw [union_eq_right.mpr (startSub ..)] at e
    refine .inl ⟨A,budget.trans b,?_,?_⟩
    · rw [e];exact union_subset (h.trans (endSub ..)) (inc.trans (startSub ..))
    rw [addingSeen grow,e];exact no
  obtain ⟨A,len,k⟩ := grow (s := s) (goal := g) (n := L.length) ⟨L,le_rfl,h⟩
  exact .inr ⟨A,len.trans_lt b,union_subset (subset_union_right.trans k)
    (inc.trans (subset_union_left.trans k))⟩

/-- If both must actually be present at delivery, none of the
eight requests has to mention either of them to get a conflict. -/
theorem bothHere {s t : State M} (built : builds s t) (fast : short s t)
    (l : partners ⊆ s) (r : partners ⊆ t) :
    ¬∀ i, serves s t (pairAt i) 2 := by
  intro all
  apply cannotPromiseEight built fast
  have ma : sr 6 ∈ partners := by decide
  have mb : sr 4 ∈ partners := by decide
  have ne : (sr 6 : M) ≠ sr 4 := by decide
  have pick := forcedCommon (l ma) (l mb) (r ma) (r mb) ne built.linked fast
  have inc := subset_inter l r
  obtain ⟨z,out,_,pos⟩ := JointDecision.Attempts.Futures.oneMissing
    (inc ma) (inc mb) ne inter_subset_left inter_subset_right pick.1
  intro i
  have h := all i
  rcases pos with ⟨a,b⟩|⟨a,b⟩
  · apply (congrArg₂ (fun u v => serves u v (eight i) 2) a b).mpr
    exact noHelpByDropping out inc
      ((congrArg₂ (fun u v => serves u v (pairAt i) 2) a b).mp h)
  apply (congrArg₂ (fun u v => serves u v (eight i) 2) a b).mpr
  exact servesComm.mpr (noHelpByDropping out inc (servesComm.mp
    ((congrArg₂ (fun u v => serves u v (pairAt i) 2) a b).mp h)))

end InTime.Arrivals.Remainder
