import StoppingOnYourOwn
import TheLastPreparation

/-! Count only the message seen when choosing both later policies.
The preparer may see all the requests, and the two later policies
can be fully adaptive. Automatic truncation changes the optimum. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

noncomputable def timeAsked (r : Terms) : ℕ := if deadline r then 2 else 3

def onTime (r : Terms) (p : Decision) :=
  termsPossible r → delivers r p ∧ decidesWhen (firstStock p) (secondStock p) p.take (timeAsked r)

def bothFamilies : Terms := exceptFor (some none)

theorem noSameTake {p q : Decision} {i : Bool}
    (first : onTime (urgent i) p) (second : onTime bothFamilies q) :
    p.take ≠ q.take := by
  intro same
  obtain ⟨valid,fast,asks⟩ := fastDemand i
  obtain ⟨⟨act,yes⟩,halt⟩ := first valid
  unfold timeAsked at halt
  rw [fast,if_pos rfl] at act halt
  have h : builds (firstStock p) (secondStock p) := ⟨p.give,rfl,rfl⟩
  have sides := wholeForces i h ⟨_,_,act⟩ (yes i asks)
  have feasible : termsPossible bothFamilies := (proper _).mpr ⟨none,fun h => h rfl⟩
  obtain ⟨later,full⟩ := (second feasible).1
  have slow : deadline bothFamilies = false := by simp [deadline,bothFamilies,exceptFor]
  rw [slow] at later
  have laterBuilt : builds (firstStock q) (secondStock q) := ⟨q.give,rfl,rfl⟩
  have all : allAtTwo (firstStock q) (secondStock q) := by
    intro g
    rcases exhaustive g with l|r
    · exact full true (by unfold bothFamilies exceptFor;decide) g l
    exact full false (by unfold bothFamilies exceptFor;decide) g r
  have left := oldItems (atMostEight laterBuilt).1 (fun g => (all g).each.1)
  have right := oldItems (atMostEight laterBuilt).2 (fun g => (all g).each.2)
  rw [same] at act halt
  have stop := noThirdCall sides act halt laterBuilt left right
  exact stillImpossible laterBuilt ⟨_,_,sameAtTwo stop later⟩ all

theorem needsThree {V : Type} [Fintype V] (msg : Terms → V) (give : Terms → Plan M)
    (take : V → Bool → Plan M) (ok : ∀ r, onTime r ⟨give r,take (msg r)⟩) :
    3 ≤ Fintype.card V := by
  have ab : msg (urgent true) ≠ msg (urgent false) := by
    intro e
    apply mustInform (p := ⟨_,_⟩) (q := ⟨_,_⟩) (fun h => (ok _ h).1) (fun h => (ok _ h).1)
    dsimp only;rw [e]
  have ac (i) : msg (urgent i) ≠ msg bothFamilies :=
    fun e => noSameTake (ok (urgent i)) (ok bothFamilies) (congrArg take e)
  let inputs : Fin 3 → Terms := fun i => if i = 0 then urgent true else if i = 1 then urgent false else bothFamilies
  have unique : Function.Injective (fun i => msg (inputs i)) := by
    intro i j
    fin_cases i <;> fin_cases j <;> exact
      (by first | exact fun _ => rfl | exact fun e => (ab e).elim | exact fun e => (ab e.symm).elim
                | exact fun e => (ac true e).elim | exact fun e => (ac true e.symm).elim
                | exact fun e => (ac false e).elim | exact fun e => (ac false e.symm).elim)
  simpa using Fintype.card_le_of_injective _ unique

theorem allStop (r : Terms) (i : Term) (miss : ¬r i) : onTime r (offer i) := by
  refine fun _ => ⟨supplies miss,?_⟩
  intro choice
  unfold timeAsked
  cases i with
  | none =>
    rw [show deadline r = false by simp [deadline,miss]]
    unfold stops;cases choice <;> decide
  | some i =>
    unfold stops
    cases i <;> cases choice <;> cases deadline r <;> decide

theorem threeEnough :
    ∃ message : Terms → Term, ∀ r, onTime r (offer (message r)) := by
  obtain ⟨⟨m,ok⟩,_⟩ := attain
  refine ⟨fun r => reads (offer (m r)),?_⟩
  exact fun r h => allStop _ _ (reveals (ok _ h)) h

/-- When the job ends automatically at the given deadline, a
single binary answer suffices for the two later policies. The last
preparation can still be made from a single, branch-specific answer. -/
noncomputable def timed (r : Terms) : Decision :=
  ⟨localSend (usePositive r) (deadline r),localTake (usePositive r) false⟩

theorem automatic (r : Terms) : accepted r (timed r) := by
  intro valid
  refine ⟨?_,(chooseAsNeeded r valid).2⟩
  change action (finish (startWith true) 3 (localSend (usePositive r) (deadline r)))
    (finish (startWith false) 3 (localSend (usePositive r) (deadline r)))
    (localTake (usePositive r) false) _
  rw [(delivered _ _).1,(delivered _ _).2]
  cases deadline r
  · exact laterAction _ false
  apply outcomes (l := kept true) (r := kept false)
  · unfold JointDecision.Attempts.Futures.drops;decide
  · unfold JointDecision.Attempts.Futures.drops;decide
  all_goals cases usePositive r <;> decide

theorem oneNotEnough (give : Terms → Plan M) (take : Bool → Plan M) :
    ¬∀ r, accepted r ⟨give r,take⟩ :=
  fun ok => mustInform (ok _) (ok _) rfl

end InTime.Arrivals.Remainder
