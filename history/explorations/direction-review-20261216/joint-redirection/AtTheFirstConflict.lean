import AnySeven
import WhichWayIsForced

/-! A sharp bridge to the earlier causal and reconsideration
questions. Select eight uses arbitrarily. Every conflicting such
list has the same minimal pattern. A decision is an actual three-
attempt handoff and the two later choices. Uses are alternatives. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite JointDecision JointDecision.Attempts.Futures Concern Concern.Contact
def eightUses (i : Fin 8) : Uses := ⟨eight i,wasPossible i⟩

theorem firstConflict (n : ℕ) : (∀ v : Fin n → Uses, jointly v) ↔ n ≤ 7 := by
  constructor
  · intro all
    by_contra! tooMany
    let v : Fin n → Uses := fun j => if h : j.val < 8 then eightUses ⟨j.val,h⟩ else eightUses 0
    obtain ⟨s,t,built,fast,yes⟩ := all v
    apply cannotPromiseEight built fast
    intro j
    have h := yes ⟨j.val,by omega⟩
    simpa only [v,dif_pos j.isLt] using h
  exact fun small => seven (by simpa using small)

abbrev Eight := Fin 8
abbrev ListOfEight := Eight → Uses

def carries (v : ListOfEight) (r : Eight → Prop) (quick : Bool) (p : Decision) :=
  action (firstStock p) (secondStock p) p.take (if quick then 2 else 3) ∧
    ∀ i, r i → serves (firstStock p) (secondStock p) (v i).val 2

def canCommit (v : ListOfEight) (r : Eight → Prop) (quick : Bool) :=
  ∃ p, carries v r quick p

theorem oneMoreTime (v : ListOfEight) (r : Eight → Prop) : canCommit v r false := by
  have yes := supplies (r := fun j => j ≠ none) (m := none) (fun no => no rfl)
  have a := yes.1
  have eq : deadline (fun j => j ≠ none) = false := by simp [deadline]
  rw [eq] at a
  refine ⟨offer none,a,?_⟩
  intro i _
  rcases exhaustive (v i) with l|t
  · exact yes.2 true (by simp) _ l
  exact yes.2 false (by simp) _ t

theorem exactTime (v : ListOfEight) (r : Eight → Prop) :
    canCommit v r true ↔ jointly (fun i : {x // r x} => v i.val) := by
  constructor
  · rintro ⟨p,act,yes⟩
    exact ⟨_,_,⟨p.give,rfl,rfl⟩,⟨p.take true,p.take false,act⟩,fun i => yes _ i.property⟩
  rintro ⟨s,t,⟨p,e,f⟩,⟨a,b,act⟩,yes⟩
  let q : Decision := ⟨p,fun x => if x then a else b⟩
  have one : firstStock q = s := e
  have two : secondStock q = t := f
  refine ⟨q,?_⟩
  rw [carries,one,two]
  exact ⟨act,fun i h => yes ⟨i,h⟩⟩

variable {v : ListOfEight}

theorem anyConflict (bad : ¬jointly v) (r : Eight → Prop) :
    ¬canCommit v r true ↔ full r := by
  classical
  rw [exactTime]
  constructor
  · intro impossible i
    by_contra miss
    have less := Fintype.card_lt_of_injective_not_surjective
      (fun i : {j // r j} => i.val) Subtype.val_injective
      (fun surj => by obtain ⟨j,e⟩ := surj i;exact miss (e ▸ j.property))
    rw [Fintype.card_fin] at less
    exact impossible (seven (by omega) _)
  rintro all ⟨_,_,h,f,yes⟩
  exact bad ⟨_,_,h,f,fun i => yes ⟨i,all i⟩⟩

theorem concreteConflict : ¬jointly eightUses := by
  rintro ⟨_,_,h,f,yes⟩
  exact cannotPromiseEight h f yes

theorem bothTests (bad : ¬jointly v) (r : Eight → Prop) :
    canCommit v r =
    jointTest (JointLoss.sys 7) (others 7) (JointLoss.sys 7).root (JointLoss.first 7) r := by
  funext act
  apply propext
  cases act
  · exact iff_of_true (oneMoreTime v r) ((anySize 7).available _)
  have e := (anyConflict bad r).trans ((anySize 7).lossIff r).symm
  unfold loss at e
  rw [and_iff_right ((anySize 7).available _)] at e
  exact not_iff_not.mp e

/-- Feed the actual promise tests, including their proper
subfamilies, into the two full-report experiments. -/
def checkLess (v : ListOfEight) (r : Eight → Prop) (fast : Bool) :=
  ∀ q : Eight → Prop, (∀ i, q i → r i) → (∃ i, r i ∧ ¬ q i) → canCommit v q fast

def tryAll (v : ListOfEight) (r : Eight → Prop) :=
  fullTrial (canCommit v r) false true (.inl (oneMoreTime v r))

def tryLess (v : ListOfEight) (r : Eight → Prop) :=
  fullTrial (checkLess v r) false true (.inl (fun q _ _ => oneMoreTime v q))

def actualTests (v : ListOfEight) (r : Eight → Prop) :=
  add (only (tryLess v r)) (tryAll v r)

theorem reportsAgree (bad : ¬jointly v) (r : Eight → Prop) :
    actualTests v r = trials (anySize 7) r := by
  have part : checkLess v r =
      subtest (JointLoss.sys 7) (others 7) (JointLoss.sys 7).root (JointLoss.first 7) r := by
    funext x
    simp only [checkLess,bothTests bad,subtest,JointDecision.separate,jointTest]
  have matchTrial (a b : Bool → Prop) (e : a = b)
      (l : a false ∨ ¬a false) (k : b false ∨ ¬b false) :
      fullTrial a false true l = fullTrial b false true k := by subst b;rfl
  refine congrArg₂ add (congrArg only ?_) ?_
  · exact matchTrial _ _ part _ _
  exact matchTrial _ _ (bothTests bad r) _ _

/-- A fixed comparison on current results coexists with failure
of every fixed act description. The two readings concern different
objects. These are constructed tests, not observed intentions. -/
theorem asksAgain {Z : Type} (bad : ¬jointly v) (r : Eight → Prop) (p : Bool → Z) :
    (¬Fits p (actualTests v r) ↔ ¬canCommit v r true) ∧
    ∃ rel : Prop → Prop → Prop, OrderLaw rel ∧
      Agrees (checkLess v r) rel (tryLess v r) (tryLess v r).offered ∧
      Agrees (canCommit v r) rel (tryAll v r) (tryAll v r).offered := by
  constructor
  · rw [reportsAgree bad,reconsider,(anySize 7).lossIff,anyConflict bad]
  obtain ⟨rel,law,all⟩ := same_response_rule Bool
  exact ⟨rel,law,all _ _ _ _,all _ _ _ _⟩

end InTime.Arrivals.Remainder
