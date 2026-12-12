import PaidLook

/-! A single decision. Compare deterministic policies, conditional worst
loss for each view, public prices and a public guarantee of one quiet tick.
No distribution, randomization, or opportunity after that tick is assumed. -/
namespace LookCost
open PaidLook CarryContact ContactChecks LearnContact

structure Terms where
  room : Bool
  fee : Nat
  wrong : Nat
  skip : Nat

inductive Act where
  | retain | check | decline
  deriving DecidableEq
open Act

-- A request with no guaranteed tick is unavailable and returns no answer.
def answer (t : Terms) (x : Past) (g : GapStep) : Act → Option Bool
  | retain => some x.2
  | check => if t.room then some (boot false (travel x.1 g) false) else none
  | decline => none

def bill (t : Terms) (x : Past) (g : GapStep) (a : Act) : Nat :=
  match answer t x g a with
  | none => t.skip
  | some y => (if a = check then t.fee else 0) + if y = truth x g then 0 else t.wrong

def checkCost (t : Terms) := if t.room then t.fee else t.skip
def worst (t : Terms) (v : View) : Act → Nat
  | retain => if risk v then t.wrong else 0
  | check => checkCost t
  | decline => t.skip

theorem payCheck {x : Past} (u : good x) (t : Terms) (g : GapStep) :
    bill t x g check = checkCost t := by
  have eq : boot false (travel x.1 g) false = truth x g := (resync u.1 false g).1
  unfold bill answer checkCost
  rw [eq]
  cases t.room
  · rfl
  · change t.fee + (if truth x g = truth x g then 0 else t.wrong) = t.fee
    rw [if_pos rfl,Nat.add_zero]

theorem payKeep (t : Terms) (x : Past) (g : GapStep) :
    bill t x g retain = if x.2 = truth x g then 0 else t.wrong := by
  change 0 + _ = _
  rw [Nat.zero_add]

private theorem upper {x : Past} (u : good x) (t : Terms) (g : GapStep) (a : Act) :
    bill t x g a ≤ worst t (see x g) a := by
  cases a with
  | decline => exact Nat.le_refl _
  | check => exact Nat.le_of_eq (payCheck u t g)
  | retain =>
    rw [payKeep,worst]
    cases r : risk (see x g) with
    | false => rw [if_pos (reliable u g r)]; exact Nat.le_refl _
    | true =>
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _

/-- Even fixing the full prefix, the stated bound is attained. Allowing
other valid prefixes with the same view cannot increase it. -/
theorem tight {x : Past} (u : good x) (t : Terms) (g : GapStep) (a : Act) :
    (∀ y h, good y → see y h = see x g → bill t y h a ≤ worst t (see x g) a) ∧
    ∃ h, see x h = see x g ∧ bill t x h a = worst t (see x g) a := by
  refine ⟨fun y h ok eq => eq ▸ upper ok t h a,?_⟩
  cases a with
  | decline => exact ⟨g,rfl,rfl⟩
  | check => exact ⟨g,rfl,payCheck u t g⟩
  | retain =>
    rw [worst]
    cases r : risk (see x g) with
    | false =>
      refine ⟨g,rfl,?_⟩
      rw [payKeep,if_pos (reliable u g r)]
      rfl
    | true =>
      by_cases here : x.2 = truth x g
      · obtain ⟨h,eq,diff⟩ := (split u g).mp r
        have bad : x.2 ≠ truth x h := fun b => diff (here.symm.trans b)
        refine ⟨h,congrArg (fun y => (x.2,y)) eq.symm,?_⟩
        rw [payKeep,if_neg bad]
        rfl
      · refine ⟨g,rfl,?_⟩
        rw [payKeep,if_neg here]
        rfl

-- The prices, tie convention and loss criterion come from the designer.
-- Prefer retaining over declining on ties. Never request a tied recheck.
def choose (t : Terms) (suspect : Bool) : Act :=
  if suspect then
    if checkCost t < t.wrong ∧ checkCost t < t.skip then check
    else if t.wrong ≤ t.skip then retain else decline
  else retain

def fixed (t : Terms) (v : View) := choose t (risk v)
def fromData (t : Terms) (v : View) := choose t (fittedRisk course v)

theorem tie (t : Terms) (v : View) : fromData t v = fixed t v :=
  congrArg (choose t) (learnedRisk v)

theorem strictIff (t : Terms) (v : View) :
    (worst t v check < worst t v retain ∧ worst t v check < worst t v decline) ↔
    risk v = true ∧ t.room = true ∧ t.fee < t.wrong ∧ t.fee < t.skip := by
  unfold worst checkCost
  cases risk v
  · exact ⟨fun h => False.elim (Nat.not_lt_zero _ h.1), fun h => Bool.noConfusion h.1⟩
  · cases t.room
    · exact ⟨fun h => False.elim (Nat.lt_irrefl _ h.2), fun h => Bool.noConfusion h.2.1⟩
    · exact ⟨fun h => ⟨rfl,rfl,h⟩, fun h => h.2.2⟩

theorem optimal (t : Terms) (v : View) (a : Act) :
    worst t v (fromData t v) ≤ worst t v a := by
  rw [tie]
  unfold fixed choose
  cases r : risk v with
  | false =>
    change worst t v retain ≤ _
    rw [worst,r]
    exact Nat.zero_le _
  | true =>
    change worst t v (if checkCost t < t.wrong ∧ checkCost t < t.skip then check
      else if t.wrong ≤ t.skip then retain else decline) ≤ _
    by_cases c : checkCost t < t.wrong ∧ checkCost t < t.skip
    · rw [if_pos c]
      obtain ⟨l,d⟩ := c
      cases a with
      | retain => rw [worst,worst,r]; exact Nat.le_of_lt l
      | check => exact Nat.le_refl _
      | decline => exact Nat.le_of_lt d
    · rw [if_neg c]
      by_cases p : t.wrong ≤ t.skip
      · rw [if_pos p,worst,r]
        have bound : t.wrong ≤ checkCost t := Nat.le_of_not_lt (fun h => c ⟨h,Nat.lt_of_lt_of_le h p⟩)
        cases a with
        | retain => rw [worst,r]; exact Nat.le_refl _
        | check => exact bound
        | decline => exact p
      · rw [if_neg p]
        have d := Nat.le_of_not_ge p
        have bound : t.skip ≤ checkCost t := Nat.le_of_not_lt (fun h => c ⟨Nat.lt_of_lt_of_le h d,h⟩)
        cases a with
        | retain => rw [worst,r]; exact d
        | check => exact bound
        | decline => exact Nat.le_refl _

/-- Accounting from the actual error bit. Available only to the evaluator,
never to the policy until feedback. -/
def costOf (t : Terms) (r : View × Bool) : Act → Nat
  | retain => if r.2 then t.wrong else 0
  | check => checkCost t
  | decline => t.skip

theorem accounts {x : Past} (u : good x) (t : Terms) (g : GapStep) (a : Act) :
    bill t x g a = costOf t (feedback x g) a := by
  cases a with
  | check => exact payCheck u t g
  | decline => rfl
  | retain =>
    rw [payKeep]
    change _ = if x.2 != truth x g then t.wrong else 0
    cases x.2 <;> cases truth x g <;> rfl

-- Always retain, always request, fixed, fitted. All see the same inputs.
def scores (t : Terms) (r : View × Bool) :=
  let cost := costOf t r
  (cost retain, cost check, cost (fixed t r.1), cost (fromData t r.1))

def exampleTerms : Terms := ⟨true,1,4,2⟩

theorem costs :
    course.map (scores exampleTerms) =
      [(0,1,1,1),(0,1,0,0),(0,1,0,0),(4,1,1,1)] ∧
    scores exampleTerms (feedback (startAt true) (true,0)) = (0,1,0,0) := by
  have same (r : View × Bool) : scores exampleTerms r =
      (costOf exampleTerms r retain,costOf exampleTerms r check,
       costOf exampleTerms r (fixed exampleTerms r.1),
       costOf exampleTerms r (fixed exampleTerms r.1)) := by
    unfold scores
    rw [tie]
  rw [ledger.1,ledger.2]
  simp only [List.map_cons,List.map_nil,same]
  exact ⟨rfl,rfl⟩

theorem prices :
    let v : View := (true,true,false)
    fromData exampleTerms v = check ∧
    fromData ⟨false,1,4,2⟩ v = decline ∧
    fromData ⟨true,2,4,2⟩ v = decline ∧
    fromData ⟨true,2,1,2⟩ v = retain := by
  dsimp only
  rw [tie,tie,tie,tie]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Chronological scoring: receive the outcome only AFTER committing.
These are independent replays; the decision does not set the next seed. -/
def during (t : Terms) (past : Log) : Log → List Nat
  | [] => []
  | r :: rest =>
    let a := choose t (fittedRisk past r.1)
    costOf t r a :: during t (past ++ [r]) rest

theorem online :
    during exampleTerms [] course = [0,0,0,4] ∧
    during exampleTerms course course = [1,0,0,1] := by
  rw [ledger.1]
  exact ⟨rfl,rfl⟩

#print axioms online
#print axioms accounts
#print axioms costs
#print axioms prices
#print axioms payCheck
#print axioms tight
#print axioms tie
#print axioms strictIff
#print axioms optimal
end LookCost
