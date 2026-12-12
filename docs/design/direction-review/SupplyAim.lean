import EncounterChoice

/-!
# What a change of aim does to the handoff

Keep the two physical supplies, encounters and private names of EncounterChoice.
Exactly one supply fails, with equal probabilities. The four integer values
assigned to the possible outcomes are supplied. They need not be positive.
All scores below are twice the expected value, so there is no integer rounding.

A picks x after the handoff, C picks y. A successor may be asked to keep the
original aim, or to use a specified replacement without being told the old aim.
-/

namespace SupplyAim

open EncounterChoice Dao.Core.Observation
open WenBridges.ExactSummaryIffFibers (daoFromWen)

abbrev Utility := Bool → Bool → Int

/-- Arguments to the utility are whether A and C still receive supply. -/
def outcome (u : Utility) (h : Scene) (x y lost : Bool) : Int :=
  u (port h.a x != lost) (port h.c y != lost)

/-- Enumerate the two failures by first losing the supply A did not choose,
then losing the one A chose. Neither event is conditioned on C's decision. -/
def score (u : Utility) (h : Scene) (x y : Bool) : Int :=
  outcome u h x y (!(port h.a x)) + outcome u h x y (port h.a x)

/-- There are two choices. The only alternative to y is !y. -/
def Best (u : Utility) (h : Scene) (x y : Bool) : Prop :=
  score u h x (!y) ≤ score u h x y

def payoff (u : Utility) (apart : Bool) : Int :=
  if apart then u true false + u false true else u true true + u false false

private theorem alternatives (y z : Bool) : y = z ∨ y = !z := by
  cases y <;> cases z <;> decide

variable (phaseAt : Bool → Bool) (past : List (Option Bool))

/-- True requests distinct physical sources, false requests a shared one. -/
def route (h : Scene) (x apart : Bool) : Bool :=
  x ^^ (message phaseAt past h ^^ apart)

private theorem opposite (h : Scene) (x w : Bool) :
    route phaseAt past h x (!w) = !(route phaseAt past h x w) := by
  unfold route
  cases x <;> cases message phaseAt past h <;> cases w <;> rfl

theorem scoreRoute (u : Utility) (h : Scene) (x w : Bool) :
    score u h x (route phaseAt past h x w) = payoff u w := by
  unfold route
  rw [readRelation]
  unfold score outcome port
  cases h.a <;> cases h.c <;> cases x <;> cases w <;> rfl

theorem bestRouteIff (u : Utility) (h : Scene) (x w : Bool) :
    Best u h x (route phaseAt past h x w) ↔ payoff u (!w) ≤ payoff u w := by
  unfold Best
  rw [← opposite, scoreRoute, scoreRoute]

/-- The sign of the difference between the two sums decides the strict
preference. Equality is exactly indifference between all choices by C. -/
theorem compareRoutes (u : Utility) (h : Scene) (x : Bool) :
    let value := fun w => score u h x (route phaseAt past h x w)
    (value false < value true ↔ u true true + u false false < u true false + u false true) ∧
    (value true < value false ↔ u true false + u false true < u true true + u false false) ∧
    ((∀ y z, score u h x y = score u h x z) ↔
      u true false + u false true = u true true + u false false) := by
  dsimp only
  have atRoute := scoreRoute phaseAt past u h x
  rw [atRoute, atRoute]
  refine ⟨Iff.rfl, Iff.rfl, ?_⟩
  constructor
  · intro tie
    exact (atRoute true).symm.trans ((tie _ _).trans (atRoute false))
  · intro eq
    have common (y : Bool) : score u h x y = payoff u false := by
      rcases alternatives y (route phaseAt past h x false) with same | other
      · rw [same, atRoute]
      · rw [other, ← opposite, atRoute]
        exact eq
    exact fun y z => (common y).trans (common z).symm

/-- Each party's increment for receiving supply may be any integer. -/
def additive (a c : Int) : Utility
  | true, true => a + c
  | true, false => a
  | false, true => c
  | false, false => 0

theorem additiveTie (a c : Int) (h : Scene) (x y z : Bool) :
    score (additive a c) h x y = score (additive a c) h x z :=
  (compareRoutes (fun _ => false) [] (additive a c) h x).2.2.mpr (Int.add_zero (a+c)).symm y z

/-- True rewards at least one party supplied. False rewards both supplied.
The latter maximizes a chance of joint supply, without guaranteeing it. -/
def aim (w : Bool) : Utility := fun a c =>
  if (if w then a || c else a && c) then 1 else 0

theorem opposed (w : Bool) :
    (payoff (aim w) true, payoff (aim w) false) = if w then (2, 1) else (0, 1) := by
  cases w <;> rfl

/-- For each of these two aims there is exactly one best reply. -/
theorem bestIff (h : Scene) (w x y : Bool) :
    Best (aim w) h x y ↔ y = route phaseAt past h x w := by
  have good : payoff (aim w) (!w) ≤ payoff (aim w) w := by cases w <;> exact ⟨1⟩
  have bad : ¬ payoff (aim w) (!(!w)) ≤ payoff (aim w) (!w) := by
    cases w <;> intro hbad <;> cases hbad
  constructor
  · intro best
    rcases alternatives y (route phaseAt past h x w) with same | other
    · exact same
    · rw [other, ← opposite] at best
      exact absurd ((bestRouteIff phaseAt past _ _ _ _).mp best) bad
  · intro eq
    rw [eq]
    exact (bestRouteIff phaseAt past _ _ _ _).mpr good

theorem recoversCoverage (h : Scene) (x y : Bool) :
    Best (aim true) h x y ↔ covered h x y := by
  refine (bestIff (fun _ => false) [] h true x y).trans
    (Iff.trans ?_ (act (fun _ => false) [] h x y).symm)
  unfold route reply
  cases x <;> cases message (fun _ => false) [] h <;> exact Iff.rfl

/-! ## What must be passed on? -/

abbrev Situation := Scene × Bool

/-- A record for the current assignment. C need only XOR this bit with x. -/
def command (s : Situation) := message phaseAt past s.1 ^^ s.2

/-- The two bits kept separately allow the original aim to be replaced. -/
def record (s : Situation) := (message phaseAt past s.1, s.2)

def task (assign : Situation → Bool) (xy : Bool × Bool) (s : Situation) :=
  Best (aim (assign s)) s.1 xy.1 xy.2

/-- The exported Wen criterion specializes to the exact partition required
for all announced choices and candidate replies under a given assignment. -/
theorem taskIff {Q : Type} (assign : Situation → Bool) (say : Situation → Q) :
    ExactSummary (task assign) say ↔ ∀ s t, say s = say t →
      (message phaseAt past s.1 ^^ assign s) = (message phaseAt past t.1 ^^ assign t) := by
  refine (daoFromWen _ _ _ (task assign) say).trans ?_
  constructor
  · intro good s t e
    let y := route phaseAt past s.1 false (assign s)
    have transferred := (good s t e (false,y)).mp
      ((bestIff phaseAt past s.1 (assign s) false y).mpr rfl)
    have eq := (bestIff phaseAt past t.1 (assign t) false y).mp transferred
    change (false ^^ (message phaseAt past s.1 ^^ assign s)) =
      (false ^^ (message phaseAt past t.1 ^^ assign t)) at eq
    rw [Bool.false_xor, Bool.false_xor] at eq
    exact eq
  · intro good s t e xy
    refine (bestIff phaseAt past _ _ _ _).trans
      (Iff.trans ?_ (bestIff phaseAt past _ _ _ _).symm)
    unfold route
    rw [good s t e]

theorem commandExact : ExactSummary (task Prod.snd) (command phaseAt past) :=
  (taskIff phaseAt past _ _).mpr fun _ _ e => e

/-- The physical relation alone cannot recover a choice for an undisclosed aim. -/
theorem relationAlone :
    ¬ ExactSummary (task Prod.snd) (fun s => message phaseAt past s.1) := by
  intro exact
  have eq := (taskIff phaseAt past _ _).mp exact (twin false,false) (twin false,true) rfl
  rw [readRelation] at eq
  exact Bool.noConfusion eq

/-- A relative instruction ("switch to the other aim") still needs only
the old command. It flips the reply for either value of x. -/
theorem flipExact :
    ExactSummary (task (fun s => !s.2)) (command phaseAt past) := by
  refine (taskIff phaseAt past _ _).mpr ?_
  intro s t e
  have flip (r w : Bool) : (r ^^ (!w)) = !(r ^^ w) := by cases r <;> cases w <;> rfl
  rw [flip, flip]
  exact congrArg Bool.not e

/-- Identical commands on the old assignments. Set the same new aim in
both scenes, and the two sets of best replies are complements. -/
theorem commandCollision :
    command phaseAt past (twin false,false) = command phaseAt past (twin true,true) ∧
    ∀ w x y, Best (aim w) (twin false) x y ↔ ¬ Best (aim w) (twin true) x y := by
  constructor
  · unfold command
    rw [readRelation, readRelation]
    rfl
  · intro w x y
    refine (bestIff phaseAt past _ _ _ _).trans
      (Iff.trans ?_ (not_congr (bestIff phaseAt past _ _ _ _).symm))
    unfold route
    rw [readRelation, readRelation]
    cases w <;> cases x <;> cases y <;> decide

/-- The recipient gets no separate copy of the old aim. -/
def Reusable {Q : Type} (say : Situation → Q) : Prop :=
  ExactSummary (task Prod.snd) say ∧ ∀ w, ExactSummary (task (fun _ => w)) say

theorem reusableIff {Q : Type} (say : Situation → Q) :
    Reusable say ↔ ∀ s t, say s = say t → record phaseAt past s = record phaseAt past t := by
  constructor
  · rintro ⟨keep, reset⟩ s t e
    have current := (taskIff phaseAt past _ _).mp keep s t e
    have ref := (taskIff phaseAt past _ _).mp (reset false) s t e
    unfold record
    cases a : message phaseAt past s.1 <;> cases b : message phaseAt past t.1 <;>
      rw [a,b] at ref current <;> first | exact Bool.noConfusion ref |
        cases c : s.2 <;> cases d : t.2 <;> rw [c,d] at current <;>
          first | rfl | exact Bool.noConfusion current
  · intro good
    constructor
    · exact (taskIff phaseAt past _ _).mpr fun s t e =>
        congrArg (fun r : Bool × Bool => r.1 ^^ r.2) (good s t e)
    · exact fun w => (taskIff phaseAt past _ _).mpr fun s t e =>
        congrArg (fun r : Bool × Bool => r.1 ^^ w) (good s t e)

theorem recordReusable : Reusable (record phaseAt past) :=
  (reusableIff phaseAt past _).mpr fun _ _ e => e

/-- All four cases are realized by the two physical twins and two aims. -/
theorem fourCases {Q : Type} (say : Situation → Q) (ok : Reusable say)
    (r w r' w' : Bool) (eq : say (twin r,w) = say (twin r',w')) :
    (r,w) = (r',w') := by
  have h := (reusableIff (fun _ => false) [] say).mp ok _ _ eq
  unfold record at h
  rw [readRelation, readRelation] at h
  cases r <;> cases r' <;> exact h

theorem noReusableBit (say : Situation → Bool) : ¬ Reusable say := by
  intro ok
  have sep := fourCases say ok
  have ab : say (twin false,false) ≠ say (twin false,true) :=
    fun e => Bool.noConfusion (congrArg Prod.snd (sep _ _ _ _ e))
  have ac : say (twin false,false) ≠ say (twin true,false) :=
    fun e => Bool.noConfusion (congrArg Prod.fst (sep _ _ _ _ e))
  have bc : say (twin false,true) ≠ say (twin true,false) :=
    fun e => Bool.noConfusion (congrArg Prod.fst (sep _ _ _ _ e))
  cases a : say (twin false,false) <;> cases b : say (twin false,true) <;>
    cases c : say (twin true,false) <;> rw [a,b] at ab <;> rw [a,c] at ac <;>
      rw [b,c] at bc <;> first | exact ab rfl | exact ac rfl | exact bc rfl

open Lean in
run_cmd do
  let deps := WenBridges.Guard.reach (← getEnv) ``noReusableBit
  unless deps.contains ``WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers &&
      deps.contains ``EncounterRenewal.recurrent && deps.contains ``EncounterTrace.strikes &&
      deps.contains ``scoreRoute do
    throwError "The handoff must use the Wen law, the encounter and the scored outcomes"

#print axioms scoreRoute
#print axioms bestRouteIff
#print axioms compareRoutes
#print axioms additiveTie
#print axioms opposed
#print axioms bestIff
#print axioms recoversCoverage
#print axioms taskIff
#print axioms commandExact
#print axioms relationAlone
#print axioms flipExact
#print axioms commandCollision
#print axioms reusableIff
#print axioms recordReusable
#print axioms fourCases
#print axioms noReusableBit

end SupplyAim
