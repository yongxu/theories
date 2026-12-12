import ContactChecks

/-!
# One paid recheck on an unmaintained line

An unreported interval begins with a wait or contact, then zero or more
quiet ticks. The reader sees neither command nor duration. The decision uses
only the previously fitted prediction and the two current readings. No repair.
-/
namespace PaidLook
open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal
open LearnContact CarryContact ContactChecks

abbrev Past := State × Bool
abbrev View := Bool × Bool × Bool

def see (x : Past) (g : GapStep) : View := (x.2,photo (travel x.1 g))
def truth (x : Past) (g : GapStep) := right (hit (travel x.1 g))
def risk (v : View) := v.1 && !v.2.2

private theorem outcome {x : Past} (u : good x) (g : GapStep) :
    truth x g = (x.2 && !g.1) :=
  (preserves u false g).2.symm.trans (updateRule _ _ _ _)

/-- Use an actual prediction from the last fit. Whether its initial interval
was a contact determines the previous estimate. No ground truth is assigned. -/
def startAt (a : Bool) := beginAt false (fresh true) a
theorem valid (a : Bool) : good (startAt a) :=
  starts (s := fresh true) ⟨.new,true,fun _ => rfl⟩ false a

def feedback (x : Past) (g : GapStep) := (see x g, x.2 != truth x g)

private theorem replay (a b : Bool) (n : Nat) :
    let k := update .new a
    let p := advance true n
    feedback (startAt a) (b,n) =
      ((!a,right (line (update k b) p),line (update k b) p 3),!a && b) := by
  have init : Same (fresh true) (line .new true) := fun _ => rfl
  have s : Same (startAt a).1 (line (update .new a) false) := closed init a
  have ans : (startAt a).2 = !a := by
    have h : Same (hit (startAt a).1) _ := closed s true
    rw [(valid a).2]
    unfold right
    rw [h 1,h 2]
    cases a <;> rfl
  have after (m : Nat) : Same (travel (startAt a).1 (b,m))
      (line (update (update .new a) b) (advance true m)) := by
    induction m with
    | zero => exact closed s b
    | succ m ih => exact closed ih false
  unfold feedback see photo right
  rw [outcome (valid a),ans,after n 1,after n 2,after n 3]
  cases a <;> cases b <;> rfl

/-- The same actual firstThree and the same elapsed time. An ex post oracle
would know when to keep and when to correct. An observer cannot. -/
theorem twins :
    let x := startAt false
    see x (false,0) = see x (true,0) ∧
    truth x (false,0) = true ∧ truth x (true,0) = false := by
  have a := congrArg Prod.fst (replay false false 0)
  have b := congrArg Prod.fst (replay false true 0)
  refine ⟨a.trans b.symm, ?_, ?_⟩
  · rw [outcome (valid _)]
    exact congrArg (fun v : View => v.1) a
  · rw [outcome (valid _)]
    exact Bool.and_false _

/-- A missing receipt is not an observable bit. A row contains only z,R,S.
The three unused channels in the existing learner are constant. -/
def pack (v : View) : Panel := (false,false,false,v.2.1,v.2.2,v.1)
abbrev Log := List (View × Bool)
def firstThree : Log := [feedback (startAt false) (false,0),
  feedback (startAt false) (false,1),feedback (startAt true) (false,0)]
def course := firstThree ++ [feedback (startAt false) (true,0)]
def raw (d : Log) := d.map fun r => (pack r.1,r.2)
-- The pessimistic pooling convention is supplied, not learned.
def pool (d : Log) := (d.map Prod.fst).eraseDups.map fun v =>
  (pack v,d.any fun r => r.1 == v && r.2)
def fittedRisk (d : Log) (v : View) :=
  predict ((learn (pool d)).getD []) (pack v)

theorem training :
    learn (pool firstThree) = some [] ∧ learn (raw course) = none ∧
    learn (pool course) = some [[(.nowSide,false),(.prior,true)]] := by
  unfold course firstThree
  rw [replay false false 0,replay false false 1,replay true false 0,replay false true 0]
  exact ⟨rfl,rfl,rfl⟩

theorem learnedRisk (v : View) : fittedRisk course v = risk v := by
  unfold fittedRisk
  rw [training.2.2]
  rcases v with ⟨z,r,s⟩
  cases z <;> cases s <;> rfl

/-- If the fault did not appear in feedback, the learner would not ask. -/
theorem changed :
    let v := see (startAt false) (true,0)
    fittedRisk firstThree v = false ∧ fittedRisk course v = true := by
  have h := congrArg Prod.fst (replay false true 0)
  dsimp only
  rw [learnedRisk]
  unfold fittedRisk
  rw [training.1]
  exact ⟨rfl,congrArg risk h⟩

theorem split {x : Past} (u : good x) (g : GapStep) :
    risk (see x g) = true ↔ lost x.1 g := by
  refine Iff.trans ?_ (whenLost (s := x.1) (z := x.2) u g).symm
  change (x.2 && !travel x.1 g 3) = true ↔ _
  cases x.2 <;> cases travel x.1 g 3 <;> decide

theorem reliable {x : Past} (u : good x) (g : GapStep)
    (safe : risk (see x g) = false) : x.2 = truth x g := by
  rw [outcome u]
  change (x.2 && !travel x.1 g 3) = false at safe
  obtain ⟨⟨k,p,h⟩,z⟩ := u
  have j : Same (hit x.1) _ := closed h true
  obtain ⟨q,t⟩ := quiet (closed h g.1) g.2
  change Same (travel x.1 g) _ at t
  unfold right at z
  rw [j 1,j 2] at z
  rw [z,t 3] at safe
  rw [z]
  revert safe
  cases g.1 <;> cases k <;> cases p <;> cases q <;> decide

/-- The fourth row is read last. One further reachable view was never
present during fitting. -/
theorem ledger :
    course = [((true,true,false),false),((true,true,true),false),
              ((false,true,false),false),((true,true,false),true)] ∧
    feedback (startAt true) (true,0) = ((false,false,false),false) := by
  unfold course firstThree
  rw [replay false false 0,replay false false 1,replay true false 0,replay false true 0,
      replay true true 0]
  exact ⟨rfl,rfl⟩

#print axioms ledger
#print axioms twins
#print axioms training
#print axioms changed
#print axioms learnedRisk
#print axioms split
#print axioms reliable
end PaidLook
