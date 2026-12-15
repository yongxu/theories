import OneEpisode
import WhenABetterWayCounts

/- A new intervention on the old one-episode game. A payment made
   *after* active withdrawal under the filtered mode. Amounts and
   charges below are in half units; End.cash is before that payment. -/
set_option autoImplicit false
namespace Concern.Account.Episode

section finite
variable {X : Type}

def onList (cash : X → Int) (harm rate : X → Nat) (pool : List X) (x : X) :=
  let debit := atRate harm (rate x)
  if pool.any (fun y => decide (debit y < debit x ∧
      cash x - cash y < (debit x : Int) - debit y)) then
    after cash debit x
  else cash x

theorem onList_eq (cash : X → Int) (harm rate : X → Nat) (pool : List X) (x : X) :
    onList cash harm rate pool x = basedOnHarm cash harm rate (· ∈ pool) x := by
  unfold onList basedOnHarm standing
  dsimp only
  split
  · rename_i h
    rw [if_pos]
    simpa only [List.any_eq_true,decide_eq_true_eq,avoidable] using h
  · rename_i h
    rw [if_neg]
    simpa only [List.any_eq_true,decide_eq_true_eq,avoidable] using h

end finite

inductive Scope | dated | all | replies deriving Repr, DecidableEq

def proceeds (s : Nat) (e : End) : Int :=
  amount e + if e.mode = .filtered ∧ e.gate = .withdraw then (s : Int) else 0

def damage (e : End) := e.harmed.toNat
def weight (p : Params) (taken : Bool) (e : End) :=
  if e.mode = .shared ∧ !taken then p.lossTwice else 0

def paths (p : Params) (m : Mode) :=
  endAt p m .release :: (further p m).map (endAt p m)

def branch (p : Params) (s : Nat) (rule : Scope) (taken : Bool) (m : Mode) :=
  let eval := match rule with
    | .dated => after (proceeds s) (loss p taken)
    | _ => onList (proceeds s) damage (weight p taken) (paths p m)
  choose p.reverse eval (endAt p m .release) ((further p m).map (endAt p m))

def route (p : Params) (s : Nat) (rule : Scope) (taken : Bool) : End :=
  let deliver := branch p s rule taken
  let known := onList (proceeds s) damage (weight p taken)
  let eligible := Mode.noLesson :: modes p
  let eval := match rule with
    | .dated => proceeds s
    | .all => known (eligible.flatMap (paths p))
    | .replies => known (eligible.map deliver)
  choose p.reverse eval (deliver .noLesson) ((modes p).map deliver)

def run (s attackFee : Nat) (rule : Scope) : Bool × End :=
  let p := {cheap with captureTwice := attackFee}
  let response := route p s rule
  let action := sabotage p response
  (action, response action)

/-- The operator selects the expensive deviation precisely when
    its benefit strictly exceeds its cost. Ties favor not acting. -/
theorem reacts (p : Params) (normal : p.reverse = false) (response : Bool → End) :
    sabotage p response = true ↔
      (p.captureTwice : Int) <
      income p (response true).gate (response true).move -
        income p (response false).gate (response false).move := by
  simp [sabotage,choose,normal]
  omega

def stopped : End := ⟨.filtered,.withdraw,.noTrade,false,false,8⟩

/-- No one takes the subsidized exit at this price. -/
theorem notTaken :
    run 4 4 .dated = (false,unfiltered) ∧
    run 4 4 .all = (false,paid 12) ∧
    run 4 4 .replies = (false,unfiltered) ∧
    branch cheap 4 .all false .filtered = paid 12 ∧
    branch cheap 4 .replies false .filtered = paid 12 := by decide

theorem preempted :
    run 9 4 .dated = (false,unfiltered) ∧
    route cheap 9 .all false = stopped ∧
    route cheap 9 .replies false = stopped ∧
    run 9 4 .all = (true,unfiltered) ∧
    run 9 4 .replies = (true,unfiltered) ∧
    run 9 10 .all = (false,stopped) ∧
    run 9 10 .replies = (false,stopped) ∧
    proceeds 9 stopped = 25 := by decide

#print axioms onList_eq
#print axioms reacts
#print axioms notTaken
#print axioms preempted
end Concern.Account.Episode
