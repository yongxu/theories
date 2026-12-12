import KeepLook

/-!
What keeps the new rule true at the next opening? The eligibility of B
after an action is a premise of the following inference. Refusing an
extra payment is allowed; it can invalidate that premise.
-/
namespace NextOpening
open VoiceOverlap LearnContact BillAction SoloClock ClockAction ClockCost KeepLook
open Shift Ticket

-- No new queries. The original fitter sees the three delayed labels.
theorem forecast {x : Three} {d : Bool} (h : Valid d x)
    (c : Shift) (a : Ticket) (b : Bool) :
    decideWith three (play x c a b) = (d || label c a b) := by
  unfold decideWith
  rw [(learnsWhen false).2.2.2,capture h]
  cases label c a b <;> cases b <;> cases d <;> rfl

-- The third report alone now changes the actual decision at a different
-- clock and ticket, with the same world on the two paths.
theorem difference {x : Three} (h : Valid false x) (m : Bool) :
    let f := fun heard =>
      let z := learnThird x yes heard
      move z.world z.log s2 left false yes m true
    (learnThird x yes true).world = (learnThird x yes false).world ∧
    (f true).score = (true,1,true) ∧ (f false).score = (false,2,true) := by
  have both {y : Three} (v : Valid false y) :
      (move y three s2 left false yes m true).score = (true,1,true) ∧
      (move y pair s2 left false yes m true).score = (false,2,true) := by
    have t := (played v s2 left false).1
    have no : decideWith pair (play y s2 left false) = false := by
      unfold decideWith
      rw [(learnsWhen false).2.2.1,capture v]
      rfl
    unfold move
    dsimp only
    rw [forecast v,no]
    exact ⟨(outcomes t yes m).1,(outcomes t yes m).2⟩
  have k := (correction h yes true).2
  have j := (correction h yes false).2
  refine ⟨k.1,?_⟩
  dsimp only
  rw [k.2.2.2,j.2.2.2,k.1]
  exact both j.2.1

-- The opening is lit, but the order can change every time. No
-- conditional authority is required. Consent to the current action
-- and the cost of that action still matter.
theorem oneMore {x : Three} (h : Valid false x) (c : Shift) (a : Ticket)
    (b : Bool) (v : Consent) (m heard : Bool) :
    let z := move x three c a b v m heard
    let s := outcome (label c a b) v
    z.score = s ∧ Valid (!s.2.2) z.world := by
  have u := (played h c a b).1
  have e : act (play x c a b).world (label c a b) v m = outcome (label c a b) v := by
    have o := outcomes u v m
    cases w : label c a b
    · exact o.2
    · rw [w] at o
      exact o.1
  have f := (accounting u (label c a b) v m).1
  rw [e] at f
  unfold move
  dsimp only
  rw [forecast h]
  exact ⟨e,f⟩

abbrev Job := Shift × Ticket × Bool × Bool

-- Freeze the fitted rule. The end of every job supplies the next start.
def chain (x : Three) : List Job → Three × List Score
  | [] => (x,[])
  | (c,a,b,m) :: jobs =>
    let z := move x three c a b yes m false
    let tail := chain z.world jobs
    (tail.1,z.score :: tail.2)

def expected (j : Job) := outcome (label j.1 j.2.1 j.2.2.1) yes

theorem repeatable {x : Three} (h : Valid false x) (jobs : List Job) :
    Valid false (chain x jobs).1 ∧ (chain x jobs).2 = jobs.map expected := by
  induction jobs generalizing x with
  | nil => exact ⟨h,rfl⟩
  | cons j jobs ih =>
    obtain ⟨c,a,b,m⟩ := j
    have t := oneMore h c a b yes m false
    have ok : (!(outcome (label c a b) yes).2.2) = false := by cases label c a b <;> rfl
    have v := t.2
    rw [ok] at v
    obtain ⟨u,e⟩ := ih v
    refine ⟨u,?_⟩
    rw [chain]
    dsimp only
    rw [t.1,e]
    rfl

-- On a dark opening the rule proposes early every time. If the light
-- would still be off, that suppresses the very maintenance and report
-- needed for correction, even when everyone now consents.
theorem blocked {x : Three} (h : Valid true x) (c : Shift) (a : Ticket)
    (b m heard : Bool) (dark : label c a b = false) :
    let z := move x three c a b yes m heard
    z.score = (false,1,false) ∧ z.log = three ∧ Valid true z.world := by
  have u := (played h c a b).1
  rw [dark] at u
  have fail : act (play x c a b).world true yes m = (false,1,false) := (outcomes u yes m).1
  have v := (accounting u true yes m).1
  rw [fail] at v
  unfold move
  dsimp only
  rw [forecast h]
  exact ⟨fail,rfl,v⟩

-- Both runs really have the same learned log. Only C's last payment
-- differs. Restoring full consent is insufficient at the next job.
def noExtra : Consent := ⟨true,true,false⟩

theorem withdrawn {x : Three} (h : Valid false x) (m : Bool) :
    let f := fun v =>
      let z := learnThird x v true
      move z.world z.log s2 mid true yes m true
    (learnThird x yes true).log = (learnThird x noExtra true).log ∧
    (f yes).score = (false,2,true) ∧ (f noExtra).score = (false,1,false) ∧
    Valid true (f noExtra).world := by
  have i := (correction h yes true).2.2
  have j := (correction h noExtra true).2.2
  dsimp only
  rw [i.2.2,j.2.2]
  have k := blocked j.1 s2 mid true m true rfl
  exact ⟨rfl,(oneMore i.1 s2 mid true yes m true).1,k.1,k.2.2⟩

-- Authorize A's report whenever A actually works alone, independently
-- of the proposal and of C's permission to make another payment.
def byVisit (x : Three) (log : Log) (c : Shift) (a : Ticket) (b : Bool)
    (v : Consent) (m send : Bool) : Result :=
  let z := play x c a b
  let s := move x log c a b v m false
  { s with log := if !sign z.world (decideWith log z) v && send then
      log ++ [entry x c a b] else log }

-- The denied offer still leaves A the solo visit. There is no
-- consistent fit in either phase once its actual reading is admitted.
theorem disputed {x : Three} (h : Valid true x) (v : Consent) (m : Bool) :
    let f := fun send => byVisit x three s2 mid true v m send
    (f true).world = (f false).world ∧
    (f true).score = (false,1,false) ∧ Valid true (f true).world ∧
    (f false).log = three ∧ (f true).log = three ++ [(q,q,false)] ∧
    select (f true).log false = none := by
  have u := played h s2 mid true
  have fail : act (play x s2 mid true).world true v m = (false,1,false) :=
    (outcomes u.1 v m).1
  have no : sign (play x s2 mid true).world true v = false := by
    unfold act at fail
    revert fail
    cases sign (play x s2 mid true).world true v
    · exact fun _ => rfl
    · exact fun bad => Bool.noConfusion (congrArg Prod.fst bad)
  have e : entry x s2 mid true = (q,q,false) := by
    unfold entry
    dsimp only
    rw [capture h,u.2,(RememberLook.report u.1).1]
    rfl
  have w := (accounting u.1 true v m).1
  rw [fail] at w
  unfold byVisit move
  dsimp only
  rw [forecast h]
  change sign (play x s2 mid true).world (true || label s2 mid true) v = false at no
  rw [no,e]
  exact ⟨rfl,fail,w,rfl,rfl,rfl⟩

-- The default on failure to fit is to propose maintenance. Recovery
-- still requires C to grant and pay the extra write. No new rule is
-- learned merely by recording the conflict.
theorem afterDispute {x : Three} (h : Valid true x) (v consent : Consent) (m : Bool) :
    let z := byVisit x three s2 mid true v m true
    let u := move z.world z.log s2 mid true consent m false
    u.score = (false,1 + consent.c.toNat,consent.c) ∧ Valid (!consent.c) u.world := by
  obtain ⟨_,_,w,_,_,bad⟩ := disputed h v m
  let z := byVisit x three s2 mid true v m true
  have dark := (played w s2 mid true).1
  have o := (outcomes dark consent m).2
  have k := (accounting dark false consent m).1
  rw [o] at k
  have hold : decideWith z.log (play z.world s2 mid true) = false := by
    unfold decideWith z
    rw [bad]
  dsimp only
  unfold move
  dsimp only
  rw [hold]
  exact ⟨o,k⟩

#print axioms forecast
#print axioms difference
#print axioms oneMore
#print axioms repeatable
#print axioms blocked
#print axioms withdrawn
#print axioms disputed
#print axioms afterDispute
end NextOpening
