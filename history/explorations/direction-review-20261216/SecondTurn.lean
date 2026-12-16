import QuietTurn

/-! The two lines at the end of one turn start the next. B has a quiet
tick while A's move is unreported. Then exactly one line is contacted.
The two regimes differ ONLY on a dark outcome of a contact with B. -/
namespace SecondTurn
open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal
open LearnContact CarryContact ContactChecks PaidLook QuietTurn

abbrev World := Past × State
def sound (x : World) := good x.1 ∧ onLine x.2
def initial (p : Bool) : World := (startAt false,hand p true)

-- The last routing command is known to A. Its next forecast is generated
-- by the earlier fit, not reset to a correct answer from outside.
def turn (patch : Bool) (x : World) (a send : Bool) : World :=
  (beginAt false (travel x.1.1 (a,0)) (!send),
   if send then finish patch x.2 else step (step x.2))

theorem carryA (patch a send : Bool) {x : World} (h : good x.1) :
    good (turn patch x a send).1 :=
  starts (onward h.1 a) false (!send)

-- A proposal may depend on the entire history of both lines. The pair
-- records A's hidden move and the jointly chosen destination. Both
-- regimes face the same proposal generator, with no secret regime input.
abbrev Plan := World → List World → Bool × Bool

def log (patch : Bool) (f : Plan) (x : World) (past : List World) : Nat → List World
  | 0 => []
  | n+1 =>
    let u := f x past
    let y := turn patch x u.1 u.2
    y :: log patch f y (x::past) n

def legal (f : Plan) (x : World) (past : List World) : Nat → Prop
  | 0 => True
  | n+1 =>
    let u := f x past
    let y := turn false x u.1 u.2
    (u.2 = true → right y.2 = true) ∧ legal f y (x::past) n

private theorem noDifference (x : World) (a send : Bool)
    (ok : send = true → right (turn false x a send).2 = true) :
    turn true x a send = turn false x a send := by
  cases send
  · rfl
  · have h : right (hit (step x.2)) = true := ok rfl
    unfold turn finish
    dsimp only
    rw [h]
    rfl

/-- Every prefix staying within the old contract produces the very same
states, even when the next actions depend on the earlier results. -/
theorem blind (f : Plan) (x : World) (past : List World) (n : Nat)
    (ok : legal f x past n) : log true f x past n = log false f x past n := by
  induction n generalizing x past with
  | zero => rfl
  | succ n ih =>
    rw [log,log]
    rw [noDifference x _ _ ok.1,ih _ _ ok.2]

def gate (s : State) := localFit (trials false) s

theorem reads {s : State} (h : onLine s) : gate s = right (finish false s) :=
  (transfer s).1.trans (bootIff h false false)

-- Same physical outputs as the previous one-shot procedure on its
-- original gate. The A component is now paired with its next forecast.
theorem connection (x : World) (patch a request willing : Bool) :
    let send := request && (willing && gate x.2)
    let y := turn patch x a send
    (runTurn (trials false) patch willing request x.2 (travel x.1.1 (a,0))).2 =
      (y.1.1,y.2) := by
  unfold runTurn turn gate
  dsimp only
  cases request && (willing && localFit (trials false) x.2) <;> rfl

-- A concrete infinite counterexample. Both keep offering. B's reader
-- actually accepts the first time, then declines on the line it inherits.
def repeatOffer : Plan := fun x _ => (false,gate x.2)

theorem allowed (x : World) (h : sound x) (past : List World) (n : Nat) :
    legal repeatOffer x past n := by
  induction n generalizing x past with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun yes => ?_,ih _ ⟨carryA _ _ _ h.1,?_⟩ _⟩
    · change gate x.2 = true at yes
      unfold repeatOffer turn
      dsimp only
      rw [yes]
      exact (reads h.2).symm.trans yes
    · change onLine (if gate x.2 then finish false x.2 else step (step x.2))
      cases gate x.2
      · exact onward (onward h.2 false) false
      · exact onward (onward h.2 false) true

private theorem doubleWait {s : State} {k : Level} {p : Bool} (h : Same s (line k p)) :
    Same (step (step s)) (line k p) := by
  have j : Same (step (step s)) (line k (!!p)) := closed (closed h false) false
  rw [Bool.not_not] at j
  exact j

private theorem first (p : Bool) : Same (initial p).2 (fresh (!p)) :=
  ((oneWrite (m := false) (p := !p) (strikes p).1).2.2 _).mpr rfl

private theorem striking {s : State} {k : Level} {p : Bool} (h : Same s (line k p)) :
    Same (hit (step s)) (line (bump k) p) := by
  have j : Same (hit (step s)) (line (bump k) (!!p)) := closed (closed h false) true
  rw [Bool.not_not] at j
  exact j

def joined (p a : Bool) := turn false (initial p) a true

theorem opening (p a : Bool) :
    sound (initial p) ∧ gate (initial p).2 = true ∧
    turn true (initial p) a true = joined p a ∧
    good (joined p a).1 ∧ Same (joined p a).2 (once (!p)) := by
  have h : Same (initial p).2 (line .new (!p)) := first p
  have light : right (finish false (initial p).2) = true := capacity p true false true
  exact ⟨⟨valid false,_,_,h⟩,(reads ⟨_,_,h⟩).trans light,
    noDifference _ _ _ (fun _ => light),carryA _ _ _ (valid false),striking h⟩

theorem stuck {x : World} {p : Bool} (h : Same x.2 (once p)) (patch a : Bool) :
    gate x.2 = false ∧ Same (turn patch x a false).2 (once p) ∧
    Same (finish false x.2) (twice p) := by
  have u : Same x.2 (line .marked p) := h
  have bad : Same (finish false x.2) (twice p) := striking u
  refine ⟨(reads ⟨_,_,u⟩).trans ?_,doubleWait u,bad⟩
  unfold right
  rw [bad 1,bad 2]
  cases p <;> rfl

-- Re-use the old reader and the old acceptance test at the next request.
-- Being bright now is neither the definition nor a substitute.
def readyAgain (s : State) :=
  gate s = true ∧ right (finish false s) = true

private theorem readyFresh {s : State} {p : Bool} (h : Same s (fresh p)) :
    readyAgain s := by
  have u : Same s (line .new p) := h
  have j : Same (finish false s) (once p) := striking u
  have lit : right (finish false s) = true := by
    unfold right
    rw [j 1,j 2]
    cases p <;> rfl
  exact ⟨(reads ⟨_,_,u⟩).trans lit,lit⟩

private theorem spentDark {s : State} {p : Bool} (h : Same s (twice p)) :
    right s = false := by
  unfold right
  rw [h 1,h 2]
  cases p <;> rfl

-- Even an arbitrary single late addition cannot pass both tests.
-- One point cannot light site 3 after a wait. To pass the old reader,
-- the one write would have to light 3 itself, which fails the next hit.
theorem oneShort {s : State} {p : Bool} (h : Same s (twice p)) :
    ¬ readyAgain s ∧ ∀ i, ¬ readyAgain (addAt s i) := by
  have h0 : right (finish false s) = false :=
    spentDark (p := p) (striking (k := .spent) (p := p) h)
  refine ⟨fun z => Bool.noConfusion (h0.symm.trans z.2),?_⟩
  intro i z
  have off : step (addAt s i) 3 = false := by
    change fire (addAt s i 1) (addAt s i 2) (addAt s i 4) (addAt s i 5) = _
    unfold addAt
    rw [h 1,h 2,h 4,h 5]
    cases i with
    | negSucc n => cases p <;> rfl
    | ofNat n =>
      cases p <;> match n with | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl
  have need := z.1
  unfold gate at need
  rw [(transfer _).2,off,Bool.or_false] at need
  unfold addAt at need
  rw [h 3] at need
  have eq : 3 = i := of_decide_eq_true (by cases p <;> exact need)
  subst i
  have j : Same (addAt s 3) (addAt (twice p) 3) := by
    intro k
    unfold addAt
    rw [h]
  have k : Same (finish false (addAt s 3)) (hit (step (addAt (twice p) 3))) :=
    (j.step.remove [1,2]).step
  have no := z.2
  unfold right at no
  rw [k 1,k 2] at no
  cases p <;> exact Bool.noConfusion no

-- If the old reader is removed, an off-orbit write can beat the bound.
theorem outside :
    let b := addAt (twice false) 1
    right b = true ∧ gate b = false ∧ right (finish false b) = true := by
  dsimp only
  unfold gate
  rw [(transfer _).2]
  exact ⟨rfl,rfl,rfl⟩

-- A separate calibration agreement, never an ordinary successful
-- handoff on the old dark branch. A commits two writes before dispatch.
-- Its early write, when executed, counts towards the same two.
structure Result where
  next : World
  receipt : Option Bool
  early : Nat
  late : Nat

def probe (x : World) (a patch fund consent : Bool) : Result :=
  if fund && consent then
    let y := turn patch x a true
    let lit := right y.2
    let early := patch && !right (hit (step x.2))
    let b := if lit then renew y.2 else renew (renew y.2)
    ⟨(y.1,b),some lit,early.toNat,if lit then 1 else 2⟩
  else ⟨turn patch x a false,none,0,0⟩

theorem veto (x : World) (a patch b : Bool) :
    probe x a patch false b = ⟨turn patch x a false,none,0,0⟩ ∧
    probe x a patch b false = ⟨turn patch x a false,none,0,0⟩ := by
  cases b <;> exact ⟨rfl,rfl⟩

-- One write suffices if the only task is to restore B, skipping the
-- experiment. The difference between the two regimes is then invisible.
theorem skipRepair {x : World} {p : Bool} (h : Same x.2 (once p)) (a patch : Bool) :
    Same (renew (turn patch x a false).2) (fresh p) :=
  ((oneWrite (m := false) (p := p) (stuck h patch a).2.1).2.2 _).mpr rfl

def restored (x : World) (a : Bool) : World :=
  ((turn false x a true).1,renew (renew (hit (step x.2))))

private theorem repair {s : State} {p : Bool} (h : Same s (twice p)) :
    Same (renew s) (once p) ∧ Same (renew (renew s)) (fresh p) := by
  have j : Same (renew s) (once p) :=
    ((oneWrite (m := true) (p := p) h).2.2 _).mpr rfl
  exact ⟨j,((oneWrite (m := false) (p := p) j).2.2 _).mpr rfl⟩

theorem account {x : World} {p : Bool} (h : Same x.2 (once p)) (a patch : Bool) :
    probe x a patch true true =
      ⟨restored x a,some patch,patch.toNat,if patch then 1 else 2⟩ := by
  have spent : Same (hit (step x.2)) (twice p) := (stuck h false a).2.2
  have light : right (renew (hit (step x.2))) = true := by
    have j := (repair spent).1
    unfold right
    rw [j 1,j 2]
    cases p <;> rfl
  unfold probe turn finish
  dsimp only
  rw [spentDark spent]
  cases patch
  · change (⟨(_,if right (hit (step x.2)) then _ else _),some (right (hit (step x.2))),_,
      if right (hit (step x.2)) then 1 else 2⟩ : Result) = _
    rw [spentDark spent]
    rfl
  · change (⟨(_,if right (renew (hit (step x.2))) then _ else _),
      some (right (renew (hit (step x.2)))),_,
      if right (renew (hit (step x.2))) then 1 else 2⟩ : Result) = _
    rw [light]
    rfl

theorem backed {x : World} {p : Bool} (g : good x.1) (h : Same x.2 (once p))
    (a patch : Bool) :
    let z := probe x a patch true true
    z.early + z.late = 2 ∧ z.receipt = some patch ∧
    good z.next.1 ∧ z.next.1.2 = truth x.1 (a,0) ∧
    Same z.next.2 (fresh p) ∧ readyAgain z.next.2 := by
  rw [account h]
  have spent := (stuck h false a).2.2
  have j := (repair spent).2
  exact ⟨by cases patch <;> rfl,rfl,carryA false a true g,
    (resync g.1 false (a,0)).1,j,readyFresh j⟩

-- Candidate models fitted in the two separate calibration settings.
-- Refusal supplies no label. Filtering is fixed by the author.
def possible (s : State) (r : Option Bool) :=
  match r with
  | none => [false,true]
  | some y =>
    let keep := fun m => if localFit (trials m) s == y then [m] else []
    keep false ++ keep true

theorem identify {x : World} {p : Bool} (h : Same x.2 (once p)) (a patch : Bool) :
    possible x.2 none = [false,true] ∧
    possible x.2 (probe x a patch true true).receipt = [patch] := by
  have no : localFit (trials false) x.2 = false := (stuck h false a).1
  have yes : localFit (trials true) x.2 = true := by
    unfold localFit
    rw [fit.2]
    rfl
  rw [account h]
  refine ⟨rfl,?_⟩
  dsimp only [possible]
  rw [no,yes]
  cases patch <;> rfl

-- The next actual unassisted acceptance leaves a once-hit line again.
-- At that point the saved intermediate bit and the fixed rule "copy it"
-- give the same answer about a subsequent offer in a stable regime.
theorem later {x : World} {p : Bool} (g : good x.1) (h : Same x.2 (once p))
    (a b patch : Bool) :
    let z := probe x a patch true true
    let y := turn patch z.next b true
    gate z.next.2 = true ∧ right y.2 = true ∧
    z.receipt = some (right (finish patch y.2)) := by
  have j := backed g h a patch
  have u : Same (probe x a patch true true).next.2 (line .new p) := j.2.2.2.2.1
  have v : Same (hit (step (probe x a patch true true).next.2)) (once p) := striking u
  have w : right (hit (step (probe x a patch true true).next.2)) = true := by
    unfold right
    rw [v 1,v 2]
    cases p <;> rfl
  have k : Same (turn patch (probe x a patch true true).next b true).2 (once p) := by
    unfold turn finish
    dsimp only
    rw [w]
    cases patch <;> exact v
  refine ⟨j.2.2.2.2.2.1,?_,j.2.1.trans ?_⟩
  · unfold right
    rw [k 1,k 2]
    cases p <;> rfl
  · have e := account k b patch
    have l := congrArg Result.receipt e
    exact l.symm

-- A comparison with a late write even after a successful ordinary turn.
-- This can repeat without a single refusal. The extra write still never
-- produces the disputed observation.
theorem continuing {x : World} {p : Bool} (h : Same x.2 (fresh p)) (a patch : Bool) :
    readyAgain x.2 ∧ turn true x a true = turn false x a true ∧
    Same (renew (turn patch x a true).2) (fresh p) := by
  have r := readyFresh h
  have eq := noDifference x a true (fun _ => r.2)
  have j : Same (turn false x a true).2 (once p) :=
    striking (k := .new) (p := p) h
  refine ⟨r,eq,?_⟩
  have k : Same (renew (turn false x a true).2) (fresh p) :=
    ((oneWrite (m := false) (p := p) j).2.2 _).mpr rfl
  cases patch
  · exact k
  · rw [eq]
    exact k

#print axioms continuing
#print axioms carryA
#print axioms blind
#print axioms reads
#print axioms connection
#print axioms allowed
#print axioms opening
#print axioms stuck
#print axioms oneShort
#print axioms outside
#print axioms veto
#print axioms skipRepair
#print axioms account
#print axioms backed
#print axioms identify
#print axioms later
end SecondTurn
