import RememberLook

/-! A single request. The old reader remembers two role-indexed notes.
The comparison changes the recording contract at collection time. -/
namespace ChooseTrial
open Dao.Core.LocalRegeneration EncounterStart EncounterSuccession VoiceReturn
open VoiceOverlap VoiceOrder VoiceSplit AskAgain BillAction LearnContact RememberLook

abbrev DataSet := List Receipt
def old : DataSet := (third true).extra
def fits (f : Panel → Bool) (d : DataSet) :=
  ∀ p b, (p,b) ∈ d → f p = b

-- Neither renaming the owners, nor changing damage, creates a third
-- pattern. This concerns every Boolean decoder of the retained panel,
-- not just the following syntax or the rule fitted in the previous round.
theorem exhausted {x : Three} (h : Valid false x) (m : Bool)
    (f : Panel → Bool) (ok : fits f old) :
    f (togetherFirst x m) = false ∧ f (inserted x m) = true ∧
    f (togetherFirst (swap x) m) = false ∧ f (inserted (swap x) m) = true := by
  have e : old = [(six on on,false),(six off on,true)] := learned.2.1
  unfold fits at ok
  rw [e] at ok
  have a := ok _ _ (.head _)
  have b := ok _ _ (.tail _ (.head _))
  have u := panels h m
  have v := panels (swapped h) m
  rw [u.1,u.2.1,v.1,v.2.1]
  exact ⟨a,b,a,b⟩

-- Independent comparison: both recorded owners were A-partner, C-solo.
-- The keeper retains these notes by NAME and two replay permissions.
-- The program sees row numbers, readings and feedback, not script content.
def synced (x : Three) : DataSet :=
  let y := kept (ending x true)
  let z := kept (ending y false)
  [(togetherFirst y false,late (ending y false)),
   (inserted z false,late (ending z true))]

theorem collection {x : Three} (h : Valid false x) : synced x = old := by
  have u := (report (regimes h false).2.2.1).2.1
  have v := (report (regimes u false).2.1).2.1
  have align (a b : Three) (u : Valid false a) (v : Valid false b) :
      [(togetherFirst a false,late (after a unseen)),
       (inserted b false,late (crossed b false))] = old := by
    rw [(panels u false).1,(panels v false).2.1,
      (report (regimes u false).2.1).1,(report (regimes v false).2.2.1).1]
    exact learned.2.1.symm
  exact align _ _ u v

abbrev Atom := Pin × Bool
abbrev Guess := Atom × Atom
def literals : List Atom := pins.flatMap fun p => [(p,false),(p,true)]
def pool : List Guess := literals.flatMap fun a => literals.map fun b => (a,b)
def test (g : Guess) (p : Panel) :=
  readPin p g.1.1 == g.1.2 || readPin p g.2.1 == g.2.2

def filterBy (gs : List Guess) (d : DataSet) :=
  gs.filter fun g => d.all fun r => test g r.1 == r.2
def candidates (d : DataSet) := filterBy pool d
def disagree (gs : List Guess) (p : Panel) :=
  gs.any (fun g => test g p) && gs.any (fun g => !test g p)
def offer (gs : List Guess) (p : Panel) := !gs.isEmpty && gs.all (fun g => test g p)

-- First bit selects the stored ticket. Second requests the other pairing.
abbrev Request := Bool × Bool
def menu : List Request :=
  [(false,false),(false,true),(true,false),(true,true)]
def exchange : Panel → Panel
  | (a,b,c,d,e,f) => (d,e,f,a,b,c)
def preview (p q : Panel) (r : Request) :=
  let row := if r.1 then q else p
  if r.2 then exchange row else row

def select (d : DataSet) : Option Request :=
  d.casesOn none fun a rest =>
    rest.casesOn none fun b tail =>
      if tail.isEmpty then
        let gs := candidates d
        menu.find? fun r => disagree gs (preview a.1 b.1 r)
      else none

-- Explicit normal form of the surviving ordered pairs. It appears only
-- in the verification, never in the generation or choice of a request.
open Pin
def list11 : List Guess :=
  [((oldRight,false),(oldSide,false)),
   ((oldSide,false),(oldRight,false)),((oldSide,false),(oldSide,false)),
   ((oldSide,false),(event,true)),((oldSide,false),(nowRight,false)),
   ((oldSide,false),(nowSide,false)),((oldSide,false),(prior,true)),
   ((event,true),(oldSide,false)),((nowRight,false),(oldSide,false)),
   ((nowSide,false),(oldSide,false)),((prior,true),(oldSide,false))]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem generated : pool.length = 144 ∧ candidates old = list11 := by
  unfold old
  rw [learned.2.1]
  exact ⟨rfl,rfl⟩

theorem selection :
    let gs := candidates old
    let pair := preview (six on on) (six off on)
    menu.map (fun r => disagree gs (pair r)) = [false,false,false,true] ∧
    select old = some (true,true) ∧
    (gs.filter (fun g => test g (pair (true,true)))).length = 2 ∧
    (gs.filter (fun g => !test g (pair (true,true)))).length = 9 := by
  have e : old = [(six on on,false),(six off on,true)] := learned.2.1
  dsimp only
  rw [generated.2]
  have pick : select old = some (true,true) := by
    have t := generated.2
    rw [e] at t
    rw [e]
    unfold select
    rw [t]
    rfl
  exact ⟨rfl,pick,rfl,rfl⟩

-- The dispatcher resolves an opaque replay request. The reader cannot
-- use the next panel or the report until the script has actually run.
def orient (change : Bool) (z : Three) := if change then swap z else z
def done (z : Three) (r : Request) :=
  orient r.2 (ending (orient r.2 z) r.1)
def observed (z : Three) (r : Request) : Panel :=
  let p := photos (orient r.2 z) r.1
  if r.2 then exchange p else p

theorem runs {z : Three} (h : Valid false z) (r : Request) :
    observed z r = preview (six on on) (six off on) r ∧
    Valid (!r.1) (done z r) := by
  obtain ⟨a,b⟩ := r
  cases b
  · cases a
    · exact ⟨(panels h false).1,(regimes h false).2.1⟩
    · exact ⟨(panels h false).2.1,(regimes h false).2.2.1⟩
  · have y := swapped h
    cases a
    · exact ⟨congrArg exchange (panels y false).1,swapped (regimes y false).2.1⟩
    · exact ⟨congrArg exchange (panels y false).2.1,swapped (regimes y false).2.2.1⟩

-- The three paid visit bills of the two jobs, in partner, B, solo order.
def bills (z : Three) (r : Request) : Nat × Nat × Nat :=
  let y := orient r.2 z
  let b := if r.1 then splitBills y false false
    else AskAgain.bills y unseen false false
  (b.1.2.1,b.1.2.2,b.2.2.1)

theorem prices {z : Three} (h : Valid false z) (r : Request) :
    bills z r = (2,1,1) ∧ act (done z r) false yes false = (false,2,true) ∧
    (visit (pause (done z r)).pair (true,false)).bill.length = 1 ∧
    Valid false (kept (done z r)) := by
  have v := (runs h r).2
  have y : Valid false (orient r.2 z) := by
    unfold orient
    split
    · exact swapped h
    · exact h
  refine ⟨?_,(report v).2.2,(lastSolo (paused v) false).2,(report v).2.1⟩
  unfold bills
  dsimp only
  rw [← sameBills y,ite_self]
  have t := handoff y.1 .early
  have s := handoff (swapped (worked y true).1).1 .solo
  exact Prod.ext t.2.1 (Prod.ext t.2.2 s.2.1)

structure Trial where
  world : Three
  live : List Guess

-- Each participant can veto either part before anything is dispatched.
-- The only update is with a fresh note AND A's delayed report.
def attempt (d : DataSet) (z : Three) (request : Option Request)
    (v : Consent) (heard : Bool) : Trial :=
  let gs := candidates d
  match request with
  | none => ⟨z,gs⟩
  | some r =>
    if v.a && v.b && v.c then
      let y := done z r
      ⟨kept y,if heard then filterBy gs [(observed z r,late y)] else gs⟩
    else ⟨z,gs⟩

theorem refusal (d : DataSet) (z : Three) (v : Consent) (heard : Bool)
    (no : (v.a && v.b && v.c) = false) :
    attempt d z (select d) v heard = ⟨z,candidates d⟩ := by
  unfold attempt
  cases select d
  · rfl
  · rw [no]
    rfl

def two : List Guess :=
  [((oldSide,false),(nowSide,false)),((nowSide,false),(oldSide,false))]

theorem evidence {z : Three} (h : Valid false z) (r : Request) (heard : Bool) :
    let t := attempt old z (some r) yes heard
    Valid false t.world ∧
    t.live = if heard && r.1 && r.2 then two else list11 := by
  have v := runs h r
  have j := report v.2
  have eq : late (done z r) = r.1 := j.1.trans (Bool.not_not r.1)
  refine ⟨j.2.1,?_⟩
  unfold attempt
  dsimp only
  rw [generated.2,v.1,eq]
  rcases r with ⟨a,b⟩
  cases heard <;> cases a <;> cases b <;> rfl

-- One further job with C as partner. Change the injury, and introduce
-- one idle tick on EACH side of A's solo visit. The retained sample
-- is used exactly as in VoiceSplit, regardless of the waits.
def nextJob (z : Three) := insert (enter (swap z) true) 1 1
def target (z : Three) := swap (endJob (nextJob z))
def window (z : Three) :=
  six (eyesAt (swap (wait 1 (enter (swap z) true).lines))) (eyesAt (nextJob z).lines)

theorem nextRead {z : Three} (h : Valid false z) :
    Valid false (target z) ∧ window z = six on off := by
  have a := waiting (entry (swapped h) true).1 1
  have c : Valid true (nextJob z).lines := waiting (solo a).1 1
  refine ⟨swapped (between (swapped h) true 1 1).2.2.2.2.2.1,?_⟩
  unfold window
  rw [observations (swapped a),observations c]
  rfl

def follow (t : Trial) (v : Consent) (m : Bool) :=
  act (target t.world) (offer t.live (window t.world)) v m

-- All four fixed trials, the same fee and authorization. Taking away
-- A's report does not change the world returned from the trial.
theorem compareTrials {z : Three} (h : Valid false z) (r : Request)
    (heard : Bool) (v : Consent) (m : Bool) :
    let t := attempt old z (some r) yes heard
    follow t v m =
      if heard && r.1 && r.2 then
        if v.b && v.a then (true,1,true) else (false,1,false)
      else (false,1 + v.c.toNat,v.c) := by
  have a := evidence h r heard
  have k := nextRead a.1
  unfold follow
  dsimp only
  rw [a.2,k.2]
  cases heard && r.1 && r.2
  · exact (outcomes k.1 v m).2
  · exact (outcomes k.1 v m).1

-- Start at the actual end of round three, use the synchronized copy
-- made during training and dispatch only the program's chosen request.
def run (x : Three) (heard : Bool) : Trial :=
  let d := synced x
  attempt d (path x true).next (select d) yes heard

theorem effect {x : Three} (h : Valid false x) (m : Bool) :
    (run x true).world = (run x false).world ∧
    follow (run x true) yes m = (true,1,true) ∧
    follow (run x false) yes m = (false,2,true) := by
  unfold run
  dsimp only
  rw [collection h,selection.2.1]
  have t := pathResult h true
  exact ⟨rfl,compareTrials t.1 _ true yes m,compareTrials t.1 _ false yes m⟩

-- The previous role-based rule, the lamp, and C's conditional authority
-- already suffice on this next case. They need no extra trial.
theorem cheaper {z : Three} (h : Valid false z) (i : Input) (m : Bool) :
    let t := target z
    pick (third true) i (exchange (window z)) = true ∧
    act t (lit t.pair) yes m = (true,1,true) ∧
    (conditional t yes m).2 = (true,1,true) := by
  have c := nextRead h
  refine ⟨?_,direct c.1 m,(withoutHistory c.1 m).trans (direct c.1 m)⟩
  rw [c.2,(choice ..).1]
  rfl

-- A stronger control, added at review. A designer who already knows
-- that exchanging owners preserves the answer can copy the old labels.
-- The equality is proved from the world, not inferred from the two notes.
def copied (d : DataSet) := d.map fun r => (exchange r.1,r.2)

theorem copyLabels {z : Three} (h : Valid false z) (a : Bool) (m : Bool) :
    late (done z (a,true)) = late (done z (a,false)) ∧
    filterBy (candidates old) (copied old) = two ∧
    follow ⟨z,filterBy (candidates old) (copied old)⟩ yes m = (true,1,true) := by
  have eq : filterBy (candidates old) (copied old) = two := by
    rw [generated.2]
    unfold old
    rw [learned.2.1]
    rfl
  have c := nextRead h
  refine ⟨(report (runs h (a,true)).2).1.trans
    (report (runs h (a,false)).2).1.symm,eq,?_⟩
  unfold follow
  dsimp only
  rw [eq,c.2]
  exact (outcomes c.1 yes m).1

#print axioms exhausted
#print axioms collection
#print axioms generated
#print axioms selection
#print axioms runs
#print axioms prices
#print axioms refusal
#print axioms evidence
#print axioms nextRead
#print axioms compareTrials
#print axioms effect
#print axioms cheaper
#print axioms copyLabels
end ChooseTrial
