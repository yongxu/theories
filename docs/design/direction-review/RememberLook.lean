import BillAction

/-!
A reader can be wrong without its choice producing a distinguishing bill.
A owner's own look, after the choice is locked, can correct the forecast.
Only future visits can supply additional observations.
-/
namespace RememberLook
open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal
open EncounterStart EncounterSuccession VoiceReturn VoiceOverlap VoiceOrder VoiceSplit
open LearnContact AskAgain BillAction

-- If C was asked to maintain, no offer was made. A starts solo at 1.
-- Its first look after the primary contact is available before the check.
def late (z : Three) := sees (pause z)
def kept (z : Three) := swap (closeSolo (beforeC (pause z) false) true)

theorem report {z : Three} {d : Bool} (h : Valid d z) :
    late z = !d ∧ Valid false (kept z) ∧
    act z false yes false = (false,2,true) :=
  ⟨atContact (paused h),(bothSolo (paused h) true).2.1,(outcomes h yes false).2⟩

-- Even the observed bill, participation and new eligibility after
-- paying are insufficient. The later local report is a separate channel.
theorem erased {x : Three} (h : Valid false x) (v : Consent) (m : Bool) :
    let a := after x unseen
    let b := crossed x false
    act a false v m = act b false v m ∧ late a = false ∧ late b = true := by
  have u := regimes h false
  exact ⟨(outcomes u.2.1 v m).2.trans (outcomes u.2.2.1 v m).2.symm,
    (report u.2.1).1,(report u.2.2.1).1⟩

-- Three unlabelled bits per owner, from the two existing look operations:
-- own and other right at the first look, other right at the second.
-- Neither phase, timestamp nor a completed job's status is sent.
abbrev Bits := Bool × Bool × Bool
def eyesAt (z : Three) : Bits :=
  let y := turn (order true z.pair) true false
  (right y.1,right y.2,right (turn y false true).2)

theorem observations {z : Three} {d : Bool} (h : Valid d z) :
    eyesAt z = (true,!d,false) := by
  obtain ⟨p,k⟩ := h.1.2.1
  obtain ⟨q,t⟩ := h.1.1
  have a : right (hit z.pair.2) = true := by
    have j : Same (hit z.pair.2) (once (!p)) := post k
    unfold right
    rw [j 1,j 2]
    cases p <;> rfl
  have b : right (hit (step z.pair.1)) = false := by
    have j : Same (hit (step z.pair.1)) (twice (!!q)) := post (idle t)
    unfold right
    rw [j 1,j 2]
    cases q <;> rfl
  change (right (hit z.pair.2),sees z,right (hit (step z.pair.1))) = _
  rw [a,atContact h,b]

-- Addressing by role is supplied. A second control below keeps the
-- very same probes but addresses them by name.
def six (p s : Bits) : Panel := (p.1,p.2.1,p.2.2,s.1,s.2.1,s.2.2)
def togetherFirst (x : Three) (m : Bool) :=
  six (eyesAt (enter x m).lines) (eyesAt (swap (work x true)))
def inserted (x : Three) (m : Bool) :=
  six (eyesAt (middle x m).lines) (eyesAt (swap (enter x m).lines))
def namedSwap (x : Three) (m : Bool) :=
  six (eyesAt (swap (enter x m).lines)) (eyesAt (middle x m).lines)

def on : Bits := (true,true,false)
def off : Bits := (true,false,false)

theorem panels {x : Three} (h : Valid false x) (m : Bool) :
    togetherFirst x m = six on on ∧ inserted x m = six off on ∧
    namedSwap x m = six on off := by
  have b := (entry h m).1
  have k : Valid true (middle x m).lines := (solo b).1
  unfold togetherFirst inserted namedSwap
  rw [observations b,observations (swapped (worked h true).1),
    observations k,observations (swapped b)]
  exact ⟨rfl,rfl,rfl⟩

-- The old procedure is run without any edits. Failure of all three
-- previous encodings opens the six local readings for future examples.
structure Memory where
  oldData : Data
  extra : List Receipt
  force : Bool

def looking (s : Memory) := s.force || (choose s.oldData).1.isNone
def rule (s : Memory) := (learn s.extra).getD []
def mask (s : Memory) : List Pin :=
  if looking s then
    let used := pins.filter fun k => (rule s).any fun c => c.any fun l => l.1 == k
    if used.isEmpty then pins else used
  else []

def record (s : Memory) (p : Panel) :=
  (mask s).map fun k => (k,readPin p k)
abbrev Note := List (Pin × Bool)

def useNote (s : Memory) (i : Input) (note : Note) : Bool :=
  if looking s then
    (rule s).any fun c => c.all fun l => note.contains l
  else propose s.oldData i

-- Public default on a failed fit is unchanged. A missed report adds no
-- label. Incomplete notes are never padded into six-bit training rows.
def receive (s : Memory) (i : Input) (note : Note) (r : Option Bool) : Memory :=
  match r with
  | none => s
  | some b =>
    if looking s then
      if pins.all (fun k => note.any (fun l => l.1 == k)) then
        let get := fun k => note.any fun l => l.1 == k && l.2
        let p := (get .oldRight,get .oldSide,get .event,get .nowRight,get .nowSide,get .prior)
        ⟨s.oldData,s.extra ++ [(p,b)],s.force⟩
      else s
    else ⟨s.oldData ++ [⟨i,b⟩],s.extra,s.force⟩

-- Both histories start the same job first. All the decisions in this
-- calibration sequence really request a write by C (proved below).
-- Feedback is delivered only AFTER a maintenance proposal is committed.
def pick (s : Memory) (i : Input) (p : Panel) := useNote s i (record s p)
def update (s : Memory) (i : Input) (p : Panel) (r : Option Bool) :=
  receive s i (record s p) (if pick s i p then none else r)

def dataAt (x : Three) (split : Bool) :=
  if split then splitInput x else intactInput x
def photos (x : Three) (split : Bool) :=
  if split then inserted x false else togetherFirst x false
def ending (x : Three) (split : Bool) :=
  if split then crossed x false else after x unseen

structure Move where
  early : Bool
  note : Note
  score : Score
  next : Three
  state : Memory

def advance (s : Memory) (x : Three) (split deliver : Bool) : Move :=
  let i := dataAt x split
  let p := photos x split
  let z := ending x split
  let a := pick s i p
  let next := if sign z a yes then endJob (insert (enter z false) 2 0)
    else swap (closeSolo (beforeC (pause z) false) (!a))
  ⟨a,record s p,act z a yes false,next,
   update s i p (if deliver then some (late z) else none)⟩

def common : Input := ⟨true,false,true,true⟩

private theorem inputs {x : Three} (h : Valid false x) (b : Bool) :
    dataAt x b = common ∧ photos x b = six (if b then off else on) on ∧
    Valid (!b) (ending x b) := by
  have j := congrArg Mark.seen (actual h (r := unseen) (options h).1 false false)
  have i : intactInput x = common := j
  have k := regimes h false
  cases b
  · exact ⟨i,(panels h false).1,k.2.1⟩
  · exact ⟨(ambiguous h).1.symm.trans i,(panels h false).2.1,k.2.2.1⟩

-- Small executable reduction of one step, justified by the physical
-- history. The case label b is NOT a datum delivered to the reader.
def observation (b : Bool) := six (if b then off else on) on
def revise (s : Memory) (b deliver : Bool) :=
  update s common (observation b) (if deliver then some b else none)

theorem stepResult {x : Three} (h : Valid false x) (s : Memory) (b deliver : Bool)
    (abstain : pick s common (observation b) = false) :
    let z := advance s x b deliver
    z.early = false ∧ z.note = record s (observation b) ∧
    z.score = (false,2,true) ∧ Valid false z.next ∧ z.state = revise s b deliver := by
  obtain ⟨i,p,t⟩ := inputs h b
  have r := report t
  have l : late (ending x b) = b := r.1.trans (Bool.not_not b)
  change photos x b = observation b at p
  unfold advance
  dsimp only
  rw [i,p,abstain,l]
  exact ⟨rfl,rfl,r.2.2,r.2.1,rfl⟩

def base : Memory := ⟨ledger ++ [reversed],[],false⟩
def first (send : Bool) := revise base true send
def second (send : Bool) := revise (first send) false true
def third (send : Bool) := revise (second send) true true

theorem timeline (send : Bool) :
    pick base common (observation true) = false ∧
    pick (first send) common (observation false) = false ∧
    pick (second send) common (observation true) = false ∧
    mask base = [] ∧ mask (first send) = (if send then pins else []) ∧
    mask (second send) = (if send then pins else []) := by
  cases send <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem learned :
    (choose (first true).oldData).1 = none ∧
    (third true).extra = [(observation false,false),(observation true,true)] ∧
    learn (third true).extra = some [[(.oldSide,false)]] ∧
    mask (third true) = [.oldSide] ∧
    (choose (third false).oldData).1 = none ∧
    (third false).extra = [] ∧ mask (third false) = pins := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Run the three calibration pairs on the real end states. Each action
-- leaves the opening for the next visit. Only the first message varies.
def program (x : Three) : Memory := ⟨changed x,[],false⟩

def path (x : Three) (send : Bool) :=
  let a := advance (program x) x true send
  let b := advance a.state a.next false true
  advance b.state b.next true true

def physical (x : Three) := kept (ending (kept (ending (kept (ending x true)) false)) true)

theorem pathResult {x : Three} (h : Valid false x) (send : Bool) :
    Valid false (path x send).next ∧ (path x send).state = third send ∧
    (path x send).next = physical x := by
  have seed : program x = base := by
    unfold program changed
    rw [(replay h).1,(replay h).2]
    rfl
  have t := timeline send
  have one {y : Three} (u : Valid false y) {s m : Memory} (e : s = m)
      (b pass : Bool) (no : pick m common (observation b) = false) :
      Valid false (advance s y b pass).next ∧
        (advance s y b pass).state = revise m b pass ∧
        (advance s y b pass).next = kept (ending y b) := by
    subst s
    have t := (stepResult u m b pass no).2.2.2
    have e : pick m (dataAt y b) (photos y b) = false := by
      obtain ⟨i,p,_⟩ := inputs u b
      rw [i,p]
      exact no
    refine ⟨t.1,t.2,?_⟩
    unfold advance
    dsimp only
    rw [e]
    rfl
  have a := one h seed true send t.1
  have b := one a.1 (show _ = first send from a.2.1) false true t.2.1
  have c := one b.1 (show _ = second send from b.2.1) true true t.2.2.1
  refine ⟨c.1,c.2.1,c.2.2.trans ?_⟩
  rw [b.2.2,a.2.2]
  rfl

-- No early message, but authorize the two full notes anyway. Check the
-- model and actions, not merely that the resulting inputs look similar.
def forced : Memory := { base with force := true }
def paired : Memory := revise (revise forced false true) true true

theorem earlyLogging :
    pick forced common (observation false) = false ∧
    pick (revise forced false true) common (observation true) = false ∧
    mask forced = pins ∧ mask (revise forced false true) = pins ∧
    paired.extra = (third true).extra ∧ mask paired = mask (third true) ∧
    mask (update base common (observation true) (some false)) = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem choice (i : Input) (p : Panel) :
    pick (third true) i p = !(p.2.1) ∧
    pick (third false) i p = false ∧ pick paired i p = !(p.2.1) := by
  rcases p with ⟨a,b,c,d,e,f⟩
  cases b <;> exact ⟨rfl,rfl,rfl⟩

-- Switch both the partner (now C) and the injury. Entry is still
-- followed by a solo visit and then the partner's close. The owner
-- swap is undone at settlement. Neither prediction gets the future bill.
def another (z : Three) := swap (crossed (swap z) true)
def suggested (s : Memory) (z : Three) (i : Input) :=
  pick s i (inserted (swap z) true)

theorem transferToC {z : Three} (h : Valid false z) (i : Input) :
    Valid false (another z) ∧
    suggested (third true) z i = true ∧
    suggested (third false) z i = false ∧
    pick (third true) i (namedSwap (swap z) true) = false := by
  have t := panels (swapped h) true
  unfold suggested
  rw [t.2.1,t.2.2,(choice ..).1,(choice ..).2.1,(choice ..).1]
  exact ⟨swapped (regimes (swapped h) true).2.2.1,rfl,rfl,rfl⟩

theorem actions {x : Three} (h : Valid false x) (send : Bool) (i : Input)
    (v : Consent) (m : Bool) :
    let z := path x send
    act (another z.next) (suggested z.state z.next i) v m =
      if send then
        if v.b && v.a then (true,1,true) else (false,1,false)
      else (false,1 + v.c.toNat,v.c) := by
  have r := pathResult h send
  have t := transferToC r.1 i
  dsimp only
  rw [r.2.1]
  cases send
  · rw [t.2.2.1]
    exact (outcomes t.1 v m).2
  · rw [t.2.1]
    exact (outcomes t.1 v m).1

-- A constant invitation ties on the new split but loses eligibility on
-- the intact control. The selected bit and a timely lamp work on both.
theorem wholeControl {z : Three} (h : Valid false z) (i : Input) (m : Bool) :
    let t := swap (after (swap z) unseen)
    let a := pick (third true) i (togetherFirst (swap z) true)
    act t a yes m = (false,2,true) ∧ act t true yes m = (false,1,false) ∧
    a = lit t.pair := by
  have j := swapped (regimes (swapped h) true).2.1
  dsimp only
  rw [(panels (swapped h) true).1,(choice ..).1,signal j.1]
  exact ⟨(outcomes j yes m).2,(outcomes j yes m).1,rfl⟩

#print axioms wholeControl
#print axioms receive
#print axioms report
#print axioms erased
#print axioms observations
#print axioms panels
#print axioms stepResult
#print axioms timeline
#print axioms learned
#print axioms pathResult
#print axioms earlyLogging
#print axioms choice
#print axioms transferToC
#print axioms actions
end RememberLook
