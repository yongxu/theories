import ClockDesk

/-! Three possible sources, and a decision to wait. The recipient can
choose a source. No refusal is treated as a claim that the light is off.
-/
namespace ClockReply
open VoiceOverlap VoiceOrder VoiceSplit BillAction SoloClock OpeningReport
open ClockEyes (File file)
open ClockDesk ClockAction

-- C can combine C's own look and bill, without a copy of B's receipt.
def looked (p : Past) :=
  sees (atC p.world (sign p.world p.early p.agree) p.damage)

theorem contact (p : Past) : looked p = sign p.world p.early p.agree := by
  have h := p.ok
  unfold looked
  cases s : sign p.world p.early p.agree
  · exact (bothSolo (paused h) false).1
  · have u : Valid false p.world := by
      have ds : AskAgain.desk p.world = !p.dark := by
        unfold AskAgain.desk VoicePause.ready
        dsimp only
        rw [h.2.2]
        exact VoiceReturn.signal h.1
      rw [lock,ds] at s
      revert h s
      cases p.dark
      · exact fun w _ => w
      · cases p.early <;> cases p.agree.b <;> exact fun _ bad => Bool.noConfusion bad
    exact atContact (swapped (waiting (entry u p.damage).1 2))

theorem localBit (p : Past) : (looked p || extra p) = eligible p := by
  rw [contact]
  unfold extra eligible
  rw [(ClockCost.accounting p.ok p.early p.agree p.damage).2]
  have e : sign p.world p.early p.agree = (act p.world p.early p.agree p.damage).1 := by
    unfold act
    cases sign p.world p.early p.agree <;> rfl
  rw [e]
  clear e
  obtain ⟨x,d,h,e,v,m⟩ := p
  dsimp only
  cases e
  · rw [(outcomes h v m).2]
    cases v.c <;> rfl
  · rw [(outcomes h v m).1]
    cases !d && v.b && v.a <;> rfl

-- After prior upkeep, C's bill alone suffices on the ambiguous cases.
-- Alternatively B can read the actual lamp, or C can compare clocks
-- if the current ticket and payer are shared. No source sees all three.
inductive Source where | lastC | nowB | timeC
open Source

def clockReply (c : Shift) (a : Ticket) (b : Bool) :=
  if cTime c < aTime a then b else !b

def signal (p : Past) (c : Shift) (a : Ticket) (b : Bool) : Source → Bool
  | lastC => extra p
  | nowB => VoiceReturn.lit (play (start p) c a b).world.pair
  | timeC => clockReply c a b

-- The extra bit from C's bill is not a universal answer. Only the
-- receiver decides whether the current evidence calls for that bit.
theorem useful (p : Past) (c : Shift) (a : Ticket) (b : Bool)
    (need : self (file p c a b) = none) (s : Source) :
    signal p c a b s = label c a b := by
  cases s
  · have hv := bills p
    rw [answerShape] at need
    split at need
    · rename_i k
      have y : p.early = false ∧ eligible p = label c a b := by
        revert k
        cases p.early <;> cases eligible p <;> cases label c a b <;>
          intro e <;> first | exact ⟨rfl,rfl⟩ | exact Bool.noConfusion e
      rw [y.1] at hv
      exact hv.trans y.2
    · exact nomatch need
  · have u := (played (opens p) c a b).1
    exact (VoiceReturn.signal u.1).trans (Bool.not_not _)
  · cases c <;> cases a <;> rfl

abbrev Pick := File → Option Source
abbrev Will := Source → Bool

def ask (r : File) (pick : Pick) :=
  if (self r).isSome then none else pick r

def send (w : Will) (reply : Source → Bool) (s : Source) : Option Bool :=
  if w s then some (reply s) else none

def decision (r : File) (pick : Pick) (w : Will) (reply : Source → Bool) :=
  (self r).orElse fun _ => (ask r pick).bind (send w reply)

theorem answerIff (p : Past) (c : Shift) (a : Ticket) (b : Bool) (pick : Pick) (w : Will) :
    let r := file p c a b
    let result := decision r pick w (signal p c a b)
    result = if (self r).isSome || (pick r).any w then some (label c a b) else none := by
  unfold decision ask
  dsimp only
  cases e : self (file p c a b) with
  | some y =>
    have k := (knows p c a b y e).symm.trans (paid (opens p) c a b).1
    rw [k]
    rfl
  | none =>
    cases pick (file p c a b) with
    | none => rfl
    | some s =>
      change send w (signal p c a b) s = _
      unfold send
      rw [useful p c a b e s]
      rfl

-- One may defer if a later slot was authorized. Waiting preserves the
-- status, not the right to a slot. A refusal to report and a refusal
-- to pay are separate choices. If due now, maintenance is still possible.
theorem defer (p : Past) (c : Shift) (a : Ticket) (b m : Bool) (v : Consent) (n : Nat) :
    let z := wait n (play (start p) c a b).world
    Valid (!(label c a b)) z ∧
    act z (label c a b) v m = outcome (label c a b) v ∧
    act z false v m = (false,1 + v.c.toNat,v.c) ∧
    (conditional z yes m).2 = outcome (label c a b) yes := by
  have u := waiting (played (opens p) c a b).1 n
  have q := outcomes u v m
  refine ⟨u,?_,q.2,(withoutHistory u m).trans ((direct u m).trans ?_)⟩
  · cases e : label c a b
    · exact q.2
    · rw [e] at q
      exact q.1
  · cases label c a b <;> rfl

-- The recipient also controls release after learning the answer.
-- none performs no visit. The proposed time must still be available.
def carryOut (p : Past) (c : Shift) (a : Ticket) (b m : Bool)
    (pick : Pick) (w : Will) (release : Bool) (v : Consent) (n : Nat) : Option Score :=
  let r := file p c a b
  let use := decision r pick w (signal p c a b)
  if release then use.map (fun y => act (wait n (play (start p) c a b).world) y v m) else none

theorem delivered (p : Past) (c : Shift) (a : Ticket) (b m : Bool)
    (pick : Pick) (w : Will) (release : Bool) (v : Consent) (n : Nat) :
    let r := file p c a b
    carryOut p c a b m pick w release v n =
      if release && ((self r).isSome || (pick r).any w) then some (outcome (label c a b) v)
      else none := by
  unfold carryOut
  dsimp only
  rw [answerIff]
  cases release
  · rfl
  · cases (self (file p c a b)).isSome || (pick (file p c a b)).any w
    · rfl
    · exact congrArg some (defer p c a b m v n).2.1

#print axioms contact
#print axioms localBit
#print axioms useful
#print axioms answerIff
#print axioms defer
#print axioms delivered
end ClockReply
