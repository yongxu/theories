import VoiceReturn

/-!
# Can either participant sit out without closing the next opportunity?

F pays for the first visit. After that A stops inviting. B can initiate
an early visit and A can accept. Both moves precede the new damage.
The next two-site repair decision belongs to A. B controls the second
reading. This is a feasibility question, with no preference assumptions.
-/

namespace VoicePause

open Dao.Core.LocalRegeneration Dao.Core.RepairEvidence
open EncounterStart EncounterSuccession VoiceReturn

/-- The first bit is local. The other reading can be silent or encoded.
One decision rule must work on both possible jobs at this same history. -/
def Selects (msg : Bool → Option Bool) : Prop :=
  ∃ judge : Bool → Option Bool → Bool, ∀ mild : Bool,
    let d := fault mild
    let w := judge (first d) (msg (second d))
    Same (step (intervene d w)) (Dao.Core.LocalRegeneration.run .six 2) ∧
    (w = false ↔ recovers d)

/-- No command to abstain on a mild job can also rescue a severe one.
For the converse, decode the second reading and use selectiveRepair. -/
theorem distinguish (msg : Bool → Option Bool) :
    Selects msg ↔ msg false ≠ msg true := by
  constructor
  · rintro ⟨judge,h⟩ eq
    have skip : judge false (msg true) = false := (h true).2.mpr repairSix
    have bad : Same (step (intervene (fault false) (judge false (msg false))))
        (Dao.Core.LocalRegeneration.run .six 2) := (h false).1
    rw [eq,skip] at bad
    exact Bool.noConfusion (show false = true from bad 0)
  · intro h
    let decode (v : Option Bool) := decide (v = msg true)
    have ok (b : Bool) : decode (msg b) = b := by
      cases b
      · exact decide_eq_false h
      · exact decide_eq_true rfl
    refine ⟨fun a v => decideWrite a (decode v),fun mild => ?_⟩
    dsimp only
    rw [ok]
    exact selectiveRepair _

structure Place where
  lines : Pair
  cash : Nat

def Live (s : Place) := ∃ due, Named false due s.lines

/-- The balance is that of the current reader. The lamp belongs to the
line. When gate is false only the advance is required. -/
def ready (gate : Bool) (s : Place) : Bool :=
  match s.cash with
  | 0 => false
  | _+1 => !gate || lit s.lines

def meet (gate : Bool) (s : Place) (offer accept : Bool) :=
  ready gate s && offer && accept

def report (joins : Bool) (send : Bool → Bool) (bit : Bool) : Option Bool :=
  if joins then some (send bit) else none

def Can (gate : Bool) (s : Place) (offer accept : Bool) (send : Bool → Bool) :=
  Selects (report (meet gate s offer accept) send)

theorem conditions (gate : Bool) (s : Place) (offer accept : Bool) (send : Bool → Bool) :
    Can gate s offer accept send ↔
      ready gate s = true ∧ offer = true ∧ accept = true ∧ send false ≠ send true := by
  refine (distinguish _).trans ?_
  unfold meet
  cases ready gate s <;> cases offer <;> cases accept
  all_goals first
    | exact ⟨fun bad => False.elim (bad rfl),fun t => Bool.noConfusion t.1⟩
    | exact ⟨fun bad => False.elim (bad rfl),fun t => Bool.noConfusion t.2.1⟩
    | exact ⟨fun bad => False.elim (bad rfl),fun t => Bool.noConfusion t.2.2.1⟩
    | exact ⟨fun sep => ⟨rfl,rfl,rfl,fun eq => sep (congrArg some eq)⟩,
        fun t eq => t.2.2.2 (Option.some.inj eq)⟩

/-- A real F from two virgin lines, with zero initial cash for B. -/
def start (p q mild : Bool) : Place :=
  let x := opening p q
  ⟨(shift x .invite).lines,(play x .invite mild).reader⟩

theorem funded (p q mild : Bool) :
    let s := start p q mild
    Live s ∧ s.cash = 1 ∧ ready true s = true := by
  have h := opened p q
  have k := (handoff h .invite).1
  have lamp : lit (shift (opening p q) .invite).lines = true := signal k
  refine ⟨⟨false,k⟩,?_,?_⟩
  · unfold start
    dsimp only
    rw [reduce h]
    rfl
  · unfold start ready
    dsimp only
    rw [reduce h]
    exact lamp

/-- At one handoff B can withhold the reading and A can decline.
Even if either party does so, A can still do the original repair. -/
theorem samePlace {gate : Bool} {s : Place} (h : ready gate s = true) :
    Can gate s true true id ∧
    (∀ a send, ¬ Can gate s false a send) ∧
    (∀ b send, ¬ Can gate s b false send) ∧
    (∀ m, Same (result .solo (fault m)) (Dao.Core.LocalRegeneration.run .six 2)) :=
  ⟨(conditions ..).mpr ⟨h,rfl,rfl,fun bad => Bool.noConfusion bad⟩,
   fun _ _ yes => Bool.noConfusion ((conditions ..).mp yes).2.1,
   fun _ _ yes => Bool.noConfusion ((conditions ..).mp yes).2.2.1,
   fun _ => alwaysWrite _⟩

/-- No F. If there is no agreement, A can light just its own line
or also pay for the second light without buying a reading. -/
def apart (s : Place) (keep : Bool) : Place :=
  ⟨hand s.lines (true,keep),s.cash⟩

def joint (s : Place) (mild : Bool) : Place :=
  ⟨(shift s.lines .early).lines,s.cash + (play s.lines .early mild).reader⟩

theorem apartBill {s : Place} (h : Live s) (keep : Bool) :
    Live (apart s keep) ∧ (apart s keep).cash = s.cash ∧
    lit (apart s keep).lines = keep ∧
    (visit s.lines (true,keep)).bill.length = 1 + keep.toNat := by
  obtain ⟨_,ok⟩ := h
  obtain ⟨t,l,b⟩ := aVisit ok keep
  refine ⟨⟨_,t⟩,rfl,l,?_⟩
  rw [b]
  cases keep <;> rfl

theorem jointBill {s : Place} (h : Live s) (mild : Bool) :
    Live (joint s mild) ∧ (joint s mild).cash = s.cash ∧ lit (joint s mild).lines = true := by
  obtain ⟨_,ok⟩ := h
  have t := (handoff ok .early).1
  refine ⟨⟨_,t⟩,?_,signal t⟩
  unfold joint
  dsimp only
  rw [reduce ok]
  rfl

structure Round where
  offer : Bool
  accept : Bool
  mild : Bool

def advance (gate keep : Bool) (s : Place) (r : Round) : Place :=
  if meet gate s r.offer r.accept then joint s r.mild else apart s keep

/-- All legal E visits return the advance. The only new light after a
missed meeting is the one A actually pays for. -/
theorem transition {s : Place} (h : Live s) (one : s.cash = 1)
    (gate keep : Bool) (r : Round) :
    let t := advance gate keep s r
    Live t ∧ t.cash = 1 ∧
    ready gate t = ((!gate || keep) || meet gate s r.offer r.accept) := by
  have go (t : Place) (lamp : Bool) (c : t.cash = s.cash) (l : lit t.lines = lamp) :
      ready gate t = (!gate || lamp) := by
    unfold ready
    rw [c,one,l]
  unfold advance
  cases meet gate s r.offer r.accept
  · obtain ⟨a,c,l,_⟩ := apartBill h keep
    refine ⟨a,c.trans one,(go _ _ c l).trans ?_⟩
    cases gate <;> cases keep <;> rfl
  · obtain ⟨a,c,l⟩ := jointBill h r.mild
    refine ⟨a,c.trans one,(go _ _ c l).trans ?_⟩
    cases gate <;> cases keep <;> rfl

/-- After B declines once, no sequence of later offers and acceptances
changes the answer under a fixed rule. This includes every job sequence. -/
theorem afterPause (p q firstDamage gate keep answer damage : Bool) (later : List Round) :
    let s := start p q firstDamage
    let t := advance gate keep s ⟨false,answer,damage⟩
    let z := later.foldl (advance gate keep) t
    Live z ∧ z.cash = 1 ∧ ready gate z = (!gate || keep) := by
  have rest (x : Place) (h : Live x) (c : x.cash = 1)
      (e : ready gate x = (!gate || keep)) :
      let z := later.foldl (advance gate keep) x
      Live z ∧ z.cash = 1 ∧ ready gate z = (!gate || keep) := by
    induction later generalizing x with
    | nil => exact ⟨h,c,e⟩
    | cons r rs ih =>
      obtain ⟨a,b,t⟩ := transition h c gate keep r
      apply ih _ a b
      rw [t,meet,e]
      cases gate <;> cases keep <;> rfl
  obtain ⟨h,c,_⟩ := funded p q firstDamage
  obtain ⟨a,b,t⟩ := transition h c gate keep ⟨false,answer,damage⟩
  apply rest _ a b
  rw [t,meet]
  cases ready gate (start p q firstDamage) <;> cases gate <;> cases keep <;> rfl

/-- Without changing the physical handoff, waiving the light requirement
permits an E from the dark state. That E actually restores the light. -/
theorem reopen {s : Place} (h : Live s) (c : s.cash = 1) (dark : lit s.lines = false)
    (mild : Bool) :
    ¬ Can true s true true id ∧ Can false s true true id ∧
    ready true (advance false false s ⟨true,true,mild⟩) = true := by
  have off : ready true s = false := by unfold ready; rw [c]; exact dark
  have on : ready false s = true := by unfold ready; rw [c]; rfl
  refine ⟨fun yes => Bool.noConfusion (off.symm.trans ((conditions ..).mp yes).1),
    (samePlace on).1,?_⟩
  obtain ⟨_,b,l⟩ := jointBill h mild
  unfold advance meet
  rw [on]
  change ready true (joint s mild) = true
  unfold ready
  rw [b,c]
  exact l

/-- Give a successor the same physical port. B may keep the unit or
transfer it. A different reader may encode the two readings differently. -/
def successor (s : Place) (give : Bool) : Place :=
  ⟨s.lines,if give then s.cash else 0⟩

theorem replace {s : Place} (one : s.cash = 1) (lamp : lit s.lines = true)
    (give : Bool) (send : Bool → Bool) :
    Can true (successor s give) true true send ↔
      give = true ∧ send false ≠ send true := by
  have e : ready true (successor s give) = give := by
    cases give
    · rfl
    · unfold ready successor
      dsimp only
      rw [one]
      exact lamp
  refine (conditions ..).trans ?_
  rw [e]
  exact ⟨fun h => ⟨h.1,h.2.2.2⟩,fun h => ⟨h.1,rfl,rfl,h.2⟩⟩

#print axioms distinguish
#print axioms conditions
#print axioms funded
#print axioms samePlace
#print axioms apartBill
#print axioms jointBill
#print axioms transition
#print axioms afterPause
#print axioms reopen
#print axioms replace

end VoicePause
