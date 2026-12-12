import VoiceOverlap

/-!
# Who has to know the order?

Only the origin of time, the two roles and the right to use a later
slot are shared. A local start depends on the owner's own booking bit.
An E takes three ticks, an S two. Both jobs must finish, even on 00.
The observer composes the resulting visits. No participant reads both bits.
-/

namespace VoiceOrder

open Dao.Core.LocalRegeneration EncounterTrace EncounterStart EncounterSuccession
open VoiceReturn VoicePause VoiceOverlap

/-- B chooses nobody, A (true) or C (false). Only the recipient
gets a request and its own acceptance bit is the only one used.
Both flags below are collected by the observer, not broadcast. -/
def deals (x : Three) (request : Option Bool) (yesA yesC : Bool) : Bool × Bool :=
  match request with
  | none => (false,false)
  | some true => (meet true ⟨x.pair,x.cash⟩ true yesA,false)
  | some false => (false,meet true ⟨(swap x).pair,x.cash⟩ true yesC)

theorem bookable {x : Three} {d : Bool} (h : Valid d x)
    (request : Option Bool) (yesA yesC : Bool) :
    let signed := deals x request yesA yesC
    Book x signed.1 signed.2 := by
  have a : ready true ⟨x.pair,x.cash⟩ = !d := by
    unfold ready
    dsimp only
    rw [h.2.2]
    exact signal h.1
  have c : ready true ⟨(swap x).pair,x.cash⟩ = !d := a
  have empty : Book x false false :=
    ⟨Nat.zero_le _,fun bad => Bool.noConfusion bad⟩
  cases request with
  | none => exact empty
  | some side =>
    cases side
    · unfold deals
      dsimp only [meet]
      rw [c]
      cases d
      · cases yesC
        · exact empty
        · exact (options h).2.1
      · exact empty
    · unfold deals
      dsimp only [meet]
      rw [a]
      cases d
      · cases yesA
        · exact empty
        · exact (options h).1
      · exact empty

/-- A valid timetable with no additional light. In 00 the solo slots
must not overlap. In 10 and 01 the E must follow the other owner's S.
Both solo slots end in time by the corresponding mixed-case inequality. -/
def Clean (a c : Bool → Nat) (deadline : Nat) :=
  (a false + 2 ≤ c false ∨ c false + 2 ≤ a false) ∧
  c false + 2 ≤ a true ∧ a false + 2 ≤ c true ∧
  a true + 3 ≤ deadline ∧ c true + 3 ≤ deadline

def startA (signed : Bool) := if signed then 4 else 0
def startC (_ : Bool) := 2

theorem seven : Clean startA startC 7 :=
  ⟨Or.inl (by decide),by decide,by decide,by decide,by decide⟩

/-- Whichever S starts second in 00 still takes that slot if the other
owner signs. The other owner's E therefore cannot start before tick 4. -/
theorem bound {a c : Bool → Nat} {d : Nat} (h : Clean a c d) : 7 ≤ d := by
  obtain ⟨order,ca,ac,l,r⟩ := h
  have chain {i j k : Nat} (first : i + 2 ≤ j) (next : j + 2 ≤ k) (endBy : k + 3 ≤ d) :
      7 ≤ d := by
    have t : 2 ≤ j := Nat.le_trans (Nat.le_add_left 2 i) first
    have u : 4 ≤ k := Nat.le_trans (Nat.add_le_add_right t 2) next
    exact Nat.le_trans (Nat.add_le_add_right u 3) endBy
  exact order.elim (fun e => chain e ca l) (fun e => chain e ac r)

/-- No work during a gap. Advance all three lines. -/
def pause (x : Three) : Three :=
  ⟨(step x.pair.1,step x.pair.2),step x.other,x.cash⟩

theorem paused {d : Bool} {x : Three} (h : Valid d x) : Valid d (pause x) := by
  obtain ⟨⟨⟨_,b⟩,⟨_,a⟩,n⟩,⟨_,c⟩,coin⟩ := h
  exact ⟨⟨⟨_,idle b⟩,⟨_,idle a⟩,n⟩,⟨_,idle (due := false) (m := false) c⟩,coin⟩

/-- Evaluate in chronological order. No gap between the two jobs.
When A starts at 4, C starts at 2 after two idle ticks. -/
def timed (x : Three) (a c : Bool) :=
  if startA a < startC c then finish x a c
  else swap (finish (swap (pause (pause x))) c a)

theorem localOrder {x : Three} (h : Valid false x) {a c : Bool} (ok : Book x a c) :
    Valid (!(a || c)) (timed x a c) := by
  cases a
  · exact closed h ok
  · cases c
    · have k := swapped (paused (paused h))
      exact swapped (closed k (options k).2.1)
    · exact False.elim ((options h).2.2.2 ok)

/-- The first agreement may use either owner. Switching from C to A
requires no change to C's start. -/
theorem change {x : Three} (h : Valid false x) :
    Book x false true ∧ Book (timed x false true) true false ∧
    Valid false (timed (timed x false true) true false) := by
  have u := (options h).2.1
  have v := localOrder h u
  have t := (options v).1
  exact ⟨u,t,localOrder v t⟩

theorem blocked {x : Three} (h : Valid true x) {a c : Bool} (ok : Book x a c) :
    a = false ∧ c = false := by
  have off : lit x.pair = false := signal h.1
  have no (yes : (a || c) = true) : False := Bool.noConfusion (off.symm.trans (ok.2 yes))
  cases a <;> cases c
  · exact ⟨rfl,rfl⟩
  all_goals exact False.elim (no rfl)

/-- When no E is agreed the last owner is C. This observation is from
the existing plan: after C's primary contact, before C strikes B. -/
def sees (y : Three) := right (turn (order true y.pair) true false).2

theorem atContact {y : Three} {d : Bool} (h : Valid d y) : sees y = !d :=
  signal (paused h).1

/-- An expressly allowed extra write on C's solo visit. It neither
charges the reader nor obtains the reader's observation. -/
def closeSolo (y : Three) (pay : Bool) : Three :=
  ⟨hand y.pair (true,pay),step (step y.other),y.cash⟩

theorem lastSolo {y : Three} {d : Bool} (h : Valid d y) (pay : Bool) :
    Valid (!pay) (closeSolo y pay) ∧
    (visit y.pair (true,pay)).bill.length = 1 + pay.toNat := by
  obtain ⟨t,_,e⟩ := aVisit h.1 pay
  refine ⟨⟨t,(paused (paused h)).2.1,h.2.2⟩,?_⟩
  rw [e]
  cases pay <;> rfl

/-- With C solo at tick 2, the two possibilities are a completed A solo,
or A still waiting for tick 4. The same local read separates them. -/
def beforeC (x : Three) (a : Bool) :=
  if a then swap (pause (pause x)) else swap (work x false)

theorem localRead {x : Three} (h : Valid false x) (a : Bool) :
    sees (beforeC x a) = a := by
  cases a
  · exact atContact (swapped (worked h false).1)
  · exact atContact (swapped (paused (paused h)))

/-- Both decline. Even an already dark state can be reopened.
In this branch there are no wages or locked reader funds. -/
theorem bothSolo {x : Three} {d : Bool} (h : Valid d x) (pay : Bool) :
    let y := beforeC x false
    sees y = false ∧ Valid (!pay) (swap (closeSolo y pay)) ∧
    (visit y.pair (true,pay)).bill.length = 1 + pay.toNat := by
  have k := swapped (worked h false).1
  have z := lastSolo k pay
  exact ⟨atContact k,swapped z.1,z.2⟩

/-- Controlled change: allow one additional maintenance write on
a last solo. Keep booking information local. A always starts at 0,
C starts at 2 if signed and 3 otherwise. In 00 there is one idle tick. -/
def shortC (signed : Bool) := if signed then 2 else 3

def waitingC (x : Three) (a : Bool) :=
  if a then swap (work x true) else pause (swap (work x false))

def short (x : Three) (a c pay : Bool) : Three :=
  if c then finish x a true else
  let y := swap (closeSolo (waitingC x a) pay)
  -- Only A could have booked an E here. C's S has no B bill or wage.
  { y with cash := x.cash - (shift x.pair (kind a)).b + wage (kind a) }

theorem five {x : Three} (h : Valid false x) {a c : Bool} (ok : Book x a c) (pay : Bool) :
    (if a then 3 else 2) ≤ shortC c ∧ shortC c + (if c then 3 else 2) = 5 ∧
    Valid (!(c || pay)) (short x a c pay) := by
  have gap : (if a then 3 else 2) ≤ shortC c := by
    cases a <;> cases c
    · decide
    · decide
    · decide
    · exact False.elim ((options h).2.2.2 ok)
  refine ⟨gap,by cases c <;> rfl,?_⟩
  cases c
  · have k : Valid (!a) (waitingC x a) := by
      cases a
      · exact paused (swapped (worked h false).1)
      · exact swapped (worked h true).1
    have z := swapped (lastSolo k pay).1
    refine ⟨z.1,z.2.1,?_⟩
    change x.cash - (shift x.pair (kind a)).b + wage (kind a) = 1
    rw [(worked h a).2,h.2.2]
    cases a <;> rfl
  · exact closed h ok

#print axioms bookable
#print axioms seven
#print axioms bound
#print axioms paused
#print axioms localOrder
#print axioms change
#print axioms blocked
#print axioms atContact
#print axioms lastSolo
#print axioms localRead
#print axioms bothSolo
#print axioms five

end VoiceOrder
