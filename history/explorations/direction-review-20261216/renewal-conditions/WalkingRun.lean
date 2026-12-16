import MovingEdge
import NextNeed

/-!
# Real withdrawals at the moving head

The head starts at 10+d. Step left if a return will need power,
right otherwise. On the second tick, supply the due machine from
under the head. Supply the client from that place if unused, from
the next place otherwise. Step right. Only actual draws affect the
field. The two schedules used in the proof are never fed to the head.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch.Walking

open Crew
open Dao.Core.LocalRegeneration
open ReturnPass (Piece)

structure Cart where
  group : Group
  d : Int

structure Half where
  group : Group
  d : Int
  on : Bool

def prepare (p : Flows) (n : Nat) (g : Group) : Group :=
  ⟨idle g.field,attend g.due false (p.source (clock true n) (2*n)),
    attend g.next false (p.source (!clock true n) (2*n)),
    serve g.client false (p.clientWidth (2*n))⟩

theorem shared (p : Input) (n : Nat) (g : Group) :
    prepare ⟨p,p.widths⟩ n g = Crew.before p n g := by
  simp [prepare,Flows.source,Crew.before]

def depart (p : Flows) (n : Nat) (v : Cart) : Half :=
  ⟨prepare p n v.group,v.d,want v.group.due || askClient v.group.client⟩

def Half.place (z : Half) := if z.on then 9+z.d else 11+z.d
def Half.first (z : Half) := z.on && z.group.field z.place
def Half.a (z : Half) := used z.group.due z.first
def Half.second (z : Half) := z.on && z.group.field (if z.a then z.place+1 else z.place)
def Half.b (z : Half) := draws z.second z.group.client.2
def Half.rest (z : Half) := pick z.group.field z.d z.a z.b

def arriveAt (p : Flows) (n : Nat) (z : Half) : Cart :=
  ⟨⟨idle z.rest,attend z.group.next false (p.source (!clock true n) (2*n+1)),
    attend z.group.due z.first (p.source (clock true n) (2*n+1)),
    serve z.group.client z.second (p.clientWidth (2*n+1))⟩,
    if z.on then z.d else z.d+2⟩

def journey (p : Flows) (h : Bool) : Nat → Cart
  | 0 => ⟨beginAt p.toInput h,0⟩
  | n+1 => arriveAt p n (depart p n (journey p h n))

def stop (p : Flows) (h : Bool) (n : Nat) := depart p n (journey p h n)

theorem steps (p : Flows) (h : Bool) (n : Nat) :
    let z := stop p h n
    z.place = 10+(journey p h n).d + (if z.on then -1 else 1) ∧
      10+(journey p h (n+1)).d = z.place+1 := by
  intro z
  change z.place = 10+z.d+_ ∧ 10+(if z.on then z.d else z.d+2) = z.place+1
  unfold Half.place
  cases z.on <;> simp <;> omega

/-- No intervention other than charges within reach. -/
theorem removed (z : Half) (i : Int) :
    z.rest i = if (z.a || z.b) && (i == z.place) || (z.a && z.b && (i == z.place+1))
      then false else z.group.field i := by
  by_cases t : z.on = true
  · simp only [Half.rest,pick,Half.place,t,↓reduceIte,show 9+z.d+1 = 10+z.d by omega]
    by_cases l : i = 9+z.d
    all_goals cases z.a <;> cases z.b <;> simp [l]
  · have k := Bool.eq_false_iff.mpr t
    have a : z.a = false := by rw [Half.a,Half.first,k]; rfl
    have b : z.b = false := by rw [Half.b,Half.second,k]; rfl
    simp [Half.rest,pick,a,b]

def orders (p : Flows) (n : Nat) :=
  (used (unit p (clock true n) (2*n+1)) true, draws true (model p.toInput (2*n+1)).2)

structure Linked (p : Flows) (h : Bool) (n : Nat) (v : Cart) : Prop where
  holds : Holds h v.group.field v.d
  due : v.group.due = unit p (clock true n) (2*n)
  next : v.group.next = unit p (!clock true n) (2*n)
  third : v.group.client = model p.toInput (2*n)

structure Served (p : Flows) (h : Bool) (n : Nat) (z : Half) : Prop where
  ready : Ready h z.group.field z.d
  due : z.group.due = unit p (clock true n) (2*n+1)
  next : z.group.next = unit p (!clock true n) (2*n+1)
  third : z.group.client = model p.toInput (2*n+1)
  a : z.a = (orders p n).1
  b : z.b = (orders p n).2
  need : z.on = (z.a || z.b)

variable {p : Flows} {h : Bool} {n : Nat} {v : Cart} {z : Half}

theorem grants (r : Ready h z.group.field z.d) :
    z.first = z.on ∧ z.second = z.on := by
  unfold Half.first Half.second Half.place
  cases z.on
  · exact ⟨rfl,rfl⟩
  cases z.a <;> simp [r.both.1,r.both.2,show 9+z.d+1 = 10+z.d by omega]

theorem Linked.pay (l : Linked p h n v) : Served p h n (depart p n v) := by
  let z := depart p n v
  have r : Ready h z.group.field z.d := l.holds.open
  have f : z.group.due = unit p (clock true n) (2*n+1) := by
    rw [pause,← l.due]; rfl
  have g : z.group.client = model p.toInput (2*n+1) := by
    rw [idleClient,← l.third]; rfl
  have c : z.on = (used z.group.due true || draws true z.group.client.2) := by
    rw [f,g,duePredicts,clientPredicts,← l.due,← l.third]; rfl
  have aa : z.a = used z.group.due true := by
    rw [Half.a,(grants r).1,c]
    generalize draws true z.group.client.2 = y
    cases y
    · cases eq : used z.group.due true
      · rfl
      · exact eq
    · rw [Bool.or_true]
  have bb : z.b = draws true z.group.client.2 := by
    rw [Half.b,(grants r).2,c]
    cases eq : draws true z.group.client.2
    · rw [Bool.or_false]
      cases used z.group.due true
      · rfl
      · exact eq
    · rw [Bool.or_true]; exact eq
  refine ⟨r,f,?_,g,aa.trans ?_,bb.trans ?_,?_⟩
  · rw [pause,← l.next]; rfl
  · rw [f]; rfl
  · rw [g]; rfl
  · exact c.trans (show _ = (z.a || z.b) by rw [aa,bb])

theorem Served.link (l : Served p h n z) : Linked p h (n+1) (arriveAt p n z) := by
  have a : used z.group.due z.first = used z.group.due true :=
    l.a.trans (by rw [l.due]; rfl)
  have b : draws z.second z.group.client.2 = draws true z.group.client.2 :=
    l.b.trans (by rw [l.third]; rfl)
  have e (w : Bool) : attend z.group.due z.first w = attend z.group.due true w := by
    unfold used at a
    unfold attend advance
    rw [a]
  have f (w : Bool) : serve z.group.client z.second w = serve z.group.client true w := by
    unfold serve advance
    rw [b]
  constructor
  · dsimp only [arriveAt]
    rw [l.need]
    exact l.ready.handoff _ _
  · dsimp only [arriveAt]
    rw [l.next,clock,rotate]
    cases clock true n <;> rfl
  · dsimp only [arriveAt]
    rw [e,l.due,clock,Bool.not_not,rotate]
    simp
  · dsimp only [arriveAt]
    rw [f,l.third,feedClient]

theorem linked (p : Flows) (h : Bool) (n : Nat) : Linked p h n (journey p h n) := by
  induction n with
  | zero =>
    rw [journey,beginAt,reached,reached,reached]
    exact ⟨start h,rfl,rfl,rfl⟩
  | succ n ih => exact ih.pay.link

theorem served (p : Flows) (h : Bool) (n : Nat) : Served p h n (stop p h n) :=
  (linked _ _ _).pay

theorem answer (p : Flows) (h : Bool) (n : Nat) :
    register (journey p h n).group.field (10+(journey p h n).d) = h :=
  (linked p h n).holds.read

theorem originalPair (u z : Piece) (h : Bool) (p : Flows) (n : Nat) :
    let t := 15+2*n
    let scene := fun i s => { machines u z false h i with line := s }
    let s := (journey p h n).group.field
    let mid := stop p h n
    applyOrder (scene t s) (order false t s) (width t) (width t) =
      scene (t+1) mid.group.field ∧
    applyOrder (scene (t+1) mid.rest) (order false (t+1) mid.rest) (width (t+1)) (width (t+1)) =
      scene (t+2) (journey p h (n+1)).group.field := by
  intro t scene s mid
  exact ⟨fixed u z h t (by dsimp [t]; omega) s,
    fixed u z h (t+1) (by dsimp [t]; omega) mid.rest⟩

#print axioms shared
#print axioms steps
#print axioms removed
#print axioms linked
#print axioms served
#print axioms answer
#print axioms originalPair

end ReturnFuel.Rebuild.Fault.Front.Touch.Walking
