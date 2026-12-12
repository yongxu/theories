import ClockAction

/-!
A sharp bound for arbitrary fixed lists, including repeats and either
advance. The decision may use the entire public transcript and the
new note. Only C's timetable, intermediate states and the future
answer are withheld. All parties consent.
-/
namespace ClockLimit
open VoiceOverlap BillAction SoloClock ClockAction
open Shift Ticket

abbrev Job := Ticket × Bool
abbrev View := Note × Bool

-- Include even the two per-owner bills in each public note. The paid
-- maintenance has identical bills in every case by SoloClock.paid.
def replay (x : Three) (c : Shift) : List Job → Three × List View
  | [] => (x,[])
  | (a,b) :: more =>
    let next := replay (resume x c a b) c more
    (next.1,((play x c a b).note,answer x c a b) :: next.2)

def observation (c : Shift) (q : Job) : View := (note q.2,label c q.1 q.2)

theorem trace {x : Three} (h : Valid false x) (c : Shift) (qs : List Job) :
    Valid false (replay x c qs).1 ∧ (replay x c qs).2 = qs.map (observation c) := by
  induction qs generalizing x with
  | nil => exact ⟨h,rfl⟩
  | cons q qs ih =>
    obtain ⟨a,b⟩ := q
    have p := paid h c a b
    obtain ⟨u,e⟩ := ih p.2.1
    have v : ((play x c a b).note,answer x c a b) = observation c (a,b) :=
      Prod.ext (played h c a b).2 p.1
    refine ⟨u,?_⟩
    rw [replay]
    dsimp only
    rw [v,e]
    rfl

-- Success is measured by actual participation, bill and next eligibility.
def Solves (x : Three) (qs : List Job) (m : Bool) :=
  ∃ f : List View → Ticket → Bool → Note → Bool, ∀ c a b,
    let t := replay x c qs
    let r := play t.1 c a b
    act r.world (f t.2 a b r.note) yes m = outcome (label c a b) yes

-- Choosing early in the dark loses eligibility. Choosing upkeep when
-- lit loses participation and costs C one more write.
theorem rightChoice {x : Three} {l : Bool} (h : Valid (!l) x) (m z : Bool) :
    act x z yes m = outcome l yes ↔ z = l := by
  have p := outcomes h yes m
  cases l <;> cases z
  · exact ⟨fun _ => rfl,fun _ => p.2⟩
  · exact ⟨fun bad => Bool.noConfusion (congrArg (fun r : Score => r.2.2)
      (p.1.symm.trans bad)),fun bad => Bool.noConfusion bad⟩
  · exact ⟨fun bad => Bool.noConfusion (congrArg Prod.fst (p.2.symm.trans bad)),
      fun bad => Bool.noConfusion bad⟩
  · exact ⟨fun _ => rfl,fun _ => p.1⟩

def Covers (qs : List Job) := ∀ a : Ticket, a ∈ qs.map Prod.fst

-- Adjacent schedules agree everywhere except the omitted ticket.
def before : Ticket → Shift | left => s0 | mid => s1 | right => s2
def after : Ticket → Shift | left => s1 | mid => s2 | right => s3

theorem adjacent (a : Ticket) (qs : List Job) :
    a ∈ qs.map Prod.fst ∨
    qs.map (observation (before a)) = qs.map (observation (after a)) := by
  induction qs with
  | nil => exact .inr rfl
  | cons q qs ih =>
    obtain ⟨t,b⟩ := q
    have alt : a = t ∨ observation (before a) (t,b) = observation (after a) (t,b) := by
      cases a <;> cases t <;> first | exact .inl rfl | exact .inr rfl
    rcases alt with e|e
    · cases e
      exact .inl (.head _)
    rcases ih with i|i
    · exact .inl (.tail _ i)
    · right
      rw [List.map_cons,List.map_cons,e,i]

private theorem necessary {x : Three} (h : Valid false x) {qs : List Job} {m : Bool}
    (good : Solves x qs m) : Covers qs := by
  obtain ⟨f,g⟩ := good
  intro a
  have key (c : Shift) :
      f (qs.map (observation c)) a false (note false) = label c a false := by
    obtain ⟨v,e⟩ := trace h c qs
    obtain ⟨p,w⟩ := played v c a false
    have z := (rightChoice p m _).mp (g c a false)
    rw [e,w] at z
    exact z
  rcases adjacent a qs with i|same
  · exact i
  · have p := key (before a)
    rw [same,key] at p
    cases a <;> exact Bool.noConfusion p

-- For the upper bound even a handwritten rule and one observation at
-- that time suffice, provided the change of payer is understood.
def lookup (a : Ticket) (b : Bool) : List Job → List View → Bool
  | (t,p)::qs, v::vs =>
    if aTime a == aTime t then (if b == p then v.2 else !v.2)
    else lookup a b qs vs
  | [],_ => false
  | _::_,[] => false

private theorem recovered (a : Ticket) (b : Bool) (qs : List Job) (c : Shift)
    (i : a ∈ qs.map Prod.fst) :
    lookup a b qs (qs.map (observation c)) = label c a b := by
  induction qs with
  | nil => exact nomatch i
  | cons q qs ih =>
    obtain ⟨t,p⟩ := q
    rw [List.map_cons,lookup]
    cases eq : aTime a == aTime t
    · cases i with
      | head => cases t <;> exact Bool.noConfusion eq
      | tail _ mem => exact ih mem
    · have same : a = t := by
        cases a <;> cases t <;> first | rfl | exact Bool.noConfusion eq
      cases same
      cases c <;> cases a <;> cases b <;> cases p <;> rfl

theorem fixedIff {x : Three} (h : Valid false x) (qs : List Job) (m : Bool) :
    Solves x qs m ↔ Covers qs := by
  refine ⟨necessary h,fun covers => ⟨fun vs a b _ => lookup a b qs vs,?_⟩⟩
  intro c a b
  obtain ⟨v,e⟩ := trace h c qs
  apply (rightChoice (played v c a b).1 m _).mpr
  rw [e]
  exact recovered a b qs c (covers a)

theorem price {x : Three} (h : Valid false x) (q r : Job) (m : Bool) :
    ¬ Solves x [q,r] m ∧ Solves x [(left,true),(mid,true),(right,true)] m := by
  constructor
  · intro ok
    have both (a : Ticket) : a = q.1 ∨ a = r.1 := by
      have e : a ∈ [q.1,r.1] := (fixedIff h _ m).mp ok a
      cases e with
      | head => exact .inl rfl
      | tail _ e =>
        cases e with
        | head => exact .inr rfl
        | tail _ e => exact nomatch e
    rcases both left with l|l <;> rcases both mid with j|j <;> rcases both right with k|k
    all_goals first
      | exact Ticket.noConfusion (l.trans j.symm)
      | exact Ticket.noConfusion (l.trans k.symm)
      | exact Ticket.noConfusion (j.trans k.symm)
  · apply (fixedIff h _ m).mpr
    intro a
    cases a
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))

-- Same dispatch rights and fee as the learner. Prior knowledge of
-- the clock order and payment law replaces all sixteen earlier trials.
def byHand (x : Three) (c : Shift) (a : Ticket) (b m : Bool) :=
  let u := answer x c mid true
  let y := resume x c mid true
  let v := answer y c (ChooseClock.branch u) true
  let z := resume y c (ChooseClock.branch u) true
  let w := (u && v,u,u || v)
  act (play z c a b).world (ClockArchive.read w a == b) yes m

theorem tie {x : Three} (h : Valid false x) (c : Shift) (a : Ticket) (b m : Bool) :
    byHand x c a b m = outcome (label c a b) yes := by
  have u := paid h c mid true
  have v := paid u.2.1 c (ChooseClock.branch (label c mid true)) true
  have z := (played v.2.1 c a b).1
  unfold byHand
  dsimp only
  rw [u.1,v.1]
  apply (rightChoice z m _).mpr
  cases c <;> cases a <;> cases b <;> rfl

#print axioms trace
#print axioms rightChoice
#print axioms adjacent
#print axioms fixedIff
#print axioms price
#print axioms tie
end ClockLimit
