import ClockArchive

/-!
The selector receives columns of previous reports and returns an opaque
handle. Only the dispatcher resolves that handle to a timed visit. We
can replace the learner's input to the selector alone.
-/
namespace ChooseClock
open VoiceOverlap BillAction LearnContact SoloClock ClockArchive
open Shift Ticket

def narrow (ws : List Word) (a : Ticket) (b : Bool) : List Word :=
  ws.filter fun w => read w a == b

def balanced (ws : List Word) (a : Ticket) : Bool :=
  !ws.isEmpty && (narrow ws a true).length == (narrow ws a false).length

-- Search on returned columns. No comparison of ticket names or times.
def pick {α : Type} (menu : List α) (split : α → Bool) : Option α :=
  menu.find? split

variable {α : Type} {menu : List α} {ticket : α → Ticket}
def Offers (menu : List α) (ticket : α → Ticket) :=
  ∀ t, ∃ k, k ∈ menu ∧ ticket k = t

def request (menu : List α) (ticket : α → Ticket) (ws : List Word) :=
  (pick menu (fun k => balanced ws (ticket k))).map ticket

private theorem unique (all : Offers menu ticket) (ws : List Word) (a : Ticket)
    (e : balanced ws a = true) (only : ∀ t, balanced ws t = true → t = a) :
    request menu ticket ws = some a := by
  suffices ∀ xs : List α, ∀ k ∈ xs, ticket k = a → request xs ticket ws = some a by
    obtain ⟨k,i,h⟩ := all a
    exact this menu k i h
  intro xs
  induction xs with
  | nil => exact fun _ h => nomatch h
  | cons j xs ih =>
    intro k i h
    cases t : balanced ws (ticket j)
    · cases i with
      | head => rw [h,e] at t; exact Bool.noConfusion t
      | tail _ m =>
        unfold request pick
        rw [List.find?_cons,t]
        exact ih _ m h
    · unfold request pick
      rw [List.find?_cons,t]
      exact congrArg some (only _ t)

def branch (b : Bool) : Ticket := if b then left else right
def afterReport (b : Bool) := narrow sample mid b

theorem selection (all : Offers menu ticket) (b : Bool) :
    request menu ticket sample = some mid ∧
    request menu ticket (afterReport b) = some (branch b) := by
  constructor
  · apply unique all _ _ rfl
    intro t
    cases t
    · exact fun e => Bool.noConfusion e
    · exact fun _ => rfl
    · exact fun e => Bool.noConfusion e
  · apply unique all _ _ (by cases b <;> rfl)
    intro t
    cases b <;> cases t <;> intro e <;> first | rfl | exact Bool.noConfusion e

structure State where
  world : Three
  live : List Word

def start (x : Three) : State := ⟨(history x).1,words (history x).2⟩

-- A refusal cancels the experiment before dispatch. A suppressed report
-- still incurs the two passes and the subsequent maintenance.
def tryOne (s : State) (c : Shift) (r : Option Ticket) (v : Consent) (heard : Bool) : State :=
  match r with
  | none => s
  | some a =>
    if v.a && v.b && v.c then
      ⟨resume s.world c a true,if heard then
        narrow s.live a (answer s.world c a true) else s.live⟩
    else s

theorem controls (s : State) (c : Shift) (v : Consent) (a : Ticket) (heard : Bool)
    (veto : (v.a && v.b && v.c) = false) :
    tryOne s c (some a) v heard = s ∧
    (tryOne s c (some a) yes false).world = (tryOne s c (some a) yes true).world ∧
    (tryOne s c (some a) yes false).live = s.live := by
  unfold tryOne
  rw [veto]
  exact ⟨rfl,rfl,rfl⟩

private theorem step {s : State} (h : Valid false s.world) (c : Shift) (a : Ticket) :
    let r := tryOne s c (some a) yes true
    Valid false r.world ∧ r.live = narrow s.live a (label c a true) := by
  have p := paid h c a true
  exact ⟨p.2.1,congrArg (narrow s.live a) p.1⟩

def one (menu : List α) (ticket : α → Ticket) (x : Three) (c : Shift) :=
  let s := start x
  tryOne s c (request menu ticket s.live) yes true

theorem first {x : Three} (h : Valid false x) (all : Offers menu ticket) (c : Shift) :
    let s := one menu ticket x c
    Valid false s.world ∧ s.live = afterReport (label c mid true) := by
  obtain ⟨u,w,_⟩ := actual h
  have v : Valid false (start x).world := by
    unfold start
    dsimp only
    exact u
  have p := step v c mid
  have j : (start x).live = sample := by
    unfold start
    dsimp only
    exact w
  have r : request menu ticket (start x).live = some mid := by
    rw [j]
    exact (selection all true).1
  unfold one
  dsimp only
  rw [r]
  exact ⟨p.1,p.2.trans (congrArg (fun ws => narrow ws mid (label c mid true)) j)⟩

-- s.live is used for updating even if the selector reads a different list.
def again (menu : List α) (ticket : α → Ticket) (s : State) (c : Shift)
    (via : List Word) : State :=
  tryOne s c (request menu ticket via) yes true

def run (menu : List α) (ticket : α → Ticket) (x : Three) (c : Shift) : State :=
  let s := one menu ticket x c
  again menu ticket s c s.live

theorem swapMemory {x : Three} (h : Valid false x) (all : Offers menu ticket)
    (c k : Shift) :
    let s := one menu ticket x c
    let other := (one menu ticket x k).live
    let r := again menu ticket s c other
    Valid false r.world ∧
    r.live = if label k mid true == label c mid true then [pattern c] else s.live := by
  obtain ⟨u,w⟩ := first h all c
  have j := (first h all k).2
  have q := (selection all (label k mid true)).2
  have p := step u c (branch (label k mid true))
  unfold again
  dsimp only
  rw [j,q]
  refine ⟨p.1,p.2.trans ?_⟩
  rw [w]
  cases c <;> cases k <;> rfl

theorem found {x : Three} (h : Valid false x) (all : Offers menu ticket) (c : Shift) :
    Valid false (run menu ticket x c).world ∧ (run menu ticket x c).live = [pattern c] := by
  obtain ⟨v,d⟩ := swapMemory h all c c
  exact ⟨v,d.trans (by cases c <;> rfl)⟩

#print axioms selection
#print axioms controls
#print axioms first
#print axioms swapMemory
#print axioms found
end ChooseClock
