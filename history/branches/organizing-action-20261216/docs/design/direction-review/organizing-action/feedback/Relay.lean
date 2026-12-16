import Repetition

/-! A new participant sends two unit jobs over its own route. A later
partner sees the listener's port immediately before each job beat and
each remaining recovery beat. It never sees the incoming sign. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

def unitWork : H := [single false]

def visit (d : H) (s : Desk) :=
  episode 0 (wire d) unitWork (episode 0 (wire d) unitWork s)

theorem visit_once (c : Bool) (p : Pages) (h : H) :
    send c p unitWork h = hit h (!c) := by
  change listenVia c p unitWork h 1 = _
  rw [listenVia,listenVia,show view p unitWork 0 = some true by rfl]
  cases c <;> rfl

theorem visit_ear (d : H) (s : Desk) :
    (visit d s).ear = twice s.ear (some (!wire d)) := by
  simp only [visit,episode,visit_once]
  rfl

theorem visit_pages (d : H) (s : Desk) (n : Nat)
    (old : size s.pages.previous = n) (new : size s.pages.next = 0) (pos : 0 < n) :
    Ready (restDesk (visit d s)) n ∧ (visit d s).extra = s.extra := by
  have finished (h : H) : outside (drain h (size h)) = 0 := by
    rw [← sign_none,← read_outside,silent,drain_size,Nat.sub_self]
  simp only [Ready,restDesk,finished,visit,episode,(fields ..).1,(fields ..).2,payment,
    show size unitWork = 1 by rfl,old,new,and_true,Nat.zero_min,Nat.add_zero]
  omega

/-- The pulse is repeated. The listener's port is sampled before
each transition, including each recovery beat. No final end marker. -/
def repairs (h : H) : Nat → List (Option Bool)
  | 0 => []
  | n+1 => port h :: repairs (spend h) n

def reports (h d : H) : List (Option Bool) :=
  let last := twice h (some (!wire d))
  port h :: port (hit h (!wire d)) :: repairs last (size last)

theorem blind (h : H) (high : 2 ≤ size h) (d e : H) :
    reports h d = reports h e := by
  have done (n : Nat) (x y : H) (eq : outside x = outside y) : repairs x n = repairs y n := by
    induction n generalizing x y with
    | zero => rfl
    | succ n ih =>
      rw [repairs,repairs,read_outside,read_outside,eq,
        ih (spend x) (spend y) (by simp only [spend,inject_outside,read_outside,eq])]
  unfold reports hit
  simp only [invisible h high,size,twice_outside]
  rw [done _ (twice h (some (!wire d))) (twice h (some (!wire e)))
    (by rw [twice_outside,twice_outside])]

def smallLog (x : Int) (b : Bool) : List (Option Bool) :=
  if x = 0 then [none,some b]
  else if x < 0 then [some false, if b then some true else none, some false]
  else [some true, if b then none else some false, some true]

theorem short_report (h d : H) (low : size h ≤ 1) :
    reports h d = smallLog (outside h) (wire d) := by
  unfold size at low
  dsimp only [reports]
  rw [size,twice_outside,read_outside,read_outside,hit_outside]
  rcases show outside h = 0 ∨ outside h = -1 ∨ outside h = 1 by omega with x|x|x
  · rw [x]; cases wire d <;> rfl
  · rw [x,show (-1:Int).natAbs = 1 by rfl,repairs,repairs,read_outside,twice_outside,x]
    cases wire d <;> rfl
  · rw [x,show (1:Int).natAbs = 1 by rfl,repairs,repairs,read_outside,twice_outside,x]
    cases wire d <;> rfl

abbrev Rule := Bool → Option Bool → Bool

def solves (r : Rule) : Prop :=
  ∀ (h d : H), size h ≤ 1 → (reports h d).foldl r false = wire d

def relay : Rule
  | _, none => false
  | m, some true => !m
  | m, some false => m

theorem succeeds : solves relay := by
  intro h d low
  rw [short_report _ _ low,smallLog]
  split
  · cases wire d <;> rfl
  · split <;> cases wire d <;> rfl

private def table (a b c d e f : Bool) : Rule
  | m,none => if m then b else a
  | m,some true => if m then d else c
  | m,some false => if m then f else e

private theorem six :
    ∀ a b c d e f : Bool,
    (∀ z : Bool, (smallLog 0 z).foldl (table a b c d e f) false = z ∧
      (smallLog (-1) z).foldl (table a b c d e f) false = z ∧
      (smallLog 1 z).foldl (table a b c d e f) false = z) →
        (a,b,c,d,e,f) = (false,false,true,false,false,true) := by
  decide

/-- Unique among stationary deterministic two-state relays, from the
straight route, with no job index, message or recovery indicator. -/
theorem only_rule (r : Rule) : solves r ↔ r = relay := by
  refine ⟨?_,fun e => e.symm ▸ succeeds⟩
  intro ok
  have test (x : Int) (bound : x.natAbs ≤ 1) (z : Bool) :
      (smallLog x z).foldl r false = z := by
    obtain ⟨h,p⟩ := realize x
    obtain ⟨d,_,u⟩ := realizable 0 z
    have low : size h ≤ 1 := by rw [size,p]; exact bound
    have e := ok h d low
    rw [short_report _ _ low,u,p] at e
    exact e
  have eq : table (r false none) (r true none) (r false (some true)) (r true (some true))
      (r false (some false)) (r true (some false)) = r := by
    funext x y
    cases x <;> rcases y with _|(_|_) <;> rfl
  have facts := six (r false none) (r true none) (r false (some true)) (r true (some true))
    (r false (some false)) (r true (some false)) (by
      rw [eq]
      exact fun z => ⟨test 0 (by decide) z,test (-1) (by decide) z,test 1 (by decide) z⟩)
  simp only [Prod.mk.injEq] at facts
  rw [← eq,facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,facts.2.2.2.2.1,facts.2.2.2.2.2]
  funext x y
  cases x <;> rcases y with _|(_|_) <;> rfl

end Organizing.Ports.Drafts.Feedback
