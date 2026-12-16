import Catalysis

/-! A contact may give its other participant a way to meet the thing
just produced. Every register starts empty. An address refers to an
operation, so a later occurrence of the same operation also matches.
The distinction between making and withdrawing is sensed on site,
after contact. Nothing tests for the absence of a third party to start.
-/
namespace Composite.Invitation
open Finset
variable {G : Type*} [Group G] [DecidableEq G]

inductive Mark (G : Type*) where
  | blank
  | made (child : G)
  | ask (onLeft : Bool) (other : G)
  deriving DecidableEq

open Mark

/-- Local memory is overwritten on participation, and is cleared at
birth as well as departure. An unsuccessful attempt is not observed. -/
structure World (G : Type*) where
  here : State G
  note : G → Mark G

def bare (s : State G) : World G := ⟨s, fun _ => blank⟩

def waiting : Mark G → Bool
  | ask .. => true
  | _ => false

def peer (i : G) : Mark G → G
  | ask _ j => j
  | _ => i

def side : Mark G → Bool
  | ask d _ => d
  | _ => true

def put (d : Bool) (i j : G) : Call G := if d then (i,j) else (j,i)

def World.partner (s : World G) (i : G) := peer i (s.note i)
def World.pair (s : World G) (i : G) := put (side (s.note i)) i (s.partner i)
def World.out (s : World G) (i : G) := (s.pair i).1 * (s.pair i).2
def World.pending (s : World G) := s.here.filter (fun i => waiting (s.note i))

/-- After a removal, a participant can keep its own unfulfilled request.
Otherwise a partner who last produced the item now withdrawn passes its
own place on for a retry. If neither is withdrawing its last product,
a partner can pass the place to its last product instead. -/
def inheritAt (d : Bool) (j p : G) (mine theirs : Mark G) : Mark G :=
  if mine = ask d j then mine
  else if theirs = made p then ask d j
  else if mine = made p then blank
  else match theirs with
    | made q => ask d q
    | _ => blank

/-- When a pending contact is taken and withdraws an item, its
author retains that pending address. Only the author can keep it. -/
def onLoss (d : Bool) (i j p : G) (mine theirs : Mark G) : Mark G :=
  if theirs = ask (!d) i then
    if mine = ask d j then mine else blank
  else inheritAt d j p mine theirs

def changed (s : World G) (x y a : G) : Mark G :=
  if a = x then
    if x*y ∈ s.here then onLoss true x y (x*y) (s.note x) (s.note y) else made (x*y)
  else if a = y then
    if x*y ∈ s.here then onLoss false y x (x*y) (s.note y) (s.note x) else made (x*y)
  else if a = x*y then blank else s.note a

def meet (s : World G) (x y : G) : World G :=
  ⟨step s.here x y, if enabled s.here x y then changed s x y else s.note⟩

def history (s : World G) : Script G → World G
  | [] => s
  | (x,y)::l => history (meet s x y) l

/-- A silent loss is a separate test. No survivor is notified. -/
def drop (s : World G) (u : G) : World G :=
  ⟨s.here.erase u,fun i => if i = u then blank else s.note i⟩

/-- A local request suffices to offer a pair. It cannot act without its
partner and cannot act at all if they commute. No plan or target input. -/
def Open (s : World G) (i : G) :=
  i ∈ s.pending ∧ s.partner i ∈ s.here ∧ i * s.partner i ≠ s.partner i * i

instance (s : World G) (i : G) : Decidable (Open s i) := by unfold Open; infer_instance

def advance (s : World G) (i : G) := meet s (s.pair i).1 (s.pair i).2

/-- A list here records which of the enabled offers actually occurred.
It need not be supplied to the rule. -/
def Follows (s : World G) : List G → Prop
  | [] => True
  | i::l => Open s i ∧ Follows (advance s i) l

def follow (s : World G) : List G → World G
  | [] => s
  | i::l => follow (advance s i) l

def Stopped (s : World G) := ∀ i, ¬Open s i

variable {s : World G} {x y i : G}

omit [Group G] [DecidableEq G] in
@[simp] theorem pending_iff : i ∈ s.pending ↔ i ∈ s.here ∧ waiting (s.note i) = true :=
  mem_filter

theorem history_append (s : World G) (l r : Script G) :
    history s (l ++ r) = history (history s l) r := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih => rcases c with ⟨_,_⟩; exact ih _

theorem same_matter (s : World G) (l : Script G) :
    (history s l).here = run s.here l := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih => rcases c with ⟨_,_⟩; exact ih _

omit [DecidableEq G] in
theorem live_pair (h : Open s i) : enabled s.here (s.pair i).1 (s.pair i).2 := by
  have a := (pending_iff.mp h.1).1
  unfold World.pair put
  split
  · exact ⟨a,h.2⟩
  · exact ⟨h.2.1,a,Ne.symm h.2.2⟩

theorem really_changes (h : Open s i) : (advance s i).here ≠ s.here :=
  ((forced (live_pair h)).mp rfl).1

theorem idle (e : ¬enabled s.here x y) : meet s x y = s := by
  simp [meet,step,e]

theorem newborn (e : enabled s.here x y) : (meet s x y).note (x*y) = blank := by
  rw [meet]
  simp only [if_pos e,changed,if_neg (different e.2.2).1.symm,
    if_neg (different e.2.2).2.symm,if_true]

theorem writes (e : enabled s.here x y) (m : x*y ∉ s.here) :
    (meet s x y).note x = made (x*y) ∧ (meet s x y).note y = made (x*y) := by
  have ne : y ≠ x := fun k => e.2.2 (by rw [k])
  simp [meet,changed,e,m,ne]

theorem off_site (l : i ≠ x) (r : i ≠ y) (p : i ≠ x*y) :
    (meet s x y).note i = s.note i := by
  unfold meet
  split
  · simp [changed,l,r,p]
  · rfl

/-- This is the local route from birth to a previously untried partner.
The equations for the two orientations differ. -/
theorem passed (e : enabled s.here x y) (w : x*y ∈ s.here) {q : G} (ne : q ≠ x*y) :
    (s.note x = made q → s.note y = blank → (meet s x y).note y = ask false q) ∧
    (s.note y = made q → s.note x = blank → (meet s x y).note x = ask true q) := by
  have n : y ≠ x := fun k => e.2.2 (by rw [k])
  constructor <;> intro a b <;> simp [meet,e,changed,n,w,onLoss,inheritAt,a,b,ne]

end Composite.Invitation
