import Catalysis
import Mathlib.Data.Finset.Prod

/-! Live incidence, without looking up a later occurrence by name.
An endpoint survives only until its bearer disappears. Every new pair
is made either by a junction at a departure or by an actual birth.
External encounters and internal offers are deliberately distinct. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H]

/-- (c,d,z) waits on c's next birth. That newborn can then meet z,
on the left if d is true. No name for the unborn partner is stored. -/
abbrev Later (H : Type*) := H × Bool × H

structure Scene (H : Type*) where
  here : State H
  parents : Finset (Call H)
  cuts : Finset (Call H)
  calls : Finset (Call H)
  later : Finset (Later H)
  deriving DecidableEq

def start (s : State H) : Scene H := ⟨s,∅,∅,∅,∅⟩

def touches (p : H) (e : Call H) : Prop := e.1 = p ∨ e.2 = p
instance (p : H) (e : Call H) : Decidable (touches p e) := by unfold touches; infer_instance

def otherEnd (p : H) (e : Call H) := if e.1 = p then e.2 else e.1
def child (e : Call H) := e.1*e.2
def place (d : Bool) (a b : H) : Call H := if d then (a,b) else (b,a)
def release (w : H) (t : Later H) := place t.2.1 w t.2.2

/-- Both the birth triple and all ordinary edges are cut locally.
Recreating p never looks up a waiting address for it. -/
def remove (s : Scene H) (p : H) : Scene H where
  here := s.here.erase p
  parents := s.parents.filter (fun e => ¬touches p e ∧ child e ≠ p)
  cuts := s.cuts.filter (fun e => ¬touches p e)
  calls := s.calls.filter (fun e => ¬touches p e)
  later := s.later.filter (fun t => t.1 ≠ p ∧ t.2.2 ≠ p)

def born (s : Scene H) (e : Call H) : Scene H where
  here := insert (child e) s.here
  parents := insert e s.parents
  cuts := s.cuts.erase e
  calls := s.calls.erase e ∪
    (s.later.filter (fun t => touches t.1 e)).image (release (child e))
  later := s.later.filter (fun t => ¬touches t.1 e)

/-- The disappearing p has two surviving links. It shared a birth
with a present participant h, and a previous withdrawal with z. -/
abbrev Fork (H : Type*) := Call H × Call H

def joins (s : Scene H) (e : Call H) : Finset (Fork H) :=
  let p := child e
  let families := s.parents.filter (fun f => touches p f ∧ touches (otherEnd p f) e)
  let partners := s.cuts.filter (touches p)
  families ×ˢ partners

def now (p : H) (f : Fork H) : Call H :=
  place (decide (f.2.1 = p)) (child f.1) (otherEnd p f.2)

/-- If c is already participating, pass p's open end to the next
child of c. Otherwise c can take p's place now and its next child
can meet the surviving co-parent h in the orientation of this loss. -/
def next (e : Call H) (f : Fork H) : Later H :=
  let p := child e
  let c := child f.1
  let h := otherEnd p f.1
  if touches c e then (c,decide (f.2.1 = p),otherEnd p f.2)
  else (c,decide (e.2 = h),h)

def cut (s : Scene H) (e : Call H) : Scene H :=
  let m := joins s e
  remove {s with
    cuts := insert e s.cuts
    calls := s.calls ∪ (m.filter (fun f => ¬touches (child f.1) e)).image (now (child e))
    later := s.later ∪ m.image (next e)} (child e)

def act (s : Scene H) (e : Call H) : Scene H :=
  if enabled s.here e.1 e.2 then
    if child e ∈ s.here then cut s e else born s e
  else s

def sceneAfter (s : Scene H) : Script H → Scene H
  | [] => s
  | e::l => sceneAfter (act s e) l

def Ready (s : Scene H) (e : Call H) :=
  e ∈ s.calls ∧ enabled s.here e.1 e.2

instance (s : Scene H) (e : Call H) : Decidable (Ready s e) := by unfold Ready; infer_instance

def options (s : Scene H) := s.calls.filter (Ready s)
def Quiet (s : Scene H) := options s = ∅

def Local (s : Scene H) : Script H → Prop
  | [] => True
  | e::l => Ready s e ∧ Local (act s e) l

def Complete (s : Scene H) (l : Script H) := Local s l ∧ Quiet (sceneAfter s l)

theorem matter (s : Scene H) (e : Call H) : (act s e).here = step s.here e.1 e.2 := by
  unfold act step
  split
  · unfold child flip
    split <;> rfl
  · rfl

theorem same_matter (s : Scene H) (l : Script H) : (sceneAfter s l).here = run s.here l := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih => cases e; rw [sceneAfter,ih,matter,run]

theorem after_append (s : Scene H) (l r : Script H) :
    sceneAfter s (l ++ r) = sceneAfter (sceneAfter s l) r := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih => exact ih _

theorem ready_iff {s : Scene H} {e : Call H} : Ready s e ↔ e ∈ options s := by
  exact ⟨fun h => mem_filter.mpr ⟨h.1,h⟩,fun h => (mem_filter.mp h).2⟩

theorem active_changes {s : Scene H} {e : Call H} (h : Ready s e) : (act s e).here ≠ s.here := by
  rw [matter]
  exact ((forced h.2).mp rfl).1

end Composite.Ties
