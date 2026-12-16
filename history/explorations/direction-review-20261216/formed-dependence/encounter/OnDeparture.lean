import FromTheEvents
import AChangeAtThePeer
import ActOnTheReport

/-! A proposed response at the instant a live triple is broken.
Only the two surviving ends enter. At the common parent one may
test a second birth involving one of the current actors.
No loss name can be consulted after its last link has been cut. -/
namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s : Scene H} {e f g : Call H}

/-- Replace the departing parent by the child, preserving order. -/
def substitute (p : H) (f : Call H) :=
  place (decide (f.1 = p)) (child f) (otherEnd p f)

/-- Given notice of this actual withdrawal, can the other parent
recognize either actor as a co-parent on an existing birth? -/
def saw (s : Scene H) (k : H) (e : Call H) :=
  ∃ g ∈ s.parents, touches k g ∧ touches (otherEnd k g) e

instance (s : Scene H) (k : H) (e : Call H) : Decidable (saw s k e) := by
  unfold saw; infer_instance

/-- A weaker sensory assumption. At the break the peer knows whether
itself involved and whether it is still a parent on any live triple.
It need not identify either actor. -/
def remains (s : Scene H) (k : H) (e : Call H) :=
  ∃ g ∈ (remove s (child e)).parents, touches k g

instance (s : Scene H) (k : H) (e : Call H) : Decidable (remains s k e) := by
  unfold remains; infer_instance

def eligible (identify : Bool) (s : Scene H) (k : H) (e : Call H) :=
  ¬touches k e ∧ (if identify then saw s k e else remains s k e)

instance (i : Bool) (s : Scene H) (k : H) (e : Call H) : Decidable (eligible i s k e) := by
  unfold eligible; infer_instance

variable (i : Bool)

def offered (s : Scene H) (e : Call H) :=
  let p := child e
  (s.parents.filter fun f => touches p f ∧ eligible i s (otherEnd p f) e).image (substitute p)

/-- A response is an immediate possibility, not a command. The
actual material interaction still has to be possible after the loss. -/
def departing (s : Scene H) (e : Call H) :=
  if enabled s.here e.1 e.2 ∧ child e ∈ s.here then
    (offered i s e).filter fun f => enabled (act s e).here f.1 f.2
  else ∅

theorem only_at_the_break (s : Scene H) (e r : Call H) :
    r ∈ departing i s e ↔ enabled s.here e.1 e.2 ∧ child e ∈ s.here ∧
      enabled (act s e).here r.1 r.2 ∧
      ∃ f ∈ s.parents, touches (child e) f ∧
        eligible i s (otherEnd (child e) f) e ∧ substitute (child e) f = r := by
  simp only [departing,offered]
  split <;> simp only [mem_filter,mem_image,notMem_empty] <;> grind

theorem from_the_peer (s : Scene H) (k : H) (e : Call H) :
    saw s k e ↔ saw (view s {k}) k e := by
  simp only [saw,view,mem_filter,mem_singleton]
  unfold touches
  grind

theorem own_link (s : Scene H) (k : H) (e : Call H) :
    eligible i s k e ↔ eligible i (view s {k}) k e := by
  unfold eligible
  rw [← from_the_peer]
  have m : remains s k e ↔ remains (view s {k}) k e := by
    simp only [remains,remove,view,mem_filter,mem_singleton]
    unfold touches
    grind
  rw [m]

theorem birth_here (s : Scene H) (e f : Call H) (p : H) :
    (f ∈ s.parents ∧ touches p f ∧ eligible i s (otherEnd p f) e) ↔
    (f ∈ (view s {otherEnd p f}).parents ∧ touches p f ∧
      eligible i (view s {otherEnd p f}) (otherEnd p f) e) := by
  rw [← own_link]
  simp only [view,mem_filter,mem_singleton]
  unfold otherEnd
  split <;> simp

theorem ends_survive (a : Sound s) (v : f ∈ s.parents) (p : H) (u : touches p f)
    (h : f.1 ≠ f.2) (n : child f ≠ p) :
    Has (remove s p).here (substitute p f) := by
  obtain ⟨⟨b,c⟩,k⟩ := a.1 _ v
  rcases u with r|r
  · subst p
    simp [substitute,otherEnd,place,Has,remove,n,Ne.symm h,c,k]
  · subst p
    simp [substitute,otherEnd,place,Has,remove,n,h,b,k]

theorem no_birth_trigger (n : child e ∉ s.here) : departing i s e = ∅ := by
  simp [departing,n]

theorem a_single_reply (h : offered i s e = {f}) (a : enabled s.here e.1 e.2)
    (x : child e ∈ s.here) (v : enabled (act s e).here f.1 f.2) : departing i s e = {f} := by
  rw [departing,if_pos ⟨a,x⟩,h,filter_singleton,if_pos v]

end Composite.Ties.Return
