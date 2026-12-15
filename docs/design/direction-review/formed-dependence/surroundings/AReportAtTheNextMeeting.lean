import WhyItCanBeRebuilt

/-! A surviving withdrawal record permits one actual new joint
action. At that action the peer can report one bit from its own
current births. The remote product test is not an input. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]

def peerBit (b : Net H) (u : H) (f : Call H) :=
  decide (child f ∈ near (asScene b) {u})

def onReceipt (b : Net H) (f : Call H) (p : Bool) :=
  if p then b else change b f

def twoActions (s : Scene H) (g f : Call H) :=
  let b := change (net s) g
  onReceipt b f (peerBit b g.2 f)

variable {s : Scene H} {f g : Call H} {u : H}

/-- Only a positive report can veto. A missing product in the
peer's view may be treated as missing in the world *only* with
an independent coverage proof. -/
theorem enough_to_ask (a : Made s) (h : enabled s.here f.1 f.2)
    (v : child f ∈ s.here → child f ∈ near (asScene (net s)) {u}) :
    let b := net s
    let p := peerBit b u f
    (p = true ↔ child f ∈ s.here) ∧
    onReceipt b f p = net (if p then s else act s f) ∧
    child f ∈ (onReceipt b f p).1 := by
  have t : peerBit (net s) u f = true ↔ child f ∈ s.here :=
    decide_eq_true_iff.trans ⟨fun x => inside a.plain _ x,v⟩
  refine ⟨t,?_⟩
  dsimp only
  rw [onReceipt]
  split
  next m => exact ⟨rfl,t.mp m⟩
  next m =>
    have n := mt t.mpr m
    rw [a.same_change (show Visible (asScene (net s)) f from fun _ y => (n y).elim)]
    exact ⟨rfl,(switched h).mpr n⟩

theorem after_one_contact (a : Made s) (d : g ∈ (view s {g.1}).cuts)
    (q : g.1*g.2 ≠ g.2*g.1) (z : child g ∉ s.here) (h : enabled s.here f.1 f.2)
    (different : child g ≠ child f)
    (v : child f ∈ (act s g).here → child f ∈ near (asScene (net (act s g))) {g.2}) :
    let p := peerBit (change (net s) g) g.2 f
    (p = true ↔ child f ∈ (act s g).here) ∧
    twoActions s g f = net (if p then act s g else act (act s g) f) ∧
    child g ∈ (twoActions s g f).1 ∧ child f ∈ (twoActions s g f).1 := by
  obtain ⟨e,_,_,u,_,m⟩ := old_cut a d q z
  have r : s.here ⊆ (act s g).here := by rw [grow_here e z];exact subset_insert ..
  have b := actors_also r h
  obtain ⟨l,o,w⟩ := enough_to_ask (a.after g) b v
  dsimp only [twoActions]
  rw [m]
  refine ⟨l,o,?_,w⟩
  rw [o]
  split
  · exact u
  · change child g ∈ (act (act s g) f).here
    rw [matter,step,if_pos b];exact (other _ different).mpr u

end Composite.Ties.Return.Interval
