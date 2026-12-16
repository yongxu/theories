import Unspent

/-! Use the completed draft in place, keeping the last live port
already recorded while writing. Both pages move as before. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse

theorem last_step (last : Option Bool) (fault : Bool) (s : InUse) (n : Nat) :
    run last fault s (n+1) = step last fault (run last fault s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [run,ih]; rfl

theorem same_pages (last : Option Bool) (fault : Bool) (s : InUse) (n : Nat) :
    (run last fault s n).scene.pages = (atBeat s.scene.pages s.scene.work n).pages := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let m := run last fault s n
    let t := atBeat s.scene.pages s.scene.work n
    have eq : port m.scene.work = none ↔ port t.work = none := by
      rw [silent,silent,no_clock,(progress ..).1]
    have now : (step last fault m).scene.pages = (tick m.scene).pages := by
      rw [step]
      split
      next z => rw [tick,if_pos z]
      next => exact (unchanged_pages ..).1
    rw [last_step,atBeat]
    change (step last fault m).scene.pages = (tick t).pages
    rw [now]
    simp only [tick,eq]
    split
    · exact ih
    · dsimp only; rw [show m.scene.pages = t.pages from ih]

theorem last_live (s : Witness) (e : Bool) (n : Nat) (pos : 0 < n) :
    port ((List.replicate n e).foldl Witness.tick s).previous = some e := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    cases n
    · exact Witness.previous_sign ..
    · exact ih _ (by omega)

variable {w : Work}

def startWith (x : Encounter w) (s : Wires) : InUse :=
  let t := makeDraft x s
  ⟨⟨t.2.pen.text,t.1.pages⟩,t.1.ear,s⟩

def heldSign (x : Encounter w) (s : Wires) := port (makeDraft x s).2.signs.previous

theorem available (x : Encounter w) (s : Wires) (wide : 2 ≤ count w) :
    heldSign x s = some (wire x.e) := by
  rw [heldSign,writing]
  change port (Witness.connect x).previous = _
  rw [Witness.connected,Witness.run,Witness.signals]
  have sent := supply x.q x.i x.d x.e
  unfold signs at sent
  rw [sent,List.foldl_append,last_live _ _ _ (by omega)]

theorem initial_ports (x : Encounter w) (s : Wires) :
    let t := startWith x s
    outside t.ear = unitAt (wire x.e) ∧
    port t.scene.work = some (!(x.writes s.1)) ∧
    size t.scene.work = size w.u ∧
    size t.scene.pages.previous = size t.scene.work ∧
    size t.scene.pages.next = 0 := by
  have ready := (x.q.resumed x.i x.d).1
  have a := before ready w.short 0 (wire x.e)
  have ok := Author.acts_on_offer x.q x.i x.d x.e (wire s.1)
  simp only [startWith,writing,first_balance ready w.positive w.inner w.short,held,w.odd,
    a.1,a.2.1,ok.1,Nat.zero_min,Nat.sub_zero]
  refine ⟨?_,ok.2.1,trivial,trivial,trivial⟩
  cases wire x.e <;> rfl

theorem enough_time (wide : 2 ≤ count w) : 3 ≤ size w.u := by
  have h := w.short
  have odd := w.odd
  unfold count at wide
  omega

end Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse
