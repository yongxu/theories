import TwoBeats

/-! No further adjustments once the work and outlet agree.
Let the very same local step run until the work falls silent. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse

def residual (e : Bool) (n : Nat) := if n%2 = 1 then unitAt e else 0

theorem clean_step (s : InUse) (e fault : Bool) (n : Nat)
    (live : port s.scene.work = some (!e)) (right : wire s.wires.2 = fault)
    (ear : outside s.ear = residual e (n+1)) :
    step (some e) fault s =
      ⟨advance false s.scene,hit s.ear (!e),s.wires⟩ ∧
    outside (hit s.ear (!e)) = residual e n := by
  have straight : via (wire s.wires.2) fault = false := by rw [right]; cases fault <;> rfl
  rw [step,live,straight,hit_outside,ear]
  dsimp only
  rw [read_outside,ear]
  rcases show n%2 = 0 ∨ n%2 = 1 by omega with even|odd
  · rw [show residual e (n+1) = unitAt e by unfold residual; rw [if_pos (by omega)],
        show residual e n = 0 by simp [residual,even]]
    cases e <;> exact ⟨rfl,rfl⟩
  · rw [show residual e (n+1) = 0 by unfold residual; rw [if_neg (by omega)],
        show residual e n = unitAt e by simp [residual,odd]]
    cases e <;> exact ⟨rfl,rfl⟩

theorem clean (s : InUse) (e fault : Bool) (n : Nat)
    (len : size s.scene.work = n)
    (prev : size s.scene.pages.previous = size s.scene.work)
    (live : 0 < n → port s.scene.work = some (!e)) (right : wire s.wires.2 = fault)
    (ear : outside s.ear = residual e n) :
    let u := run (some e) fault s n
    outside u.ear = 0 ∧ u.wires = s.wires ∧
    size u.scene.work = 0 ∧ size u.scene.pages.previous = 0 ∧
    size u.scene.pages.next = size s.scene.pages.next + n ∧
    u.scene.work.length = s.scene.work.length + 2*n := by
  induction n generalizing s with
  | zero => exact ⟨ear,rfl,len,prev.trans len,rfl,rfl⟩
  | succ n ih =>
    have a := live (by omega)
    obtain ⟨event,y⟩ := clean_step _ _ _ n a right ear
    obtain ⟨shrink,held,grow,bill,same⟩ := active_step _ _ false a prev
    let t : InUse := ⟨advance false s.scene,hit s.ear (!e),s.wires⟩
    have rest := ih t (by change size (advance false s.scene).work = n; omega)
      held (fun h => same (by omega)) right y
    dsimp only [t] at rest
    rw [run,event]
    dsimp only
    refine ⟨rest.1,rest.2.1,rest.2.2.1,rest.2.2.2.1,?_,?_⟩
    · rw [rest.2.2.2.2.1,grow]; omega
    · rw [rest.2.2.2.2.2]; simp at bill; omega

theorem finish (s : InUse) (e b fault : Bool) (unit : outside s.ear = unitAt e)
    (live : port s.scene.work = some b) (time : 3 ≤ size s.scene.work)
    (odd : size s.scene.work%2 = 1)
    (prev : size s.scene.pages.previous = size s.scene.work) :
    let c := via (wire s.wires.2) fault
    let a := decide (b=e)
    let t := run (some e) fault s (size s.scene.work)
    outside t.ear = 0 ∧
    t.wires = (turnAt a b s.wires.1,turnAt c b s.wires.2) ∧
    size t.scene.work = 0 ∧ size t.scene.pages.previous = 0 ∧
    size t.scene.pages.next = size s.scene.pages.next + size s.scene.work ∧
    t.scene.work.length + a.toNat = s.scene.work.length + 2*size s.scene.work := by
  let k := size s.scene.work-2
  let mid := run (some e) fault s 2
  have m := pair s e b fault unit live (by omega) prev
  have ret : run (some e) fault s (size s.scene.work) = run (some e) fault mid k := by
    rw [show size s.scene.work = k+1+1 by unfold k; omega]; rfl
  let a := decide (b=e)
  let c := via (wire s.wires.2) fault
  have fields : size mid.scene.work = k ∧ size mid.scene.pages.previous = size mid.scene.work ∧
      size mid.scene.pages.next = size s.scene.pages.next + 2 ∧
      mid.scene.work.length + a.toNat = s.scene.work.length + 4 ∧
      port mid.scene.work = some (!e) := by
    unfold mid; rw [m]; exact changed s.scene e b live time prev
  have w : mid.wires = (turnAt a b s.wires.1,turnAt c b s.wires.2) := by
    unfold mid; rw [m]
  have right : wire mid.wires.2 = fault := by
    rw [w]
    dsimp only
    rw [(turning ..).1,show c = via (wire s.wires.2) fault from rfl]
    cases wire s.wires.2 <;> cases fault <;> rfl
  have y : outside mid.ear = residual e k := by
    have freed : outside mid.ear = outside s.ear := by
      unfold mid; rw [m]; exact twice_outside ..
    rw [freed,unit,residual,if_pos (by unfold k; omega)]
  obtain ⟨z,u,v,g,l,h⟩ := clean mid e fault k fields.1 fields.2.1
    (fun _ => fields.2.2.2.2) right y
  dsimp only
  rw [ret]
  refine ⟨z,u.trans w,v,g,?_,?_⟩
  · rw [l,fields.2.2.1]; unfold k; omega
  · change _ + a.toNat = _
    have bill := fields.2.2.2.1
    rw [h]
    unfold k at *; omega

end Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse
