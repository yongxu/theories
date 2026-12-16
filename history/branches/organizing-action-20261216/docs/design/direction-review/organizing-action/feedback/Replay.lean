import Independence

/-! Compare the continuing controller with a simpler policy on the
same draft. The entire receiver history can coincide through delivery. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse

theorem hits (h : H) (b : Bool) (k : Nat) :
    Nat.repeat (fun g => hit g b) k (hit h b) =
      Nat.repeat (fun g => hit g b) (k+1) h := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun g => hit g b) ih

theorem clean_history (s : InUse) (e fault : Bool) (n : Nat)
    (len : size s.scene.work = n)
    (prev : size s.scene.pages.previous = size s.scene.work)
    (live : 0 < n → port s.scene.work = some (!e)) (right : wire s.wires.2 = fault)
    (ear : outside s.ear = residual e n) (k : Nat) (le : k ≤ n) :
    (run (some e) fault s k).ear = Nat.repeat (fun h => hit h (!e)) k s.ear := by
  induction k generalizing n s with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have a := live (by omega)
      obtain ⟨event,y⟩ := clean_step _ _ _ n a right ear
      obtain ⟨shrink,held,_,_,same⟩ := active_step _ _ false a prev
      let t : InUse := ⟨advance false s.scene,hit s.ear (!e),s.wires⟩
      rw [run,event]
      exact (ih t n (by change size (advance false s.scene).work = n; omega)
        held (fun _ => same (by omega)) right y (by omega)).trans (hits ..)

open Choice

theorem pair_choice (s : InUse) (e b fault : Bool)
    (unit : outside s.ear = unitAt e) (live : port s.scene.work = some b)
    (time : 3 ≤ size s.scene.work) (prev : size s.scene.pages.previous = size s.scene.work) :
    run (some e) fault s 2 =
      (splitAt (decide (b=e)) (via (wire s.wires.2) fault)).apply s fault := by
  rw [pair s e b fault unit live (by omega) prev,Choice.apply,live]; rfl

theorem all_beats (s : InUse) (e b fault : Bool)
    (unit : outside s.ear = unitAt e) (live : port s.scene.work = some b)
    (time : 3 ≤ size s.scene.work) (odd : size s.scene.work%2 = 1)
    (prev : size s.scene.pages.previous = size s.scene.work)
    (p : Choice) (ok : p.matching (decide (b=e)) (via (wire s.wires.2) fault))
    (k : Nat) (le : k ≤ size s.scene.work - 2) :
    (run (some e) fault s (k+2)).ear = p.after s fault k := by
  let n := size s.scene.work-2
  let mid := run (some e) fault s 2
  have m := pair s e b fault unit live (by omega) prev
  have right : wire mid.wires.2 = fault := by
    unfold mid; rw [m]
    dsimp only
    rw [(turning ..).1]; cases wire s.wires.2 <;> cases fault <;> rfl
  have y : outside mid.ear = residual e n := by
    unfold mid; rw [m]; dsimp only
    rw [twice_outside,unit,residual,if_pos (by unfold n; omega)]
  have fields : size mid.scene.work = n ∧ size mid.scene.pages.previous = size mid.scene.work ∧
      port mid.scene.work = some (!e) := by
    unfold mid; rw [m]
    have a := changed s.scene e b live time prev
    exact ⟨a.1,a.2.1,a.2.2.2.2⟩
  change (run (some e) fault mid k).ear = _
  rw [clean_history mid e fault n fields.1 fields.2.1 (fun _ => fields.2.2) right y k le,
    history p s fault b live time prev k le,(match_iff ..).mpr ok]
  unfold mid; rw [m]

theorem indistinguishable (s : InUse) (e b fault : Bool)
    (unit : outside s.ear = unitAt e) (live : port s.scene.work = some b)
    (time : 3 ≤ size s.scene.work) (odd : size s.scene.work%2 = 1)
    (prev : size s.scene.pages.previous = size s.scene.work)
    (k : Nat) (le : k ≤ size s.scene.work - 2) :
    (run (some e) fault s (k+2)).ear = (quick s fault).after s fault k := by
  rw [rival s e b fault unit live]
  exact all_beats s e b fault unit live time odd prev _ (good ..).2 k le

end Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse
