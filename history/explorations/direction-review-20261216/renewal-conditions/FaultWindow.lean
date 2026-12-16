import FaultFutures

/-!
# Where an omitted return swing can lead

After any simultaneous draw, not just the first one, the two landing
widths two ticks later determine the initial states in the new field.
A return to the original lit phase suffices from ANY carrier stages.
-/
namespace ReturnFuel.Rebuild.Fault

open Dao.Core.LocalRegeneration
open FixedContact (small)
open Relay (Stage)
open ReturnPass (Piece)

def broken := sites [-10,-7,-6,-4,-3,0]
def land (b : Bool) : Stage := if b then .stay else .miss
def needs (b : Bool) : Stage := if b then .receive else .rest
def entry (a b : Bool) : Row := ⟨broken,needs a,needs b⟩

def Double (m : Switch) (x y : Stream) (n : Nat) :=
  (history m x y n).first = true ∧ (history m x y n).second = true

variable {x y : Stream} {n : Nat} {g : Gate}

theorem before (h : Timely g) (draw : Double (missOnce g n) x y n) :
    Returns (history (missOnce g n) x y n).field := by
  let m := missOnce g n
  have t := tracks m x y .a .a n
  have p := t.paid.1.trans draw.1
  have f := t.1
  have e : world m x y .a .a n = expected .a .a x y n :=
    (prior x y .a .a h n n (by omega)).trans (replay ..)
  rw [e] at p f
  have hit := (paidAsAlone .a .a x y n).1.symm.trans p
  have atLit := whenNeeded (spacing .a .a x y) n (.inl hit)
  change Returns (history m x y n).field
  rw [← f]
  have actualNow := actual (spacing .a .a x y) n
  rw [atLit] at actualNow
  exact actualNow

private theorem restStep (s : State) (g : Gate) :
    update g s false false = tick g s := by
  apply funext
  apply Same.step
  intro i
  unfold FixedContact.leave
  repeat
    first | split | simp

private theorem leaveFull {r : Row} (h : Timely g) (f : Returns r.field)
    (a b : Bool) :
    (r.go g a b).field = small true (!(r.first && r.second)) := by
  have z : g r.field = false := by rw [funext f]; exact ((marksIff _).mp h).1
  change update g r.field r.first r.second = _
  unfold update
  rw [z]
  exact funext (Common.renew (b:=true) (live:=true) f
    (fun _ => f (-7)) (fun _ => f (-4)))

private theorem pairEq {a a' b b' : Stage} (s : State) (u : a = a') (v : b = b') :
    Row.mk s a b = Row.mk s a' b' := by rw [u,v]

private theorem goBare {r : Row} (h : Timely g) (f : Returns r.field)
    (a b : Bool) (u : r.first = true) (v : r.second = true) :
    r.go g a b = ⟨small true false,.ready,.ready⟩ := by
  have q := leaveFull h f a b
  rw [u,v] at q
  have paid (s : Stage) (p w : Bool) (hit : (p && s.charge) = true) : s.next p true w = .ready := by
    cases s <;> cases p <;> first | rfl | contradiction
  exact congrArg (fun s => Row.mk s _ _) q |>.trans
    (pairEq (small true false) (paid r.a _ a u) (paid r.b _ b v))

private theorem dot {m : Switch} (full : Returns (history m x y n).field)
    (draw : Double m x y n) (a : Timely (m n)) (b : Timely (m (n+1)))
    (c : Timely (m (n+2))) :
    history m x y (n+3) = ⟨poised,land (x (n+2)),land (y (n+2))⟩ := by
  have p : history m x y (n+1) = ⟨small true false,.ready,.ready⟩ := by
    rw [history]
    exact goBare a full _ _ draw.1 draw.2
  have q : history m x y (n+2) = ⟨middle,.launch,.launch⟩ := by
    rw [history,p]
    change Row.mk (update _ _ false false) .launch .launch = _
    rw [restStep,tick,((marksIff _).mp b).2.2.1]
    exact congrArg (fun s => Row.mk s .launch .launch) (funext forth)
  rw [history,q]
  change Row.mk (update _ _ false false) _ _ = _
  rw [restStep,tick,((marksIff _).mp c).2.2.2.1]
  have e : move false middle = poised := funext pause
  rw [e]
  rfl

private theorem four (m : Switch) (p : history m x y (n+3) =
    ⟨poised,land (x (n+2)),land (y (n+2))⟩) :
    history m x y (n+4) =
      ⟨tick (m (n+3)) poised,needs (x (n+2)),needs (y (n+2))⟩ := by
  rw [history,p,← restStep]
  have h (a b : Bool) : (land a).next false true b = needs a := by cases a <;> rfl
  exact pairEq _ (h _ (x (n+3))) (h _ (y (n+3)))

theorem enters (h : Timely g) (draw : Double (missOnce g n) x y n) :
    history (missOnce g n) x y (n+4) = entry (x (n+2)) (y (n+2)) := by
  have early (i : Nat) (l : i < n+3) : Timely (missOnce g n i) := by
    have e : missOnce g n i = g := funext (fun s => if_neg (by omega))
    rw [e]; exact h
  have p := dot (before h draw) draw (early _ (by omega)) (early _ (by omega)) (early _ (by omega))
  rw [four _ p]
  have q : Same (tick (missOnce g n (n+3)) poised) broken := by
    rw [tick,missOnce,if_pos rfl]
    exact checked rfl (fun _ => rfl)
  rw [funext q]
  rfl

variable {m : Switch}

private theorem laterFull (f : Returns (history m x y n).field) (after : ∀ j, n ≤ j → Timely (m j)) :
    ∃ i, n < i ∧ Returns (history m x y i).field := by
  by_cases h : Double m x y n
  · have p := dot f h (after _ (by omega)) (after _ (by omega)) (after _ (by omega))
    refine ⟨n+4,by omega,?_⟩
    rw [four _ p]
    dsimp only
    rw [tick,((marksIff _).mp (after (n+3) (by omega))).2.2.2.2]
    exact back
  · have h' : ((history m x y n).first && (history m x y n).second) = false :=
      Bool.eq_false_iff.mpr (fun e => h ((Bool.and_eq_true _ _).mp e))
    have a : (history m x y (n+1)).field = small true true := by
      rw [history,leaveFull (after _ (by omega)) f,h']
      rfl
    refine ⟨n+2,by omega,?_⟩
    rw [history]
    dsimp only [Row.go,Row.first,Row.second]
    rw [a]
    change Returns (update _ _ false false)
    rw [restStep]
    exact (after _ (by omega)).1 true

theorem resume (f : Returns (history m x y n).field) (after : ∀ j, n ≤ j → Timely (m j))
    (hx : Lasting x) (hy : Lasting y) : Works m x y := by
  have again (k : Nat) : ∃ i, n+k ≤ i ∧ Returns (history m x y i).field := by
    induction k with
    | zero => exact ⟨n,Nat.le_refl _,f⟩
    | succ k ih =>
      obtain ⟨i,hi,p⟩ := ih
      obtain ⟨j,ij,q⟩ := laterFull p (fun j hj => after j (by omega))
      exact ⟨j,by omega,q⟩
  refine ⟨serveA _ _ _ ?_ hx,serveB _ _ _ ?_ hy⟩
  · intro k
    obtain ⟨i,hi,p⟩ := again k
    exact ⟨i,by omega,p (-7)⟩
  · intro k
    obtain ⟨i,hi,p⟩ := again k
    exact ⟨i,by omega,p (-4)⟩

#print axioms before
#print axioms enters
#print axioms resume

end ReturnFuel.Rebuild.Fault
