import Reserve

/-!
# When there is no uniform cap on the number of withdrawals

A late interval of permanent width is more than is necessary. It
suffices that one parity is eventually always long. A failed delivery
changes which parity the next attempt will try.
-/
namespace ReturnFuel

open Trials
open ReturnPass (Piece)

def Tail (w : Stream) := ∃ i, ∀ j, w (i+2*j) = true

private theorem noExpiry {f : Frame} {p w a : Bool} (ok : viable f)
    (l : 0 < (f.next p w a).l) (r : 0 < (f.next p w a).r) : f.wear = 0 := by
  rcases f with ⟨q,side,x,y,d⟩
  cases q
  · exact False.elim (Nat.not_lt_zero _ ok.1)
  · cases side
    · change 0 < y-1 at r
      have h : y ≠ 1 := by omega
      simp [Frame.wear,h]
    · change 0 < x-1 at l
      have h : x ≠ 1 := by omega
      simp [Frame.wear,h]

theorem needsTail {D : Stream → Prop} {t : Trials} (win : t.Wins D)
    {w : Stream} (hw : D w) : Tail w := by
  obtain ⟨live,⟨k,right⟩,again⟩ := win w hw
  obtain ⟨i,ki,on⟩ := again k
  have clean (j : Nat) (kj : k ≤ j) : (t.state w j).wear = 0 := by
    obtain ⟨a,h⟩ := t.step w j
    exact noExpiry (p:=t.input w j) (w:=w j) (a:=a) (live j)
      (by rw [← h]; exact (live _).2) (by rw [← h]; exact right _ (by omega))
  have trips (j : Nat) : (t.state w (i+2*j)).right = true := by
    induction j with
    | zero => exact (Bool.and_eq_true _ _ |>.mp on).1
    | succ j ih =>
      rw [show i+2*(j+1) = i+2*j+2 by omega]
      exact (alternating win hw ih (clean _ (by omega)) (clean _ (by omega))).2.2
  exact ⟨i,fun j => (alternating win hw (trips j) (clean _ (by omega)) (clean _ (by omega))).1⟩

namespace Relay

/-- Start on the even right slot first. Each short right landing
switches the selected parity. No reference to the history class. -/
def change : Permit := fun m _ i => decide ((i+1)%2 = m%2)

variable (p w : Stream)

theorem permission : Allowed p change w := by
  intro i _
  let m := (point p change w i).misses
  by_cases h : (i+1)%2 = m%2
  · exact ⟨i,Nat.le_refl _,decide_eq_true h⟩
  · exact ⟨i+1,Nat.le_succ _,decide_eq_true (show (i+1+1)%2 = m%2 by omega)⟩

theorem selected (u : Permit) (target : Nat → Nat)
    (correct : ∀ m i, u m w i = true → (i+1)%2 = target m%2) (i : Nat) :
    let x := point p u w i
    (x.atStage.frame.right = true → i%2 = target x.misses%2) ∧
    (x.atStage = .stay → (i+1)%2 = target x.misses%2) := by
  induction i with
  | zero => exact ⟨fun bad => Bool.noConfusion bad,fun bad => nomatch bad⟩
  | succ i ih =>
    rw [point]
    generalize point p u w i = x at ih ⊢
    rcases x with ⟨m,s⟩
    obtain ⟨a,b⟩ := ih
    dsimp only at a b ⊢
    cases s with
    | rest | miss => cases p i <;> exact ⟨fun bad => Bool.noConfusion bad,fun bad => nomatch bad⟩
    | stay => exact ⟨fun _ => b rfl,fun bad => nomatch bad⟩
    | ready =>
      cases h : u m w i
      · exact ⟨fun bad => Bool.noConfusion bad,fun bad => nomatch bad⟩
      · exact ⟨fun _ => correct _ _ h,fun bad => nomatch bad⟩
    | launch | receive =>
      have e := a rfl
      cases w i
      · exact ⟨fun bad => Bool.noConfusion bad,fun bad => nomatch bad⟩
      · exact ⟨fun bad => Bool.noConfusion bad,fun _ => by change (i+1+1)%2 = target m%2; omega⟩

theorem phase (i : Nat) :
    let x := point p change w i
    (x.atStage.frame.right = true → i%2 = x.misses%2) ∧
    (x.atStage = .stay → (i+1)%2 = x.misses%2) := by
  exact selected p w change id (fun _ _ h => of_decide_eq_true h) i

/-- From a good parity tail onwards there can be at most one more
short landing. No upper bound is imposed on its date. -/
theorem atMostOne {k : Nat} (good : ∀ j, w (k+2*j) = true) (i : Nat) (ki : k ≤ i) :
    (point p change w i).misses ≤ (point p change w k).misses+1 ∧
    ((point p change w k).misses < (point p change w i).misses →
      (point p change w i).misses%2 = k%2) := by
  induction ki with
  | refl => exact ⟨Nat.le_succ _,fun h => False.elim (Nat.lt_irrefl _ h)⟩
  | @step i ki ih =>
    rw [point]
    dsimp only
    by_cases hit : (point p change w i).atStage.frame.right = true ∧ w i = false
    · have off : i%2 ≠ k%2 := by
        intro eq
        have le : k ≤ i := ki
        have h := good ((i-k)/2)
        rw [show k+2*((i-k)/2) = i by omega] at h
        exact Bool.noConfusion (hit.2.symm.trans h)
      have e := (phase p w i).1 hit.1
      have n : (point p change w i).atStage.hit (w i) = 1 := by
        unfold Stage.hit; rw [hit.1,hit.2]; rfl
      rw [n]
      have le : (point p change w i).misses ≤ (point p change w k).misses :=
        Nat.le_of_not_lt (fun h => off (e.trans (ih.2 h)))
      exact ⟨Nat.succ_le_succ le,fun _ => by omega⟩
    · have n : (point p change w i).atStage.hit (w i) = 0 := by
        unfold Stage.hit
        simp [Bool.eq_false_iff.mpr
          (show ¬ ((point p change w i).atStage.frame.right && !w i) = true by simpa using hit)]
      rw [n]
      exact ih

theorem toTail (d : Piece) (power : Recurrent p) (tail : Tail w) :
    Succeeds ((trial d p change).state w) := by
  obtain ⟨k,hk⟩ := tail
  have low (i : Nat) : (point p change w i).misses ≤ (point p change w k).misses+1 := by
    by_cases h : k ≤ i
    · exact (atMostOne p w hk i h).1
    have u : i ≤ k := by omega
    suffices (point p change w i).misses ≤ (point p change w k).misses from Nat.le.step this
    clear hk h
    induction u with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
  obtain ⟨j,hj⟩ := eventuallyClear low
  exact succeeds d p change w power (permission p w) hj

theorem parity (b : Bool) (n : Nat) : clock b (2*n) = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,clock,clock,ih]
    exact Bool.not_not _

theorem oddTail : Tail (clock false) := by
  refine ⟨1,fun j => ?_⟩
  rw [Nat.add_comm,clock,parity]; rfl

theorem loop (n : Nat) :
    point (clock true) free (clock false) (4*n) = ⟨n,.rest⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (b : Bool) : clock b (4*n) = b := by
      rw [show 4*n = 2*(2*n) by omega,parity]
    rw [show 4*(n+1) = 4*n+1+1+1+1 by omega,point,point,point,point,ih]
    simp only [clock,h]
    rfl

/-- Always taking the first available start misses every wide
landing in this example. The same pulse schedule and the same linkage
suffice if the parity can be changed after a miss. -/
theorem contrast (d : Piece) :
    (¬ Succeeds ((trial d (clock true) free).state (clock false))) ∧
    Succeeds ((trial d (clock true) change).state (clock false)) := by
  refine ⟨fun ok => ?_,toTail _ _ d (pulses true) oddTail⟩
  obtain ⟨k,h⟩ := ok.2.1
  have yes := h (4*k) (by omega)
  rw [(represents ..).2,loop] at yes
  exact Nat.not_lt_zero _ yes

end Relay

/-- No withdrawal cap. The structural condition uses only the admitted
width histories and the offered supply schedule. Under recurring power
the constructive direction does not query the class at all. -/
theorem possible (d : Piece) (D : Stream → Prop) (p : Stream) :
    (∃ t : Trials, t.tag = d ∧ t.Uses p ∧ t.Finite D ∧ t.Wins D) ↔
    Supply D p ∧ ∀ w, D w → Tail w := by
  classical
  constructor
  · rintro ⟨t,_,a,f,win⟩
    exact ⟨supplyNeeded a f win,fun _ hw => needsTail win hw⟩
  rintro ⟨s,tail⟩
  by_cases small : ∀ w, ¬ Exposed D 2 w
  · obtain ⟨t,tag,a,f,win,_⟩ := (resourceIff d D p 2).mpr ⟨s,small⟩
    exact ⟨t,tag,a,f,win⟩
  · have power : Recurrent p := by
      apply Classical.byContradiction
      intro bad
      exact small (fun w h => bad (s.more w h))
    exact ⟨Relay.trial d p Relay.change,rfl,Relay.access _ _ _,
      Relay.finite _ _ _ _ (fun _ _ _ _ _ => rfl),
      fun w hw => Relay.toTail p w d power (tail w hw)⟩

#print axioms needsTail
#print axioms Relay.phase
#print axioms Relay.atMostOne
#print axioms Relay.toTail
#print axioms Relay.contrast
#print axioms possible
end ReturnFuel
