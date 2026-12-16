import Reopen

/-! The first three jobs can supply the missing evidence. Take every
reading before the beat, just as during the visit. The fourth job's
first reading is excluded. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

variable {S : Type}

def track (f : S → Option Bool → S) (a : Bool) (p : Pages) (h r : H) (m : S) :
    Nat → H × S
  | 0 => (r,m)
  | i+1 =>
    let t := track f a p h r m i
    (contact t.1 ((view p h i).map (via a)),f t.2 (port t.1))

def record (a : Bool) (p : Pages) (h r : H) : Nat → List (Option Bool)
  | 0 => []
  | i+1 => record a p h r i ++ [port (listenVia a p h r i)]

theorem track_eq (f : S → Option Bool → S) (a : Bool) (p : Pages) (h r : H)
    (m : S) (i : Nat) :
    track f a p h r m i =
      (listenVia a p h r i,(record a p h r i).foldl f m) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [track,ih,record,List.foldl_append]; rfl

def during (f : S → Option Bool → S) (a : Bool) (h : H) (t : Desk × S) : Desk × S :=
  let q := track f a t.1.pages h t.1.ear t.2 (size h)
  (⟨release 0 t.1.pages h,q.1,t.1.extra + paid 0 t.1.pages h⟩,q.2)

def ports (a : Bool) (h : H) (s : Desk) := record a s.pages h s.ear (size h)

theorem during_eq (f : S → Option Bool → S) (a : Bool) (h : H) (s : Desk) (m : S) :
    during f a h (s,m) = (episode 0 a h s,(ports a h s).foldl f m) := by
  dsimp only [during]
  rw [track_eq]
  rfl

def start (f : S → Option Bool → S) (w : Work) (a : Bool) (t : Desk × S) :=
  during f a w.v (during f a w.v (during f a w.u t))

def evidence (w : Work) (a : Bool) (s : Desk) :=
  let p := episode 0 a w.u s
  let q := episode 0 a w.v p
  ports a w.u s ++ ports a w.v p ++ ports a w.v q

theorem start_eq (f : S → Option Bool → S) (w : Work) (a : Bool) (s : Desk) (m : S) :
    start f w a (s,m) = (first 0 a w.u w.v s,(evidence w a s).foldl f m) := by
  simp only [start,during_eq,first,evidence,List.foldl_append]

theorem read_held (a : Bool) (k i : Nat) :
    held (via a true) (held (via a true) 0 k) i = held (via a true) 0 (k+i) := by
  unfold held
  split <;> split <;> split <;> omega

def wave (a : Bool) : Nat → List (Option Bool)
  | 0 => []
  | i+1 => wave a i ++ [if i%2 = 0 then none else some a]

def beats (w : Work) := size w.u + 2*size w.v

theorem duration_wave (a : Bool) (i : Nat) : (wave a i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [wave,ih]

theorem wave_at {h : H} (a : Bool) (s : Desk) (k : Nat)
    (pos : port h = some true) (len : size h ≤ size s.pages.previous)
    (ear : outside s.ear = held (via a true) 0 k) :
    outside (episode 0 a h s).ear = held (via a true) 0 (k+size h) ∧
    wave a k ++ ports a h s = wave a (k+size h) := by
  constructor
  · change outside (send _ _ _ _) = _
    rw [sent _ _ pos,held_when (by omega),ear,read_held]
  suffices e : ∀ i, i ≤ size h →
      wave a k ++ record a s.pages h s.ear i = wave a (k+i) from
    e _ (Nat.le_refl _)
  intro i le
  induction i with
  | zero => simp [record]
  | succ i ih =>
    rw [record,← List.append_assoc,ih (by omega),read_outside,
      transmitted _ _ pos _ _ (by omega),held_when (by omega),ear,read_held,
      Nat.add_succ,wave]
    unfold held
    split <;> cases a <;> rfl

theorem timeline (w : Work) (a : Bool) {s : Desk} (ready : Ready s (size w.u)) :
    evidence w a s = wave a (beats w) := by
  let p := episode 0 a w.u s
  let q := episode 0 a w.v p
  have u := wave_at a s 0 w.positive (by simp [ready.1]) ready.2.2
  have pl : size p.pages.previous = size w.u := by
    simp only [p,episode,(fields ..).1,ready.2.1,Nat.zero_add]
  have v := wave_at a p (0+size w.u) w.inner (by rw [pl]; exact w.short) u.1
  have ql : size w.v ≤ size q.pages.previous := by
    simp only [q,episode,(fields ..).1]; omega
  have x := wave_at a q (0+size w.u+size w.v) w.inner ql v.1
  have start : ports a w.u s = wave a (0+size w.u) := u.2
  change ports a w.u s ++ ports a w.v p ++ ports a w.v q = _
  rw [start,v.2,x.2,show 0+size w.u+size w.v+size w.v = beats w by unfold beats; omega]

theorem live_wave (a : Bool) (n : Nat) :
    (wave a n).filterMap id = List.replicate (n/2) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wave,List.filterMap_append,ih]
    split
    next even =>
      rw [show (n+1)/2 = n/2 by omega]
      exact List.append_nil _
    next odd =>
      rw [show (n+1)/2 = n/2+1 by omega,← List.replicate_append_replicate]
      rfl

def count (w : Work) := size w.u/2 + size w.v

theorem echoes (w : Work) (a : Bool) {s : Desk} (ready : Ready s (size w.u)) :
    (evidence w a s).filterMap id = List.replicate (count w) a := by
  rw [timeline _ _ ready,live_wave,beats,count]
  congr 1
  omega

/-- If someone labels the handoff, even a single current reading
of the receiver there would suffice. -/
theorem at_handoff (w : Work) (a : Bool) {s : Desk} (ready : Ready s (size w.u)) :
    port (first 0 a w.u w.v s).ear = some a := by
  rw [read_outside,first_balance ready w.positive w.inner w.short,held,w.odd]
  cases a <;> rfl

end Organizing.Ports.Drafts.Feedback.Arrival
