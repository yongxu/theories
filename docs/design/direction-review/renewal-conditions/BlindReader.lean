import BlindBound

/-!
# No prior delay and no clock input

A deterministic reader sees only its current memory and the one
bit of the old register. It can report a bit or move and change
memory. Runs witness the steps actually prescribed by that rule.
-/
namespace ReturnFuel.Rebuild.Fault.Front

inductive Act (S : Type) where
  | move : S → Int → Act S
  | report : Bool → Act S

abbrev Rule (S : Type) := S → Bool → Act S

variable {S : Type} {f : Rule S} {start : S} {p : Past} {h : Nat}
  {r : Trip} {s : Nat → S}

structure Ends (f : Rule S) (start : S) (p : Past) (h : Nat)
    (r : Trip) (s : Nat → S) (ans : Bool) : Prop where
  initial : s 0 = start
  move : ∀ t, t < h → f (s t) (r.test p t) =
    .move (s (t+1)) (r.atTime (t+1)-r.atTime t)
  stop : f (s h) (r.test p h) = .report ans

def ReadsAll (f : Rule S) (start : S) : Prop :=
  ∀ p, ∃ h r s, Ends f start p h r s p.here

/-- Even though certificates may be given separately, the rule
decides every step including the time and value of the answer. -/
theorem deterministic {a b : Bool} {k : Nat} {u : Trip} {v : Nat → S}
    (left : Ends f start p h r s a) (right : Ends f start p k u v b) :
    h = k ∧ a = b := by
  have both (i : Nat) (l : i ≤ h) (m : i ≤ k) :
      s i = v i ∧ r.atTime i = u.atTime i := by
    induction i with
    | zero => exact ⟨left.initial.trans right.initial.symm,r.home.trans u.home.symm⟩
    | succ i ih =>
      obtain ⟨mem,pos⟩ := ih (by omega) (by omega)
      have eq := left.move i l
      have test : r.test p i = u.test p i := by rw [Trip.test,Trip.test,pos]
      rw [mem,test,right.move i m] at eq
      obtain ⟨sm,delta⟩ := Act.move.inj eq
      refine ⟨sm.symm,?_⟩
      rw [pos] at delta
      change r.atTime (i+1) = u.atTime (i+1)
      omega
  rcases Nat.lt_trichotomy h k with early|rfl|early
  · obtain ⟨mem,pos⟩ := both h (Nat.le_refl _) (by omega)
    have yes := left.stop
    rw [mem,show r.test p h = u.test p h by rw [Trip.test,Trip.test,pos],right.move h early] at yes
    contradiction
  · obtain ⟨mem,pos⟩ := both h (Nat.le_refl _) (Nat.le_refl _)
    have yes := left.stop
    rw [mem,show r.test p h = u.test p h by rw [Trip.test,Trip.test,pos],right.stop] at yes
    exact ⟨rfl,(Act.report.inj yes).symm⟩
  · obtain ⟨mem,pos⟩ := both k (by omega) (Nat.le_refl _)
    have yes := right.stop
    rw [← mem,show u.test p k = r.test p k by rw [Trip.test,Trip.test,pos],left.move k early] at yes
    contradiction

theorem onRoute (correct : ReadsAll f start) (run : Ends f start p h r s p.here) (limit : Nat) :
    Identifies r p limit h := by
  intro q _ eq
  have same : Ends f start q h r s p.here := by
    refine ⟨run.initial,fun t l => ?_,?_⟩
    · rw [← eq _ (by omega)]; exact run.move t l
    · rw [← eq _ (Nat.le_refl _)]; exact run.stop
  obtain ⟨_,_,_,other⟩ := correct q
  exact (deterministic same other).2

inductive Memory where
  | seek | odd | even
  deriving DecidableEq

def rule : Rule Memory
  | .seek,false => .move .seek 2
  | .seek,true => .move .odd (-2)
  | .odd,false => .move .even (-2)
  | .even,false => .move .odd (-2)
  | .odd,true => .report false
  | .even,true => .report true

def finishAt (p : Past) := 4*boundary p+28+p.delay

def tally (m t : Nat) : Memory :=
  if t ≤ m then .seek else if (t-m)%2 = 0 then .even else .odd

theorem west (p : Past) (t : Nat) (l : boundary p < t) :
    (sweep (boundary p)).test p t = true ↔ finishAt p ≤ t := by
  rw [Trip.test,what]
  simp only [sweep,if_neg (Nat.not_le_of_lt l),finishAt]
  omega

theorem withThree (p : Past) :
    Ends rule .seek p (finishAt p) (sweep (boundary p)) (tally (boundary p)) p.here := by
  have long : boundary p < finishAt p := by unfold finishAt; omega
  refine ⟨by simp [tally],fun t before => ?_,?_⟩
  · rcases Nat.lt_trichotomy t (boundary p) with l|rfl|l
    · have off := Bool.eq_false_iff.mpr (mt (firstEdge p (Nat.le_of_lt l)).mp (Nat.not_le_of_lt l))
      rw [off]
      simp only [rule,sweep,tally,if_pos (Nat.le_of_lt l),if_pos (show t+1 ≤ boundary p from l)]
      congr 1
      omega
    · rw [(firstEdge p (Nat.le_refl _)).mpr (Nat.le_refl _)]
      simp only [sweep,tally,if_pos (Nat.le_refl _),if_neg (show ¬ boundary p+1 ≤ boundary p by omega)]
      rw [if_neg (by omega : ¬ (boundary p+1-boundary p)%2 = 0)]
      simp only [rule]
      congr 1
      omega
    · have off := Bool.eq_false_iff.mpr (mt (west p t l).mp (Nat.not_le_of_lt before))
      rw [off]
      have go : (sweep (boundary p)).atTime (t+1)-(sweep (boundary p)).atTime t = -2 := by
        simp only [sweep,if_neg (Nat.not_le_of_lt l),if_neg (show ¬ t+1 ≤ boundary p by omega)]
        omega
      rw [go]
      simp only [tally,if_neg (Nat.not_le_of_lt l),if_neg (show ¬ t+1 ≤ boundary p by omega)]
      split <;> split <;> first | rfl | omega
  · rw [(west _ _ long).mpr (Nat.le_refl _),tally,if_neg (Nat.not_le_of_lt long)]
    rcases p with ⟨d,c⟩
    cases c <;> simp [finishAt,boundary] <;> split <;> first | rfl | omega

theorem noClock : ReadsAll rule .seek := fun p => ⟨_,_,_,withThree p⟩

theorem stopTime (d : Nat) :
    finishAt ⟨d,true⟩ = 5*d+28 ∧ finishAt ⟨d,false⟩ = 5*d+32 := by
  simp [finishAt,boundary]
  omega

#print axioms deterministic
#print axioms onRoute
#print axioms withThree
#print axioms noClock
#print axioms stopTime

end ReturnFuel.Rebuild.Fault.Front
