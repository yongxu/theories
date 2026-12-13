import DateBlind

/-!
# The price of an unknown delay

For p = (D,true), distinguishing (D,false) requires reaching the
right edge. Distinguishing (D-1,false) requires reaching the left.
Any successful route in this one world has to visit both. A single
route that works for every delay up to D matches that lower bound.
-/
namespace ReturnFuel.Rebuild.Fault.Front

def Agrees (r : Trip) (p q : Past) (h : Nat) :=
  ∀ t, t ≤ h → r.test p t = r.test q t

def Identifies (r : Trip) (p : Past) (limit h : Nat) :=
  ∀ q : Past, q.delay ≤ limit → Agrees r p q h → p.here = q.here

def ChecksAll (r : Trip) (limit h : Nat) :=
  ∀ p : Past, p.delay ≤ limit → Identifies r p limit h

def timeNeeded (d : Nat) := if d = 0 then 0 else 5*d+27

theorem sameRight {p q : Past} {turn h : Nat} (enough : turn ≤ h)
    (a : p.delay ≤ turn) (b : q.delay ≤ turn) (log : Agrees (sweep turn) p q h) :
    boundary p = boundary q := by
  have t (i : Nat) (l : i ≤ turn) : boundary p ≤ i ↔ boundary q ≤ i := by
    rw [← firstEdge p l,← firstEdge q l,log _ (by omega)]
  have maxOne (w : Past) : boundary w ≤ w.delay+1 := by
    unfold boundary
    cases w.here <;> simp
  have u := maxOne p
  have v := maxOne q
  by_cases left : boundary p ≤ turn
  · have x := (t _ left).mp (Nat.le_refl _)
    exact Nat.le_antisymm ((t _ (by omega : boundary q ≤ turn)).mpr (Nat.le_refl _)) x
  by_cases right : boundary q ≤ turn
  · have x := (t _ right).mpr (Nat.le_refl _)
    omega
  omega

theorem solves (d h : Nat) (l : timeNeeded d ≤ h) : ChecksAll (sweep d) d h := by
  intro p a q b log
  have m := sameRight (by unfold timeNeeded at l; split at l <;> omega) a b log
  by_cases edge : boundary p = d+1
  · have outside (z : Past) (lo : z.delay ≤ d) (e : boundary z = d+1) : z.here = false := by
      unfold boundary at e
      cases k : z.here
      · rfl
      · rw [k] at e
        change z.delay+0 = d+1 at e
        omega
    rw [outside p a edge,outside q b (by omega)]
  by_cases zero : d = 0
  · have inside (z : Past) (lo : z.delay ≤ d) (e : boundary z ≠ d+1) : z.here = true := by
      unfold boundary at e
      cases k : z.here
      · rw [k] at e
        change z.delay+1 ≠ d+1 at e
        omega
      · rfl
    rw [inside p a edge,inside q b (by omega)]
  have below : boundary p ≤ d := by
    have lim : boundary p ≤ p.delay+1 := by
      unfold boundary
      cases p.here <;> simp
    omega
  rw [timeNeeded,if_neg zero] at l
  have last := log (4*d+27+boundary p) (by omega)
  rw [farEdge,m,farEdge] at last
  simpa using congrArg Bool.not last

theorem onlyRight (r : Trip) (d t : Nat) :
    r.test ⟨d,true⟩ t ≠ r.test ⟨d,false⟩ t ↔ r.atTime t = (d:Int)+t := by
  rw [Ne,Bool.eq_iff_iff,Trip.test,Trip.test,what,what]
  simp [boundary]
  omega

theorem onlyLeft (r : Trip) (d t : Nat) (l : 0 < d) :
    r.test ⟨d,true⟩ t ≠ r.test ⟨d-1,false⟩ t ↔ r.atTime t = -(27+(d:Int)+t) := by
  rw [Ne,Bool.eq_iff_iff,Trip.test,Trip.test,what,what]
  simp [boundary]
  omega

theorem unavoidableTrip (r : Trip) (d h : Nat) (l : 0 < d)
    (claim : Identifies r ⟨d,true⟩ d h) :
    (∃ t, t ≤ h ∧ r.atTime t = (d:Int)+t) ∧
    (∃ t, t ≤ h ∧ r.atTime t = -(27+(d:Int)+t)) := by
  constructor
  · apply Classical.byContradiction
    intro none
    apply Bool.noConfusion (claim ⟨d,false⟩ (Nat.le_refl _) ?_)
    intro i e
    exact Classical.byContradiction fun w => none ⟨i,e,(onlyRight r d i).mp w⟩
  · apply Classical.byContradiction
    intro none
    apply Bool.noConfusion (claim ⟨d-1,false⟩ (Nat.sub_le _ _) ?_)
    intro i e
    exact Classical.byContradiction fun w => none ⟨i,e,(onlyLeft r d i l).mp w⟩

theorem required (r : Trip) (d h : Nat) (claim : Identifies r ⟨d,true⟩ d h) :
    timeNeeded d ≤ h := by
  unfold timeNeeded
  split
  · exact Nat.zero_le _
  obtain ⟨⟨i,a,e⟩,⟨j,b,f⟩⟩ := unavoidableTrip r d h (by omega) claim
  have x := speedBound r 0 i (Nat.zero_le _)
  have y := speedBound r 0 j (Nat.zero_le _)
  have z := r.home
  rcases Nat.le_total i j with order|order
  · have u := speedBound r i j order
    omega
  · have u := speedBound r j i order
    omega

theorem blindIff (d h : Nat) :
    (∃ r : Trip, ChecksAll r d h) ↔ timeNeeded d ≤ h :=
  ⟨fun ⟨r,c⟩ => required r d h (c _ (Nat.le_refl _)),fun l => ⟨_,solves d h l⟩⟩

#print axioms solves
#print axioms onlyRight
#print axioms onlyLeft
#print axioms unavoidableTrip
#print axioms required
#print axioms blindIff

end ReturnFuel.Rebuild.Fault.Front
