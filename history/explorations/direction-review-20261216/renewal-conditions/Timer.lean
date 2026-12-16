import BlindReader

/-!
# Can adaptive motion beat the fixed sweep when a delay bound is known?

The guarantee is the same, even allowing arbitrary memory. A short
counter lets the reader turn early on some histories. The tightest
history forces every move up to the deadline.
-/
namespace ReturnFuel.Rebuild.Fault.Front

inductive Timer where
  | seek : Nat → Timer
  | back : Nat → Timer

def timed (limit : Nat) : Rule Timer
  | .seek t, false =>
    if t = limit then .report false else .move (.seek (t+1)) 2
  | .seek t, true =>
    if t = 0 then .report true else .move (.back (4*t+26)) (-2)
  | .back left, dark =>
    if left = 0 then .report (!dark) else .move (.back (left-1)) (-2)

def ByTime {S : Type} (f : Rule S) (start : S) (d h : Nat) :=
  ∀ p : Past, p.delay ≤ d → ∃ n r s, n ≤ h ∧ Ends f start p n r s p.here

def timers (m t : Nat) : Timer :=
  if t ≤ m then .seek t else .back (5*m+27-t)

private theorem going {p : Past} {d t : Nat} (l : t < boundary p) (e : t < d) :
    let m := boundary p
    timed d (timers m t) ((sweep m).test p t) =
      .move (timers m (t+1)) ((sweep m).atTime (t+1)-(sweep m).atTime t) := by
  have off := Bool.eq_false_iff.mpr (mt (firstEdge p (Nat.le_of_lt l)).mp (Nat.not_le_of_lt l))
  dsimp only
  rw [off]
  simp only [timers,sweep,if_pos (Nat.le_of_lt l),if_pos (show t+1 ≤ boundary p from l),
    timed,if_neg (Nat.ne_of_lt e)]
  congr 1
  omega

private theorem edgeValues (p : Past) :
    (boundary p = 0 → p.here = true) ∧
    (boundary p > p.delay → p.here = false) ∧ boundary p ≤ p.delay+1 := by
  unfold boundary
  cases p.here <;> simp

theorem timedWorks (d : Nat) : ByTime (timed d) (.seek 0) d (timeNeeded d) := by
  intro p within
  let m := boundary p
  have init : timers m 0 = .seek 0 := by simp [timers]
  have hit : (sweep m).test p m = true := (firstEdge _ (Nat.le_refl _)).mpr (Nat.le_refl _)
  by_cases none : m = 0
  · refine ⟨0,sweep m,timers m,Nat.zero_le _,init,fun _ l => False.elim (by omega),?_⟩
    rw [← none,hit,none,(edgeValues p).1 none]
    rfl
  by_cases late : d < m
  · refine ⟨d,sweep m,timers m,?_,init,fun t l => going (Nat.lt_trans l late) l,?_⟩
    · unfold timeNeeded; split <;> omega
    · have off := Bool.eq_false_iff.mpr (mt (firstEdge p (Nat.le_of_lt late)).mp
        (Nat.not_le_of_lt late))
      rw [off,timers,if_pos (Nat.le_of_lt late),timed,if_pos rfl,
        (edgeValues p).2.1 (Nat.lt_of_le_of_lt within late)]
  have pos : 0 < d := by omega
  refine ⟨5*m+27,sweep m,timers m,?_,init,fun t l => ?_,?_⟩
  · rw [timeNeeded,if_neg (by omega)]; omega
  · rcases Nat.lt_trichotomy t m with lt|eq|gt
    · exact going lt (by omega)
    · rw [eq,hit]
      simp only [sweep,timers,if_pos (Nat.le_refl _),if_neg (show ¬ m+1 ≤ m by omega),
        timed,if_neg none]
      rw [show 5*m+27-(m+1) = 4*m+26 by omega]
      congr 1
      omega
    · simp only [sweep,timers,if_neg (Nat.not_le_of_lt gt),
        if_neg (show ¬ t+1 ≤ m by omega),timed,if_neg (show 5*m+27-t ≠ 0 by omega)]
      rw [show 5*m+27-t-1 = 5*m+27-(t+1) by omega]
      congr 1
      omega
  · have far : (sweep m).test p (5*m+27) = !p.here := by
      rw [show 5*m+27 = 4*m+27+boundary p by dsimp [m]; omega]
      exact farEdge p m
    rw [far,timers,if_neg (by omega),Nat.sub_self,timed,if_pos rfl,Bool.not_not]

theorem timedLower {S : Type} {f : Rule S} {start : S} {d h : Nat}
    (c : ByTime f start d h) : timeNeeded d ≤ h := by
  obtain ⟨n,r,s,l,run⟩ := c ⟨d,true⟩ (Nat.le_refl _)
  apply Nat.le_trans (required r d n ?_) l
  intro q adm eq
  have same : Ends f start q n r s true := by
    refine ⟨run.initial,fun t lt => ?_,?_⟩
    · rw [← eq _ (by omega)]; exact run.move t lt
    · rw [← eq _ (Nat.le_refl _)]; exact run.stop
  obtain ⟨_,_,_,_,other⟩ := c q adm
  exact (deterministic same other).2

theorem adaptiveIff (d h : Nat) :
    (∃ (S : Type) (f : Rule S) (start : S), ByTime f start d h) ↔ timeNeeded d ≤ h := by
  constructor
  · rintro ⟨_,_,_,c⟩
    exact timedLower c
  intro l
  refine ⟨Timer,timed d,.seek 0,fun p a => ?_⟩
  obtain ⟨n,r,s,b,run⟩ := timedWorks d p a
  exact ⟨n,r,s,Nat.le_trans b l,run⟩

theorem tight (r : Trip) (d : Nat) (positive : 0 < d)
    (decides : Identifies r ⟨d,true⟩ d (5*d+27)) (k : Nat) (l : k ≤ 5*d+27) :
    r.atTime k = (sweep d).atTime k := by
  obtain ⟨⟨i,hi,a⟩,⟨j,hj,b⟩⟩ := unavoidableTrip r d (5*d+27) positive decides
  have x := speedBound r 0 i (Nat.zero_le _)
  have y := speedBound r 0 j (Nat.zero_le _)
  have home := r.home
  have when : i = d ∧ j = 5*d+27 := by
    rcases Nat.le_total i j with u|u
    · have z := speedBound r i j u
      omega
    · have z := speedBound r j i u
      omega
  obtain ⟨rfl,rfl⟩ := when
  simp only [sweep]
  split
  · have first := speedBound r 0 k (Nat.zero_le _)
    have next := speedBound r k i (by omega)
    omega
  · have first := speedBound r i k (by omega)
    have next := speedBound r k _ l
    omega

#print axioms tight
#print axioms timedWorks
#print axioms timedLower
#print axioms adaptiveIff

end ReturnFuel.Rebuild.Fault.Front
