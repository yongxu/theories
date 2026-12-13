import BlindReader

/-!
# Two internal states cannot answer the undated question

One real run has to visit both edges. Crossing the centre in both
directions requires two different moving instructions on the same
readout. In a two-state reader, the two possible reports exhaust
the other readout. Thus before stopping, it advances with a fixed
input. After one step, its displacement every two steps is constant.
-/
namespace ReturnFuel.Rebuild.Fault.Front

def Small (S : Type) := ∀ u v : S, u ≠ v → ∀ w : S, w = u ∨ w = v

variable {S : Type} {f : Rule S} {start : S} {h : Nat} {r : Trip} {s : Nat → S}

private def target : Past := ⟨5,true⟩

private theorem central (r : Trip) (t : Nat) (a : -2 ≤ r.atTime t) (b : r.atTime t ≤ 2) :
    r.test target t = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne,Trip.test,what]
  change ¬ (5+(t:Int) ≤ r.atTime t ∨ r.atTime t ≤ -(28+5+(t:Int)))
  omega

private theorem bothMoves (run : Ends f start target h r s true)
    (right : ∃ t, t ≤ h ∧ 4 < r.atTime t) (left : ∃ t, t ≤ h ∧ r.atTime t < -4) :
    (∃ u v a, f u false = .move v a ∧ 0 < a) ∧
    (∃ u v b, f u false = .move v b ∧ b < 0) := by
  obtain ⟨i,hi,ri⟩ := right
  obtain ⟨j,hj,lj⟩ := left
  constructor
  · apply Classical.byContradiction
    intro no
    have stays (t : Nat) (l : t ≤ h) : r.atTime t ≤ 0 := by
      induction t with
      | zero => exact Int.le_of_eq r.home
      | succ t ih =>
        have prev := ih (by omega)
        have speed := r.speed t
        change r.atTime (t+1) ≤ 0
        by_cases near : -2 ≤ r.atTime t
        · have hit := run.move t l
          rw [central r t near (by omega)] at hit
          have stop : ¬ 0 < r.atTime (t+1)-r.atTime t := fun p => no ⟨_,_,_,hit,p⟩
          omega
        · omega
    have x := stays i hi
    omega
  · apply Classical.byContradiction
    intro no
    have stays (t : Nat) (l : t ≤ h) : 0 ≤ r.atTime t := by
      induction t with
      | zero => exact Int.le_of_eq r.home.symm
      | succ t ih =>
        have prev := ih (by omega)
        have speed := r.speed t
        change 0 ≤ r.atTime (t+1)
        by_cases near : r.atTime t ≤ 2
        · have hit := run.move t l
          rw [central r t (by omega) near] at hit
          have stop : ¬ r.atTime (t+1)-r.atTime t < 0 := fun p => no ⟨_,_,_,hit,p⟩
          omega
        · omega
    have x := stays j hj
    omega

private theorem fixedInput (small : Small S) (correct : ReadsAll f start)
    (run : Ends f start target h r s true)
    (right : ∃ t, t ≤ h ∧ 4 < r.atTime t) (left : ∃ t, t ≤ h ∧ r.atTime t < -4) :
    ∀ t, t < h → r.test target t = false := by
  obtain ⟨⟨u,_,a,pos,hp⟩,⟨v,_,b,neg,hn⟩⟩ := bothMoves run right left
  have diff : u ≠ v := by
    rintro rfl
    rw [pos] at neg
    have eq := (Act.move.inj neg).2
    omega
  have reports (bit : Bool) : ∃ w, f w true = .report bit := by
    obtain ⟨k,route,mem,done⟩ := correct ⟨0,bit⟩
    have last : f (mem k) (route.test ⟨0,bit⟩ k) = .report bit := done.stop
    cases c : route.test ⟨0,bit⟩ k <;> rw [c] at last
    · rcases small u v diff (mem k) with eq|eq
      · rw [eq,pos] at last; contradiction
      · rw [eq,neg] at last; contradiction
    · exact ⟨_,last⟩
  obtain ⟨x,a⟩ := reports false
  obtain ⟨y,b⟩ := reports true
  have neq : x ≠ y := by rintro rfl; rw [a] at b; exact Bool.noConfusion (Act.report.inj b)
  intro t l
  apply Bool.eq_false_iff.mpr
  intro light
  have m := run.move t l
  rcases small x y neq (s t) with e|e
  · rw [light,e,a] at m; contradiction
  · rw [light,e,b] at m; contradiction

private theorem twoStep (small : Small S) (long : 3 ≤ h)
    (run : Ends f start target h r s true) (same : ∀ t, t < h → r.test target t = false) :
    ∀ i, 1 ≤ i → i+2 ≤ h → r.atTime (i+2)-r.atTime i = r.atTime 3-r.atTime 1 := by
  have advance (i j : Nat) (l : i < h) (m : j < h) (eq : s i = s j) :
      s (i+1) = s (j+1) ∧
      r.atTime (i+1)-r.atTime i = r.atTime (j+1)-r.atTime j := by
    have a := run.move i l
    have b := run.move j m
    rw [same _ l,eq] at a
    rw [same _ m,a] at b
    exact Act.move.inj b
  have loop : s 1 = s 3 := by
    by_cases a : s 0 = s 1
    · have b := (advance 0 1 (by omega) (by omega) a).1
      exact b.trans (advance 1 2 (by omega) (by omega) b).1
    rcases small _ _ a (s 2) with e|e
    · exact (advance 0 2 (by omega) (by omega) e.symm).1
    · exact e.symm.trans (advance 1 2 (by omega) (by omega) e.symm).1
  intro i l hi
  have p : s i = s (i+2) ∧ r.atTime (i+2)-r.atTime i = r.atTime 3-r.atTime 1 := by
    induction l with
    | refl => exact ⟨loop,rfl⟩
    | @step k _ ih =>
      obtain ⟨eq,len⟩ := ih (by omega)
      obtain ⟨q,d⟩ := advance k (k+2) (by omega) (by omega) eq
      refine ⟨q,?_⟩
      change r.atTime (k+2+1)-r.atTime (k+1) = _
      omega
  exact p.2

theorem threeNeeded (small : Small S) (f : Rule S) (start : S) : ¬ ReadsAll f start := by
  intro correct
  obtain ⟨h,r,s,run⟩ := correct target
  obtain ⟨⟨i,hi,p⟩,⟨j,hj,q⟩⟩ := unavoidableTrip r 5 h (by decide) (onRoute correct run 5)
  have long := required r 5 h (onRoute correct run 5)
  change 52 ≤ h at long
  have off := fixedInput small correct run ⟨i,hi,by omega⟩ ⟨j,hj,by omega⟩
  have two := twoStep small (by omega) run off
  have oneWay (k : Nat) (l : k ≤ h) :
      (r.atTime 1 ≤ r.atTime 3 → -4 ≤ r.atTime k) ∧
      (r.atTime 3 ≤ r.atTime 1 → r.atTime k ≤ 4) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases early : k ≤ 2
      · have base := speedBound r 0 k (Nat.zero_le _)
        rw [r.home] at base
        omega
      have prev := ih (k-2) (by omega) (by omega)
      have d := two (k-2) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 2 ≤ k)] at d
      omega
  have a := oneWay i hi
  have b := oneWay j hj
  omega

#print axioms threeNeeded

end ReturnFuel.Rebuild.Fault.Front
