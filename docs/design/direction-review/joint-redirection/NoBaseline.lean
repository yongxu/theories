import RawReadings

/-!
An unsuccessful calibration need not leave the opportunity intact.
With only two live sites, there are exactly two directions available.
A reverse encounter may preserve the source's unit squared length.
-/
set_option autoImplicit false
namespace JointDecision.Raw
open Division
variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {a b i j : I} {P L : Plan I}

omit [DecidableEq I] in
theorem shape (u v : K → ℤ) :
    gain (tilt u v) (tilt u v) = gain v v + gain u v ^ 2 * (2 + gain u u) := by
  rw [tilt_gain,swap v (tilt u v),tilt_gain,tilt_source]
  ring

omit [DecidableEq I] in
theorem directions (h : Use s (both a b) i j) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  obtain ⟨x,y,ne,_⟩ := h
  rcases x with rfl | rfl <;> rcases y with rfl | rfl <;> simp_all

theorem cross (s : Stock I K) (ne : a ≠ b) :
    gain (retain s a b a) (retain s a b b) =
      gain (s a) (s b) * (1 + gain (s a) (s a)) := by
  rw [untouched s ne,retained,tilt_source]

/-- Any nonempty two-site history needs a link at its beginning. -/
theorem link (s : Stock I K) (active : Active s (both a b) P)
    (still : gain (stock s P a) (stock s P b) ≠ 0) :
    gain (s a) (s b) ≠ 0 := by
  cases P with
  | nil => exact still
  | cons p L =>
    obtain ⟨i,j⟩ := p
    have h := active.1
    rcases directions h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.2.2.2
    · rw [swap];exact h.2.2.2

theorem reverseOnly (ne : a ≠ b) (small : gain (s a) (s a) = -1)
    (active : Active s (both a b) ((i,j)::P))
    (still : gain (stock s ((i,j)::P) a) (stock s ((i,j)::P) b) ≠ 0) :
    i = b ∧ j = a ∧ gain (s b) (s b) ≠ -1 := by
  have need := link _ active.2 still
  rcases directions active.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [cross _ ne,small] at need
    exact (need (by simp)).elim
  · refine ⟨rfl,rfl,fun eq => ?_⟩
    rw [swap,cross _ ne.symm,eq] at need
    exact need (by simp)

def masked (s : Stock I K) (P : Plan I) (a b : I) :=
  ∀ v x, reads s (adjust v a x) P b = reads s v P b ∧
    play s (adjust v a x) P = adjust (play s v P) a x

theorem initial (ne : a ≠ b) (s : Stock I K) : masked s [] a b := by
  intro v x
  exact ⟨funext fun t => by simp [reads,play,adjust,spike,ne.symm],rfl⟩

theorem prepend (ne : a ≠ b) (s : Stock I K) (h : masked (retain s b a) P a b) :
    masked s ((b,a)::P) a b := by
  intro v x
  have eq : Division.send s (adjust v a x) b a = adjust (Division.send s v b a) a x := by
    funext k
    by_cases e : k = a
    · subst k
      simp [effect,adjust,spike,ne.symm]
      ring
    · simp [effect,adjust,spike,e]
  obtain ⟨obs,endValue⟩ := h (Division.send s v b a) x
  constructor
  · funext t
    cases t with
    | zero => simp [reads,play,adjust,spike,ne.symm]
    | succ t =>
      rw [reads,reads,List.take_succ_cons,play,play,eq]
      exact congrFun obs t
  · rw [play,play,eq,endValue]

theorem clash (h : masked s P a b) (L : Plan I) (v : Values I) (x : ℤ) :
    trace s a b P L v x = trace s a b P L (adjust v a x) 0 := by
  obtain ⟨obs,endValue⟩ := h v x
  simp [trace,obs,endValue,zero]

theorem blocked (ne : a ≠ b) (small : gain (s a) (s a) = -1)
    (limited : P.length ≤ 1 ∨ gain (s b) (s b) = -1 ∨ gain (s b) (s b) = -2)
    (active : Active s (both a b) P)
    (still : gain (stock s P a) (stock s P b) ≠ 0) :
    masked s P a b := by
  induction P generalizing s with
  | nil => exact initial ne s
  | cons pair P ih =>
    obtain ⟨i,j⟩ := pair
    obtain ⟨rfl,rfl,long⟩ := reverseOnly ne small active still
    apply prepend ne s
    rcases limited with short | off | keep
    · have empty : P = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp
        (Nat.le_of_succ_le_succ short))
      subst P; exact initial ne _
    · exact (long off).elim
    · refine ih ?_ (.inr (.inr ?_)) active.2 still
      · rw [retained,shape,small,keep]
        ring
      · rw [untouched _ ne.symm,keep]

theorem need (ne : a ≠ b) {x : ℤ} (use : live s a b P L) (ok : separates s a b P L x) :
    gain (s a) (s b) ≠ 0 ∧ 2 ≤ P.length + L.length ∧
    (gain (s a) (s a) ≠ -1 ∨
      (gain (s b) (s b) ≠ -1 ∧ gain (s b) (s b) ≠ -2 ∧ 3 ≤ P.length + L.length)) := by
  have keep := stillLinked ne use ok
  obtain ⟨left,right⟩ := used ne ok
  refine ⟨link _ use.1 keep,by omega,?_⟩
  by_cases small : gain (s a) (s a) = -1
  · right
    have bound : ¬(P.length ≤ 1 ∨ gain (s b) (s b) = -1 ∨ gain (s b) (s b) = -2) :=
      fun h => ok _ _ (clash (blocked ne small h use.1 keep) L (fun _ => 0) x)
    exact ⟨fun h => bound (.inr (.inl h)),fun h => bound (.inr (.inr h)),by omega⟩
  · exact .inl small

end JointDecision.Raw
