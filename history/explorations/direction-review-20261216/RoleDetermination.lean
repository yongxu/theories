import RoleRisk

/-!
# The probability is determined even if the behavior at ties is left free

For each tie there are two indifferences. The payoff of reinvestment
strictly decreases with the chance that the other holder also invests.
The better of the two remaining constraints increases weakly. The two
ties must therefore have the same response. A second comparison across
putative solutions gives uniqueness of the common lottery.
-/

namespace RoleDetermination

open RoleCycle RoleOptions RoleGame RoleHorizon RoleReading RoleRisk
noncomputable section

variable {d a X Y c t i u j : ℝ} {r : Stage → Mix} {v : Stage → ℝ}

private theorem bounds (h : Region d a) (m : Response d a X Y c t i)
    (x : X ≤ c) (y : Y ≤ c) : c ≤ second d := by
  by_contra! over
  have pos : 0 < c := h.toTerms.bounds.1.trans_lt over
  have small : a + d*c < c := by
    have z := mul_pos (sub_pos.mpr h.finite) (sub_pos.mpr over)
    linarith [h.slow]
  have t1 := m.paid
  have t2 : 0 ≤ 1-t := m.grab.le.trans m.sum
  rcases m.keeps with exactShare | earns
  · have paid : t ≠ 0 := by linarith [m.small]
    have eq := m.pays.resolve_left paid
    unfold againstSave at eq
    have lag := mul_le_mul_of_nonneg_left y h.time
    have bound := mul_le_mul_of_nonneg_left (lag.trans (mul_lt_of_lt_one_left pos h.finite).le) t1
    have gap := mul_pos (m.grab.trans_le m.sum) (sub_pos.mpr over)
    linarith
  · unfold againstOuter at earns
    have b := mul_nonneg (mul_nonneg t2 h.time) (sub_nonneg.mpr x)
    have k := mul_nonneg (mul_nonneg t1 h.time) (sub_nonneg.mpr over.le)
    linarith

private theorem funds (h : Region d a) (x : X ≤ second d)
    (m : Response d a X Y c t i) : 0 < t ∧ againstSave d Y t = c := by
  have paid : t ≠ 0 := by
    intro z
    have k := m.keeps.resolve_left (by rw [z,sub_zero]; exact m.small.ne)
    have e := m.invests
    rw [z] at k e
    unfold againstOuter at k
    unfold againstSave at e
    linarith [mul_le_mul_of_nonneg_left x h.time,h.slow]
  exact ⟨m.paid.lt_of_ne (Ne.symm paid),m.pays.resolve_left paid⟩

private def ceiling (d a X t : ℝ) :=
  max ((1-t)*strip d a + t*first d) (againstOuter d a X t)

private theorem maxEq (h : Region d a) (high : strip d a ≤ X)
    (take : againstInner d a X t i = c)
    (sum : i ≤ 1-t) (keep : againstOuter d a X t ≤ c)
    (supp : i = 1-t ∨ againstOuter d a X t = c) : ceiling d a X t = c := by
  have g : 0 ≤ (1-t-i)*d*(X-a) := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr sum) h.time) (sub_nonneg.mpr (h.less.le.trans (h.min.le.trans high)))
  unfold ceiling
  unfold againstInner at take
  have cap : (1-t)*strip d a + t*first d ≤ c := by
    unfold strip at take ⊢
    linarith
  rcases supp with eq | eq
  · rw [eq] at take
    rw [max_eq_left (by linarith : againstOuter d a X t ≤ _)]
    linarith
  · rw [eq,max_eq_right cap]

private theorem capMono (h : Region d a) (low : X ≤ second d) (e : t ≤ u) :
    ceiling d a X t ≤ ceiling d a X u := by
  apply max_le_max
  · have plus := mul_nonneg (sub_nonneg.mpr e)
      (sub_nonneg.mpr (h.strict.1.le.trans h.toTerms.bounds.2.1.le))
    linarith
  · exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right e h.time) (sub_nonneg.mpr low)) _

private theorem coincide (h : Region d a) (hi : strip d a ≤ X)
    (l : Response d a X Y X t i) (k : Response d a X Y Y u j) :
    X = Y := by
  have both : X ≤ second d ∧ Y ≤ second d := by
    rcases le_total X Y with e | e
    · have b := bounds h k e le_rfl
      exact ⟨e.trans b,b⟩
    · have b := bounds h l le_rfl e
      exact ⟨b,e.trans b⟩
  have L := (funds h both.1 l).2
  have R := (funds h both.1 k).2
  have left := maxEq h hi l.takes l.sum l.canKeep l.keeps
  have right := maxEq h hi k.takes k.sum k.canKeep k.keeps
  have down : 0 ≤ second d - d*Y :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left both.2 h.time).trans
      (mul_le_of_le_one_left h.toTerms.bounds.1 h.finite.le))
  unfold againstSave at L R
  rcases le_total t u with e | e
  · linarith [capMono h both.1 e,mul_nonneg (sub_nonneg.mpr e) down]
  · linarith [capMono h both.1 e,mul_nonneg (sub_nonneg.mpr e) down]

/-- Strict antitonicity of the investment share as a function of the
candidate value is incompatible with a second, higher solution. -/
private theorem compare (h : Region d a) {y : ℝ}
    (l : Lottery d a c t i) (k : Lottery d a y u j)
    (hc : strip d a ≤ c) (hy : strip d a ≤ y) : y ≤ c := by
  by_contra! more
  have anti : u < t := by
    by_contra! e
    have pos : 0 ≤ second d - d*c :=
      sub_nonneg.mpr ((mul_le_mul_of_nonneg_left l.ceiling h.time).trans
        (mul_le_of_le_one_left h.toTerms.bounds.1 h.finite.le))
    have small : u*d < 1 :=
      (mul_le_of_le_one_left h.time (by linarith [k.grab,k.sum] : u ≤ 1)).trans_lt h.finite
    have e₀ := mul_nonneg (sub_nonneg.mpr e) pos
    have e₁ := mul_pos (sub_pos.mpr small) (sub_pos.mpr more)
    have a₀ := l.invests
    have a₁ := k.invests
    unfold againstSave at a₀ a₁
    linarith
  have left := maxEq h hc l.takes l.sum l.canKeep l.supported
  have right := maxEq h hy k.takes k.sum k.canKeep k.supported
  have m := capMono h l.ceiling anti.le
  have high : (1-u)*strip d a + u*first d ≤ c :=
    (le_max_left _ _).trans (m.trans left.le)
  have below : againstOuter d a y u < y := by
    have gap := mul_pos (sub_pos.mpr h.finite) (sub_pos.mpr more)
    have dec := mul_nonneg (mul_nonneg k.paid h.time) (sub_nonneg.mpr more.le)
    have atC : againstOuter d a c u ≤ c := (le_max_right _ _).trans (m.trans left.le)
    unfold againstOuter at *
    linarith
  exact (max_lt (high.trans_lt more) below).ne right

private theorem geStrip (h : Region d a) (l : Lottery d a c t i) :
    strip d a ≤ c := by
  have rhs : strip d a ≤ 1 + d*c := by
    have small : a ≤ c := by
      have take := l.canKeep
      have b := mul_nonneg (mul_nonneg l.paid h.time) (sub_nonneg.mpr l.ceiling)
      unfold againstOuter at take
      linarith [mul_nonneg h.time l.value]
    exact add_le_add_right (mul_le_mul_of_nonneg_left small h.time) _
  have w := mul_nonneg l.paid (sub_nonneg.mpr (h.strict.1.le.trans h.toTerms.bounds.2.1.le))
  have y := mul_nonneg (sub_nonneg.mpr l.sum) (sub_nonneg.mpr rhs)
  have z := l.takes
  unfold againstInner at z
  linarith

theorem unique (h : Region d a) {y : ℝ}
    (l : Lottery d a c t i) (k : Lottery d a y u j) : c = y ∧ t = u ∧ i = j := by
  have hi := geStrip h l
  have eq := (compare h k l (geStrip h k) hi).antisymm (compare h l k hi (geStrip h k))
  subst y
  have pos : 0 < second d - d*c :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left l.ceiling h.time).trans_lt
      (mul_lt_of_lt_one_left (one_pos.trans (h.min.trans h.strict.1)) h.finite))
  have paid : t = u := by
    apply mul_right_cancel₀ pos.ne'
    have left := l.invests
    have right := k.invests
    unfold againstSave at left right
    linarith
  subst u
  have take : i = j := by
    have more : 0 < d*(c-a) :=
      mul_pos h.date (sub_pos.mpr ((h.less.trans h.min).trans_le hi))
    apply mul_right_cancel₀ more.ne'
    have left := l.takes
    have right := k.takes
    unfold againstInner strip at left right
    linarith
  exact ⟨rfl,rfl,take⟩

private theorem forced (h : Region d a) (ok : Checks d a r v) (b : Bool) :
    ∃ c t i, Lottery d a c t i ∧ v (.ready b b) = c ∧ r (.ready b b) = openMix t i := by
  obtain ⟨s,f,_,left⟩ := response h ok false
  obtain ⟨u,j,_,right⟩ := response h ok true
  have hi := (outsideOptions h.toTerms ok.1 (ok.2.2 (.ready false false))).1
  have eq := coincide h hi left right
  have k : v (.ready false false) ≤ second d := bounds h left le_rfl eq.ge
  have tie : v (.ready b b) = v (.ready false false) := by cases b; rfl; exact eq.symm
  obtain ⟨p,o,e,m⟩ := response h ok b
  rw [tie,← eq] at m
  exact ⟨_,p,o,⟨m.paid,m.grab,m.sum,(one_pos.trans h.min).le.trans hi,k,
    (funds h k m).2,m.takes,m.canKeep,m.keeps⟩,tie,e⟩

/-- The lottery at either tie is uniquely determined. This does not claim
uniqueness of equilibrium outside the specified sustainable rotation. -/
theorem determined (h : Region d a) (ok : Checks d a r v) (l : Lottery d a c t i) (b : Bool) :
    v (.ready b b) = c ∧ r (.ready b b) = openMix t i := by
  obtain ⟨y,u,j,z,eq,m⟩ := forced h ok b
  obtain ⟨rfl,rfl,rfl⟩ := unique h l z
  exact ⟨eq,m⟩

#print axioms unique
#print axioms determined

end
end RoleDetermination
