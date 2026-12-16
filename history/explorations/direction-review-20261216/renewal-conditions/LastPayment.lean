import PrefixCost

/-!
# Why success eventually removes demand

This implication does not assume either of the proposed mechanisms.
It applies to any legal routing, admission policy and lifetime stream,
including permissions with advance information. Once all three places
remain occupied, none of the four carriers can expire. At most one
real reactivation is then still possible.
-/
namespace ReturnFuel.Trials

def Full (f : Frame) := viable f ∧ 0 < f.r

theorem noLoss {f : Frame} {p w b : Bool} (a : Full f) (c : Full (f.next p w b)) :
    f.wear = 0 := by
  rcases f with ⟨q,r,l,x,d⟩
  obtain ⟨⟨pos,_⟩,_⟩ := a
  obtain ⟨⟨_,left⟩,right⟩ := c
  cases q with
  | zero => exact False.elim (Nat.not_lt_zero _ pos)
  | succ n =>
    cases r
    · change 0 < x-1 at right
      simp [Frame.wear,show x ≠ 1 by omega]
    · change 0 < l-1 at left
      simp [Frame.wear,show l ≠ 1 by omega]

variable {t : Trials} {w : Stream} {k : Nat}

theorem frozen (h : ∀ i, k ≤ i → Full (t.state w i)) (j : Nat) (hj : k ≤ j) :
    t.lost w j = t.lost w k := by
  induction hj with
  | refl => rfl
  | @step i hi ih =>
    obtain ⟨b,e⟩ := t.step w i
    have a := h (i+1) (Nat.le.step hi)
    rw [e] at a
    change t.lost w i + (t.state w i).wear = _
    rw [noLoss (h _ hi) a,ih,Nat.add_zero]

theorem afterFull (h : ∀ i, k ≤ i → Full (t.state w i)) (j : Nat) (hj : k ≤ j) :
    (t.state w j).active + t.paid w k = (t.state w k).active + t.paid w j ∧
      t.paid w j ≤ t.paid w k + 1 := by
  have b := t.balance w j
  rw [frozen h _ hj] at b
  have e := t.balance w k
  have u := t.material w j
  obtain ⟨⟨q,l⟩,r⟩ := h k (Nat.le_refl k)
  have f : (t.state w k).active = (t.state w k).q + 1 + 1 := by
    simp [Frame.active,bne_iff_ne.mpr (Nat.ne_of_gt l),bne_iff_ne.mpr (Nat.ne_of_gt r)]
  omega

def payment (t : Trials) (w : Stream) (i : Nat) := draws (t.input w i) (t.go w i)

theorem onlyOne (h : ∀ i, k ≤ i → Full (t.state w i))
    {i j : Nat} (a : k ≤ i) (b : i < j) (paid : t.payment w i = true) :
    t.payment w j = false := by
  have u := (afterFull h (j+1) (by omega)).2
  have e : t.paid w (i+1) = t.paid w i + (t.payment w i).toNat := rfl
  have f : t.paid w (j+1) = t.paid w j + (t.payment w j).toNat := rfl
  have m : t.paid w k ≤ t.paid w i := grows _ a
  have n : t.paid w (i+1) ≤ t.paid w j := grows _ b
  rw [paid,Bool.toNat_true] at e
  apply Bool.eq_false_iff.mpr
  intro hit
  rw [hit,Bool.toNat_true] at f
  omega

theorem stops (h : Succeeds (t.state w)) :
    ∃ j, ∀ i, j ≤ i → t.payment w i = false := by
  obtain ⟨v,⟨k,l⟩,_⟩ := h
  have full : ∀ i, k ≤ i → Full (t.state w i) := fun i u => ⟨v i,l i u⟩
  by_cases a : ∃ i, k ≤ i ∧ t.payment w i = true
  · obtain ⟨i,ki,paid⟩ := a
    exact ⟨i+1,fun j hj => onlyOne full ki hj paid⟩
  exact ⟨k,fun i u => Bool.eq_false_iff.mpr fun e => a ⟨i,u,e⟩⟩

#print axioms noLoss
#print axioms frozen
#print axioms afterFull
#print axioms onlyOne
#print axioms stops

end ReturnFuel.Trials
