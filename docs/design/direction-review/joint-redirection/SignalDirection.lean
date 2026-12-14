import WithWhatRemains

/-! Self, old sender and other candidates are separated by the
response of the same pulse, also when its amplitude is negative. -/
set_option autoImplicit false
namespace Division.Return.Amount
variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {m b i : I}

def probe (r : Relay I K) (i : I) :=
  sample (r.stock i) (prepare (recoverHere (r.stock r.holder) r.packet) r.packet)

theorem direction (h : Hub s m) (bm : b ≠ m) (i : I) :
    gain (waiting s m b).w (step s m b i) =
      if i = b then 1-size (s m) else if i = m then 0 else 1 := by
  by_cases ne : i = b
  · subst i
    have one := h.unit _ bm
    have g := h.link _ bm
    rw [if_pos rfl,waiting,source,prepare_eq g one,target _ bm.symm,(returns one g).2]
    change gain (total (s m) (s b)) (shift (s m) 2 (s b)) = _
    rw [total,shift_gain,swap (s m) (shift _ _ _),shift_gain,
      swap (s b) (shift _ _ _),shift_gain,swap (s b) (s m),g]
    unfold size at one ⊢;omega
  rw [if_neg ne,h.response bm ne]

theorem probe_eq (h : Hub s m) (bm : b ≠ m) (v : Values I)
    (ne : pass s v m b b ≠ 0) (i : I) :
    probe (charged (landed s m b v)) i =
    times (pass s v m b b) (sample (step s m b i) (waiting s m b)) := by
  have e : recoverHere (step s m b b) (times (pass s v m b b) (during (s m) (s b))) =
      step s m b m := by
    rw [target _ bm.symm,source]
    exact found (h.link _ bm) (h.unit _ bm) ne
  simp only [probe,charged,landed,e,prepareLinear,sampleLinear,waiting]

theorem positiveIff (h : Hub s m) (bm : b ≠ m) (v : Values I)
    (ne : pass s v m b b ≠ 0) (i : I) :
    let q := probe (charged (landed s m b v)) i
    0 < q.x * q.y ↔ i ≠ b ∧ i ≠ m := by
  dsimp only
  rw [probe_eq h bm v ne]
  let n := pass s v m b b
  change 0 < n*(waiting s m b).x * (n*((waiting s m b).y +
    gain (waiting s m b).w (step s m b i))) ↔ _
  rw [direction h bm i,h.pause bm]
  change 0 < n*1 * (n*(0+_)) ↔ _
  rw [mul_one,zero_add,← mul_assoc]
  have pos : 0 < n*n := mul_self_pos.mpr ne
  rw [mul_pos_iff_of_pos_left pos]
  have big := h.large
  by_cases ib : i = b
  · rw [if_pos ib]
    exact ⟨fun bad => False.elim (by omega),fun p => (p.1 ib).elim⟩
  rw [if_neg ib]
  by_cases im : i = m <;> simp [im,ib]

theorem stays (r : Relay I K) (i : I) (off : ¬ 0 < (probe r i).x * (probe r i).y) :
    attempt r i = r := refused r i off

end Division.Return.Amount
