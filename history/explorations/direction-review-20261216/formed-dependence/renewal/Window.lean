import Available

namespace Division.Return
variable {K : Type} [Fintype K] {x y u v w : Row K}

theorem early_idle (g : gain x y = 1) (one : size x = 1) :
    Exit (total x y) (during x y) x y := by
  rw [(trace x y).1]
  refine ⟨rfl,?_,⟨0,1,?_⟩,?_,?_⟩
  · rw [weight,g]; simp
  · funext k; simp [mix,shift,scale]
  · rw [total,swap,shift_gain,swap y x,g]
    unfold size at one; omega
  · change gain x x ≤ 0
    unfold size at one; omega

theorem early_return (g : gain x y = 1) (one : size y = 1) :
    Exit (total x y) (during x y) (back x y) (forth x y) := by
  have c := fit one g
  rw [(trace x y).1]
  refine ⟨?_,?_,⟨-1,1,?_⟩,(paid_back c).2.2,?_⟩
  · funext k
    rw [total,total,shift,shift,(compute x y k).2]; ring
  · rw [preserved c,weight,g]; simp
  · rw [(returns one g).1]
    funext k
    change -1 * y k = 1 * x k + -1 * (x k + 1 * y k)
    ring
  · change gain (back x y) x ≤ 0
    rw [(returns one g).1,scale_gain,swap y x,g]; decide

/-- Exact local classification. If the sender alone has unit norm,
there is a conserving outcome but it cannot change the coefficients. -/
theorem exit_iff (g : gain x y = 1) :
    Exit (total x y) (during x y) u v ↔ (size x = 1 ∨ size y = 1) ∧
      u = back x y ∧ v = forth x y := by
  constructor
  · intro e
    by_cases one : size x = 1
    · obtain ⟨a,b⟩ := fixed_outputs g e one
      rw [(idle one g).1,(idle one g).2]
      exact ⟨Or.inl one,a,b⟩
    obtain ⟨p,a,b⟩ := distinct_outputs g e one
    rw [(returns p g).1,(returns p g).2]
    exact ⟨Or.inr p,a,b⟩
  · rintro ⟨z,rfl,rfl⟩
    rcases z with a|a
    · rw [(idle a g).1,(idle a g).2]; exact early_idle g a
    exact early_return g a

theorem changes_iff (g : gain x y = 1) :
    (∃ u v, Exit (total x y) (during x y) u v ∧ u ≠ x) ↔
      size x ≠ 1 ∧ size y = 1 := by
  constructor
  · rintro ⟨u,v,h,ne⟩
    have n : size x ≠ 1 := fun e => ne (fixed_outputs g h e).1
    exact ⟨n,(distinct_outputs g h n).1⟩
  · rintro ⟨n,one⟩
    have h := early_return g one
    refine ⟨_,_,h,fun eq => n ?_⟩
    rw [← eq,(paid_back (fit one g)).2.1,g]

inductive Phase where
  | initial | pushed | sampled | unpushed | finished

def packet (x y : Row K) : Phase → Packet K
  | .initial => input K
  | .pushed => push x (input K)
  | .sampled => during x y
  | .unpushed => (push x)⁻¹ (during x y)
  | .finished => cleared x y

theorem pulse_window (g : gain x y = 1) (phase : Phase) :
    (∃ u v, Exit (total x y) (packet x y phase) u v ∧ u ≠ (fun _ => 0)) ↔
      phase = .sampled ∧ (size x = 1 ∨ size y = 1) := by
  constructor
  · rintro ⟨u,v,h,ne⟩
    have nz : (packet x y phase).y ≠ 0 := fun e => ne (zero_size (h.reclaimed.2.trans e))
    have lost (e : (packet x y phase).y = 1) (empty : (packet x y phase).w = fun _ => 0) :
        False := by
      have bad := (h.direction e).1
      simp [empty,gain] at bad
    cases phase with
    | initial => exact False.elim (nz rfl)
    | pushed => exact False.elim (nz rfl)
    | sampled => exact ⟨rfl,((exit_iff g).mp h).1⟩
    | unpushed =>
      exfalso; apply lost
      · rw [packet,(trace x y).1]; exact g
      · rw [packet,(trace x y).1]; funext k
        change x k - 1 * x k = 0
        ring
    | finished => exact False.elim (no_late_exit g ⟨u,v,h⟩)
  · rintro ⟨rfl,e⟩
    have h := (exit_iff (u := back x y) (v := forth x y) g).mpr ⟨e,rfl,rfl⟩
    refine ⟨_,_,h,fun z => ?_⟩
    have p := h.reclaimed.2
    rw [z,(trace x y).1] at p
    change size (fun _ : K => 0) = gain x y at p
    rw [g] at p
    simp [size,gain] at p

end Division.Return
