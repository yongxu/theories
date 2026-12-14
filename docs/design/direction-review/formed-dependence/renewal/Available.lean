import UnitEnd

/-! A second derivation without any coordinate-by-coordinate allocation.
Only the net response and the actual packet are available. -/
namespace Division.Return
variable {K : Type} [Fintype K] {x y u v w : Row K} {p : Packet K}

def mix (w f : Row K) (a b : ℤ) : Row K := shift (scale b f) a w

/-- The packet is sampled before or after undo. No reference to either
old individual, an outgoing gain, a recipient list or a success test. -/
structure Exit (w : Row K) (p : Packet K) (u v : Row K) : Prop where
  sum : total u v = w
  account : size u + size v = size w + 2 * p.y
  available : ∃ a b, u = mix w p.w a b
  transverse : gain u w = 0
  polarity : gain u p.w ≤ 0

theorem Exit.reclaimed (h : Exit w p u v) :
    gain u v = p.y ∧ size u = p.y := by
  have b := h.account
  have z := h.transverse
  rw [← h.sum,weight] at b
  rw [← h.sum,total,swap,shift_gain,swap v u] at z
  unfold size at *
  omega

theorem Exit.direction (h : Exit w p u v) (one : p.y = 1) :
    gain u p.w = -1 ∧ ∃ a : ℤ, u = shift p.w a w := by
  obtain ⟨a,b,e⟩ := h.available
  have t := h.reclaimed.2.trans one
  rw [size] at t
  have z : gain u u = b * gain u p.w := by
    calc
      gain u u = gain (mix w p.w a b) u := congrArg (fun r => gain r u) e
      _ = _ := by rw [mix,shift_gain,scale_gain,swap w u,h.transverse,swap p.w u]; ring
  have q := Int.mul_eq_neg_one_iff_eq_one_or_neg_one.mp
    (show b * gain u p.w = -1 by omega)
  have := h.polarity
  have eb : b = 1 := by omega
  exact ⟨by omega,a,by rw [e,mix,eb,show scale 1 p.w = p.w by funext k; simp [scale]]⟩

/-- The old completed transfer gives the same scalar as in mid-contact.
No integer mixing of *any* remaining inputs can now meet the law. -/
theorem no_late_exit (g : gain x y = 1) :
    ¬∃ u v, Exit (total x y) (cleared x y) u v := by
  rintro ⟨u,v,h⟩
  have a := (h.direction (by rw [(trace _ _).2]; exact g)).1
  simp [(trace x y).2,gain] at a

theorem sign_equations (g : gain x y = 1) (h : Exit (total x y) (during x y) u v) :
    ∃ a : ℤ, u = shift x a (total x y) ∧
      (1+a)*(size x-1) = 0 ∧ a*(size y-1) = 0 := by
  obtain ⟨q,a,e⟩ := h.direction (by rw [(trace _ _).1]; exact g)
  rw [(trace _ _).1] at q e
  change gain u x = -1 at q
  change u = shift x a (total x y) at e
  have p := h.transverse
  rw [total,swap,shift_gain,swap x u,swap y u,q] at p
  have f : gain u y = 1 := by omega
  rw [e,shift_gain,total,shift_gain,swap y x,g] at q
  rw [e,shift_gain,total,shift_gain,g] at f
  refine ⟨a,e,?_,?_⟩
  · calc
      _ = -(gain x x + a * (gain x x + 1 * 1)) - 1 := by unfold size; ring
      _ = 0 := by omega
  · calc
      _ = 1 - (1 + a * (1 + 1 * gain y y)) := by unfold size; ring
      _ = 0 := by omega

theorem distinct_outputs (g : gain x y = 1) (h : Exit (total x y) (during x y) u v)
    (ne : size x ≠ 1) : size y = 1 ∧ u = scale (-1) y ∧ v = shift x 2 y := by
  obtain ⟨a,e,r,t⟩ := sign_equations g h
  have f := (mul_eq_zero.mp r).resolve_right (sub_ne_zero.mpr ne)
  have a' : a = -1 := by omega
  rw [a',neg_one_mul] at t
  have b : u = scale (-1) y := by
    funext k; rw [e,a',shift,total,shift,scale]; ring
  refine ⟨by omega,b,?_⟩
  funext k
  have p := congrFun h.sum k
  rw [b,total,total,shift,shift,scale] at p
  rw [shift]; omega

theorem zero_size (z : size w = 0) : w = fun _ => 0 := by
  funext k
  by_contra n
  have p : 0 < size w := by
    simp only [size,gain,neg_neg]
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨k,Finset.mem_univ _,mul_self_pos.mpr n⟩
  omega

theorem fixed_outputs (g : gain x y = 1) (h : Exit (total x y) (during x y) u v)
    (one : size x = 1) : u = x ∧ v = y := by
  obtain ⟨a,e,_,t⟩ := sign_equations g h
  have b : u = x := by
    rcases mul_eq_zero.mp t with z|z
    · rw [e,z]; funext k; simp [shift]
    · have zz : size (total x y) = 0 := by rw [weight,g,one]; omega
      rw [e,zero_size zz]; funext k; simp [shift]
  refine ⟨b,?_⟩
  funext k
  have p := congrFun h.sum k
  rw [b,total,total,shift,shift] at p
  omega

end Division.Return
