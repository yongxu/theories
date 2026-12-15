import SlabPhoton

/-! Turn a possibly timelike two-leg transfer into two
direct null legs. The emission is unchanged. The reception
may be earlier. The slab has no intervening obstructions. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)
local notation "A" => ((0,a) : ℝ × V)

theorem first_sign {r w : ℝ} (s : ℝ) (m : w < r) (x : 0 ≤ square s r w) :
    0 < delay s r w := by
  have n : 0 ≤ elapsed s r - elapsed s w + r^3/3 := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr m)
    unfold square at x
    linarith [sq_nonneg (r^2)]
  unfold delay
  linarith

theorem second_sign {r w : ℝ} (s : ℝ) (m : r < w) (x : 0 ≤ square s r w) :
    delay s r w < 0 := by
  have n : elapsed s r - elapsed s w + r^3/3 ≤ 0 := by
    by_contra! z
    have k := mul_neg_of_neg_of_pos (sub_neg.mpr m) z
    unfold square at x
    linarith [sq_nonneg (r^2)]
  unfold delay
  linarith

theorem equal_phase (s : ℝ) (h : 0 < r) : square s r r < 0 := by
  rw [square,sub_self,zero_mul,zero_sub,neg_lt_zero]
  positivity

variable [FiniteDimensional ℝ V] {l : ℝ}

theorem send_null (m : square s r t = 0) (h : t < r)
    (i : t ∈ slab) (j : r ∈ slab) :
    Direct p d (point e a s 0 t) (point e a s 1 r) :=
  ray p d (inside p s 0 i) (inside p s 1 j)
    (by rw [time_gap];exact first_sign s h m.ge) ((event_gap p s r t).trans m)

theorem return_null (m : square s r w = 0) (h : r < w)
    (i : r ∈ slab) (j : w ∈ slab) :
    Direct p d (point e a s 1 r) (point e a s 0 w) := by
  apply ray p d (inside p s 1 i) (inside p s 0 j)
  · rw [← neg_sub (point e a s 1 r),Prod.fst_neg,time_gap,neg_pos]
    exact second_sign s h m.ge
  rw [← neg_sub (point e a s 1 r),map_neg g.tensor,LinearMap.neg_apply,map_neg,
    neg_neg,event_gap p,m]

theorem light_bounce (t₀ : 0 < t) (m : t < l) (n : l < w) (b : w < 1)
    (x : 0 ≤ square s l t) (y : 0 ≤ square s l w) :
    ∃ r z : ℝ, t < r ∧ r ≤ l ∧ r < z ∧ z ≤ w ∧
      Direct p d (point e a s 0 t) (point e a s 1 r) ∧
      Direct p d (point e a s 1 r) (point e a s 0 z) := by
  have c : Continuous (fun u => square s u t) := by unfold square elapsed;fun_prop
  obtain ⟨r,⟨i,j⟩,f⟩ := intermediate_value_Icc m.le c.continuousOn
    (show (0:ℝ) ∈ Icc (square s t t) (square s l t) from ⟨(equal_phase s t₀).le,x⟩)
  have a' := lt_of_le_of_ne i (fun h => (equal_phase s t₀).ne (h.symm ▸ f))
  have t' : t ∈ slab := ⟨by linarith,by linarith⟩
  have r' : r ∈ slab := ⟨by linarith,by linarith⟩
  have l' : l ∈ slab := ⟨by linarith,by linarith⟩
  have w' : w ∈ slab := ⟨by linarith,b⟩
  have c₁ := (back_iff p d l' w').mpr ⟨(second_sign s n y).le,y⟩
  have c₂ := (before p d 1 r' l' j).join c₁
  have k := ((back_iff p d r' w').mp c₂).2
  have v : Continuous (square s r) := by unfold square elapsed;fun_prop
  have q := equal_phase s (t₀.trans a')
  obtain ⟨z,⟨j₁,j₂⟩,g₁⟩ := intermediate_value_Icc (j.trans n.le) v.continuousOn
    (show (0:ℝ) ∈ Icc (square s r r) (square s r w) from ⟨q.le,k⟩)
  have e' := lt_of_le_of_ne j₁ (fun h => q.ne (h.symm ▸ g₁))
  exact ⟨r,z,a',j,e',j₂,send_null p d f a' t' r',
    return_null p d g₁ e' r' ⟨by linarith,by linarith⟩⟩

end
end Radar.Radiation.Signal
