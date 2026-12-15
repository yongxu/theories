import ScheduledEcho

/-! Locate the externally supplied calibration. Even the center
that stays at spatial coordinate zero has a nonlinear relation
between its free-fall display and the homogeneous medium time. -/
namespace Relay
noncomputable section
open Filter Topology Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W I O T : Type*} {S : Survey W I O} {L : Lab W} {P : G → T → Port S}
open Radar Radar.Gradiometer
namespace Medium
variable {g : Radar.Metric V} {e b l : V} {p : g.Basis3 e b l}
  {A : Ruler (ℝ × V)} {x y : ℝ × V} {C R : Clock A.frame p} {r s t u : ℝ}
  {M : Medium L P} {a : G →+ V} {N : ℕ → ℕ}

theorem Placed.unique_time (large : Tendsto N atTop atTop) {E : Appointment G}
    (u : M.Placed a N E x) (v : M.Placed a N E y) : x.1 = y.1 := by
  have lt {X Y : ℝ × V} (i : M.Placed a N E X) (j : M.Placed a N E Y)
      (k : X.1 < Y.1) : False := by
    have pos : 0 < (Y.1-X.1)/3 := by linarith
    obtain ⟨n,⟨w,z⟩,h⟩ := (((i.2 _ pos).and (j.2 _ pos)).and
      (large.eventually (eventually_gt_atTop 0))).exists
    rw [abs_lt] at w z
    linarith only [w.2,z.1,mul_lt_mul_of_pos_left k (Nat.cast_pos.mpr h : (0:ℝ)<N n)]
  exact le_antisymm (le_of_not_gt (lt v u)) (le_of_not_gt (lt u v))

private theorem center_slope {s : ℝ} (i : s ∈ window) :
    HasDerivAt (fun u => Radar.Gradiometer.X u 0) (2/(1+Real.cos s)) s := by
  have z : 0 < 1+Real.cos s := add_pos one_pos (Real.cos_pos_of_mem_Ioo i)
  have m : Radar.Gradiometer.M s 0 = 1 := by
    rw [Radar.Gradiometer.M,den,Real.cosh_zero,mul_one,add_comm (Real.cos s),
      div_self z.ne']
  simpa [m,f,den] using X_time i 0

theorem Representation.center_nonaffine (U : Representation M a N)
    (large : Tendsto N atTop atTop) (p : g.Basis3 e b l) :
    ¬ M.AffineRow a N (U.row (falling p 0)) := by
  rintro ⟨o,v,_,a⟩
  have eq (t) (h : t ∈ window) : Radar.Gradiometer.X t 0 = o.1 + t*v.1 :=
    Placed.unique_time large (U.placed ((falling p 0).pos t)) (a t h)
  have slope (t) (h : t ∈ window) : 2/(1+Real.cos t) = v.1 := by
    have d : HasDerivAt (fun y => o.1+y*v.1) v.1 t := by
      simpa using (((hasDerivAt_id' t).mul_const v.1).const_add o.1)
    exact (center_slope h).unique (d.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds h) eq))
  have eq0 := slope 0 zero_in
  rw [Real.cos_zero] at eq0
  have h : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have z := slope _ (fits h)
  have c := Real.cos_pos_of_mem_Ioo (fits h)
  have q := (div_eq_iff (add_pos one_pos c).ne').mp z
  have v1 : v.1 = 1 := by linarith
  rw [v1] at q
  have m : Real.cos (1/2) = 1 := by linarith
  have k := Real.sin_sq_add_cos_sq (1/2)
  rw [m] at k
  linarith [sq_pos_of_pos (sine h)]

end Medium
end
end Relay
