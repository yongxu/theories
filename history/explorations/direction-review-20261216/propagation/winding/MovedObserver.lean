import Coasting
import DisplayDrift

/-! All nine readings with a stationary transponder in Minkowski
space. Removing free fall of the central clock defeats both tests,
even with perfectly accurate displays. -/
namespace Radar.Gradiometer.Motion
noncomputable section
open Real Set Filter Topology
open Cylinder
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}

variable {d T : ℝ} (H : Change)

def center := H.flip.ride p 0

def stationary (d : ℝ) := line p (-d) d 1 1 one_pos one_pos (mul_one _)

theorem center_at (s : ℝ) : (center p H).pos s = point e (-H.read (-s)) (H.read s) := by
  simp [center,Change.ride,Change.flip]

theorem rest_at (d s : ℝ) : (stationary p d).pos s = point e (-d+s) (d+s) := by
  simp [stationary,line]

theorem going {s : ℝ} (m : s ≤ 0) (i : -d ≤ t) (h : H.read (-s) = d-t) :
    First ((center p H).pos s) (stationary p d) t := by
  rw [center_at]
  have v := H.increasing.monotone m
  rw [H.zero] at v
  exact null_hit (rest_at p d t) (mem_univ _) (.inl ⟨by linarith,by linarith⟩)

theorem coming {s : ℝ} (m : 0 ≤ s) (i : t ≤ d) (h : H.read s = d+t) :
    First ((stationary p d).pos t) (center p H) s := by
  rw [rest_at]
  have v := H.increasing.monotone (neg_nonpos.mpr m)
  rw [H.zero] at v
  exact null_hit (center_at p H s) (mem_univ _) (.inr ⟨by linarith,by linarith⟩)

variable (h : d ∈ Ioo (0:ℝ) 1)
include h

theorem fits_all (i : H.read d = d) (j : H.read (arrival d) = 2*d) :
    Records p (center p H) (stationary p d) id d := by
  have z := h.1
  have w := later_than_first h
  refine ⟨-arrival d,arrival d,mem_univ _,going p H ?_ le_rfl ?_,coming p H le_rfl ?_ ?_,
    ⟨mem_univ _,mem_univ _,going p H ?_ ?_ ?_,coming p H ?_ ?_ ?_,
      going p H le_rfl ?_ ?_,coming p H ?_ le_rfl ?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  all_goals try simp only [neg_neg,neg_zero,H.zero]
  all_goals linarith

theorem fake_center :
    ∃ C R : Clock (space V).flat.frame p, ¬ C.Free ∧ R.Free ∧ Records p C R id d := by
  have u := sub_pos.mpr (later_than_first h)
  have v := sub_pos.mpr (sooner h)
  let c := 3*(2*d-arrival d)/(arrival d-d)^3
  have k : 0 < c := by unfold c; positivity
  have j : (burn d k).read (arrival d) = 2*d := by
    rw [moving h.1 k (later_than_first h)]
    unfold c
    field_simp
    ring
  have recd := fits_all p (burn d k) h (coast h.1 k) j
  refine ⟨_,_,?_,line_free p _ _ _ _ _ _ _,recd⟩
  intro free
  obtain ⟨_,_,_,_,_,r,_,z,_⟩ := recd
  change _ = arrival d at z
  exact (sooner h).not_ge (z ▸ r.flat_bound free h.1)

end
end Radar.Gradiometer.Motion
