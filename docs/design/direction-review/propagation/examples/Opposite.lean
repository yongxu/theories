import EnergyClock
import ExactPair

/-! The sign is intrinsic once future and past are distinguished.
Both solutions agree on the whole initial null slice. No open piece
of one has a calibrated map to the other, even if the field labels
and the starting positions are allowed to change. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable (p : g.Basis3 e a b) {t : ℝ} (m : s^2 = 1) (n : t^2 = 1)

include p

theorem slope_mark (h : x ∈ interval g (1,e)) :
    mark (model g (1,e) m) e a b x = s := by
  let A := model g (1,e) m
  have z := ((A.gradient p).2 x h O).symm.trans (rate_deriv m h O)
  simp only [Front.clock_form,mul_one] at z
  rw [mark,div_eq_iff (pow_ne_zero _ (A.positive _ h).ne')]
  exact z

theorem distinct {U : Ruler (ℝ × V)} (diff : s ≠ t)
    (part : Part U (model g (1,e) m)) (live : U.region.Nonempty)
    (C : Overlap U.frame (model g (1,e) n).frame) :
    ¬ C.Calibrated g := by
  rintro d
  obtain ⟨z,h⟩ := live
  have eq := (observer_same (part.inherit_test (model_test p m)) (model_test p n)
    zero_lt_two d h g.clock_unit zero_lt_one).2
  have a : mark U e a b z = mark (model g (1,e) m) e a b z := by
    rw [mark,mark,Ruler.grad,Ruler.grad,part.rate]
  rw [a,slope_mark p m (part.inside h),slope_mark p n (C.inside z h)] at eq
  exact diff eq

theorem launch_pair (diff : s ≠ t) (slice : g.tensor (1,e) x = 0)
    (v : W) (unit : g.tensor v v = 1) (pos : 0 < v.1) :
    ∃ (c : (model g (1,e) m).frame.FreeFall p x v)
      (q : (model g (1,e) n).frame.FreeFall p x v),
      Match c q 0 ∧ ∀ᶠ T in 𝓝[>] (0:ℝ), Session c T ∧ Session q T ∧ ¬ Match c q T := by
  have h : x ∈ interval g (1,e) := by simp [interval,slice]
  obtain ⟨c,q,l⟩ := can_compare (A := model g (1,e) m) (H := model g (1,e) n) p rfl h v
  have first : Match c q 0 := by simp [Match,at_launch,strength,model,factor,slice]
  refine ⟨c,q,first,?_⟩
  filter_upwards [l,self_mem_nhdsWithin] with T i (d : 0 < T)
  have a := Session.mk unit pos d i.1
  have b := Session.mk unit pos d i.2
  refine ⟨a,b,fun u => ?_⟩
  obtain ⟨r⟩ := (two_local (model_test p m) (model_test p n) zero_lt_two a b).mp ⟨first,u⟩
  exact distinct p m n diff r.part ⟨x,r.launch⟩ r.C r.calibrated

end
end Radar.Radiation
