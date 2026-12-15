import SetOut
import RoomLimit

/-! Every table separated from the flat boundary can be read
directly on the actual order at all sufficiently small scales. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

open CausalCuts

variable {r K : ℝ} {a b : ℝ × V}

theorem FitsWindow.cell (t : F.FitsWindow g x (K+1) 1 r) (p : 0 < r)
    (k : 0 < K) (u : ‖F.vec x a‖ < K) (v : ‖F.vec x b‖ < K)
    (live : 1 ≤ slack a) (arrival : 1 ≤ slack b)
    {yes : Prop} (q : Clear (2+2*‖F.back x‖) a b yes) :
    Cell (F.Reaches g) x K r (F.place x r a) (F.place x r b) yes := by
  have l := place_near p u
  have d := place_near p v
  have base {d : ℝ × V} (z : dist (F.place x r d) x < K*r) (e : 1 ≤ slack d) :
      F.Reaches g x (F.place x r d) := by
    have left : dist x x < (K+1)*r := by rw [dist_self]; positivity
    apply (t _ _ left (wider p z)).2
    rw [place,add_sub_cancel_left,map_smul,F.retract,slack_scale _ p.le]
    linarith [mul_le_mul_of_nonneg_left e p.le]
  have o := base l live
  refine ⟨l,d,o,base d arrival,fun w near => ?_⟩
  have j := t _ _ (wider p l) (around d near)
  obtain ⟨low,high⟩ := place_error p a near
  constructor
  · intro h
    by_contra no
    linarith [mul_le_mul_of_nonneg_left (q.2 no) p.le,j.1 o h]
  intro h
  apply j.2
  linarith [mul_le_mul_of_nonneg_left (q.1 h) p.le]

theorem Tight.every_small {I : Type*} [Finite I] (h : F.Tight g) (i : x ∈ F.region)
    (flat : Allows (Flat (V := V)) I) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), Rooms (F.Reaches g) x K r I := by
  obtain ⟨p,y,z,m⟩ := set_out (2+2*‖F.back x‖) flat
  obtain ⟨K,k,s⟩ := pack F x p y z
  refine ⟨K,k,?_⟩
  filter_upwards [self_mem_nhdsWithin,h.windows i (show 0 < K+1 by linarith) one_pos]
    with r pr t
  refine ⟨F.place x r ∘ p,fun A => ⟨F.place x r (y A),F.place x r (z A),fun j => ?_⟩⟩
  obtain ⟨a,b,c⟩ := s A j
  obtain ⟨d,w,e,f,l⟩ := m A j
  exact ⟨t.cell pr k a b d w f,t.cell pr k c a e d l⟩

end
end Radar.LocalFrame

/-! The only inputs to the test are the endpoint relation,
a center and the chart norm distance for comparing relative resolution.
Every label may change when the experiment shrinks. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

open CausalCuts

theorem Tight.local_table {I : Type*} [Finite I] (h : F.Tight g) (i : x ∈ F.region) :
    LocalTest (F.Reaches g) x I ↔ Allows (Flat (V := V)) I := by
  refine ⟨h.flat_table i,fun f => ?_⟩
  obtain ⟨K,k,t⟩ := h.every_small i f
  exact ⟨K,k,t.frequently⟩

theorem Tight.local_exact (h : F.Tight g) (i : x ∈ F.region) (n : ℕ) :
    LocalExact (F.Reaches g) x n ↔
      FiniteDimensional ℝ V ∧ n = Module.finrank ℝ V + 1 := by
  rw [LocalExact,h.local_table i,h.local_table i]
  exact CausalCuts.exact g n

theorem Tight.local_four (h : F.Tight g) (i : x ∈ F.region) :
    LocalExact (F.Reaches g) x 4 ↔ Module.finrank ℝ V = 3 := by
  rw [LocalExact,h.local_table i,h.local_table i]
  exact CausalCuts.four g

end
end Radar.LocalFrame
