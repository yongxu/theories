import ObserverChange
import Measurements

/-! Use the measured initial amplitude to fix a change of
observer, including its action on the electromagnetic field. No
prior correspondence between the two initial velocities. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

variable {y v w : ℝ × V} {c : A.frame.FreeFall p x v} {q : H.frame.FreeFall p y w} {T : ℝ}

structure BeamMap (g : Metric V) (k l v w : W) (d : ℝ) where
  L : W →L[ℝ] W
  sends : L v = w
  iso : ∀ u z, g.tensor (L u) (L z) = g.tensor u z
  preserves : ∀ u, Future (L u) ↔ Future u
  phase : ∀ u, g.tensor k (L u) = d * g.tensor k u
  wave : ∀ u z, g.tensor (Maxwell.polar g k l (L u)) (L z) =
    d * g.tensor (Maxwell.polar g k l u) z

theorem align {d : ℝ} (p : g.Basis3 e a b)
    (time : g.tensor v v = 1) (future : 0 < v.1) (later : g.tensor w w = 1) (forward : 0 < w.1)
    (same : g.tensor (1,e) w = d * g.tensor (1,e) v) :
    Nonempty (BeamMap g (1,e) (0,a) v w d) := by
  haveI := p.finite
  let k : W := (1,e)
  let z := (g.tensor k v)⁻¹ • (w-v)
  have α : 0 < g.tensor k v := future_pos p.ee time future
  have β : 0 < g.tensor k w := future_pos p.ee later forward
  have pos : 0 < d := pos_of_mul_pos_left (show 0 < d * g.tensor k v by rw [← same]; exact β) α.le
  have side : g.tensor ((0,a):W) k = 0 :=
    (g.tensor_symm _ _).trans (beam_axes p.ee p.ea p.aa).2.1
  have link : g.tensor k z = d-1 := by
    change g.tensor k w = d * g.tensor k v at same
    unfold z
    rw [map_smul,map_sub,smul_eq_mul,same]
    have n := α.ne'
    field_simp
  have n : g.tensor k k = 0 := (beam_axes p.ee p.ea p.aa).1
  have m (u r : W) := Shift.iso n link pos u r
  have d' (u : W) := Shift.phase n link u
  have move : v + g.tensor k v • z = w := by
    unfold z
    rw [smul_inv_smul₀ α.ne']
    abel
  have s := Shift.sends (d := d) time later move α
  refine ⟨⟨LinearMap.toContinuousLinearMap (Shift.adjust g k z d),s,m,?_,d',?_⟩⟩
  · intro u
    change Future (Shift.adjust g k z d u) ↔ _
    rw [against later forward,against time future,← s,m,m]
  intro u r
  change g.tensor (Maxwell.polar g k (0,a) (Shift.adjust g k z d u)) (Shift.adjust g k z d r) =
    d * g.tensor (Maxwell.polar g k (0,a) u) r
  simp only [polar_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,d',Shift.side _ side]
  ring

def multiplier (A H : Ruler (ℝ × V)) (x y : W) := H.rate y / A.rate x

theorem compatible (r : Session c T) (s : Session q T) (i : strength c = strength q) :
    Nonempty (BeamMap g (1,e) (0,a) v w ((multiplier A H x y)⁻¹^2)) := by
  have f := (A.positive _ r.start).ne'
  have h := (H.positive _ s.start).ne'
  apply align p r.time r.future s.time s.future
  unfold multiplier
  rw [strength,strength] at i
  field_simp
  linarith

end
end Radar.Radiation
