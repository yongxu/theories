import InducedScreen
import FiniteReading

/-! Change all readings continuously, keeping just one oriented
light ray, not the time axis. Changes of scale are allowed.
A path of such readings induces a transverse frame. Every frame
of that type has a realization by a path of readings. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

local notation "W" => ℝ × V
variable {z w : ℝ × V} (ee : g.dot e e = 1)

structure RayPath (e : V) where
  charts : ℝ → Chart V
  start : ∀ z, (charts 0).act z = z
  tracks : ∀ z, Continuous fun t => (charts t).act z
  reflects : ∀ t, (charts t).Reflects
  ray : ∀ t, Keeps (charts t) e

def RayEnd (g : Metric V) (e : V) (P : End V) :=
  ∃ A : RayPath e, g.induced (A.charts 1) e = P

theorem ray_start (g : Metric V) {F : Chart V} (h : ∀ z, F.act z = z) (e x : V) :
    g.induced F e x = x := by
  simp [induced_apply,viewed_apply,foot_apply,stretch,h,g.clock_unit,screen_apply]

theorem ray_continuous (g : Metric V) (f : RayPath e) (x : V) :
    Continuous fun t => g.induced (f.charts t) e x := by
  have c : Continuous fun t => g.stretch (f.charts t) := by
    have h := f.tracks (1,0)
    exact (h.fst.mul h.fst |>.sub (g.dot_cont h.snd h.snd)).sqrt
  have d := f.tracks (0,g.foot e x)
  exact ((c.inv₀ (fun t => (g.stretch_pos (f.reflects t)).ne')).smul
    (d.snd.sub (d.fst.smul continuous_const))).add continuous_const

def asFrame (ee : g.dot e e = 1) (f : RayPath e) : g.Frame e where
  atTime t := g.induced (f.charts t) e
  start := g.ray_start f.start e
  tracks := g.ray_continuous f
  axis t := induced_axis ee (f.charts t)
  iso t := induced_iso ee (f.reflects t) (f.ray t)

def Frame.extend (f : g.Frame e) (t : ℝ) : Chart V where
  act := {
    toFun z := (z.1,f.atTime t z.2)
    map_zero' := by simp
    map_add' := by intro x y; simp [Prod.mk_add_mk] }
  moves z h := by
    change ‖f.atTime t z.2‖ ≤ z.1
    rw [f.length]
    exact h

def Frame.toRay (f : g.Frame e) : RayPath e where
  charts := f.extend
  start z := Prod.ext rfl (f.start _)
  tracks z := continuous_const.prodMk (f.tracks z.2)
  reflects t z h := by
    change ‖f.atTime t z.2‖ ≤ z.1 at h
    rw [f.length] at h
    exact h
  ray t := ⟨1,zero_lt_one,by rw [one_smul]; exact Prod.ext rfl (f.axis t)⟩

theorem Frame.induced (f : g.Frame e) (t : ℝ) :
    g.induced (f.extend t) e = f.atTime t := by
  ext x
  have z : (f.extend t).act (1,0) = (1,0) := Prod.ext rfl (map_zero _)
  rw [induced_apply,viewed_apply,stretch,z,g.clock_unit,Real.sqrt_one,inv_one,one_smul]
  change screen e (0,f.atTime t (g.foot e x)) + _ = _
  simp [screen_apply,foot_apply,f.axis]

include ee in
theorem ray_end : g.RayEnd e P ↔ g.FreeEnd e P := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨asFrame ee f,h⟩
  · rintro ⟨f,rfl⟩
    exact ⟨f.toRay,f.induced _⟩

end
end Radar.Metric
