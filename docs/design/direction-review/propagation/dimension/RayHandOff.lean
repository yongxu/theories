import DirectionReadings

/-! The experiment stated without a metric tensor, a calibrated
clock or a finite dimension bound. Its inputs are the responses
to transmission tests and the norm measured by round trips. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

local notation "W" => ℝ × V
variable {z w : ℝ × V} (ee : g.dot e e = 1)

structure Reports (ans : (ℝ × V) → Prop) (e : V) where
  read : ℝ → ((ℝ × V) →+ (ℝ × V))
  start : ∀ z, read 0 z = z
  tracks : ∀ z, Continuous fun t => read t z
  correct : ∀ t z, ans z ↔ ans (read t z)
  ray : ∀ t, ∃ r : ℝ, 0 < r ∧ read t (1,e) = r • ((1,e) : W)

def Available (ans : (ℝ × V) → Prop) (e : V) (P : End V) :=
  ∃ A : Reports ans e, ExtendsReadings e (A.read 1) P

def SignalMemory (ans : (ℝ × V) → Prop) :=
  ∃ e : V, ‖e‖ = 1 ∧ FiniteTest (side e) (Available ans e)

variable {ans : (ℝ × V) → Prop} (ok : ∀ z, ans z ↔ Future z)

def Reports.taken (ok : ∀ z, ans z ↔ Future z) (f : Reports ans e) : RayPath e where
  charts t := {
    act := f.read t
    moves z u := (ok _).mp ((f.correct t z).mp ((ok _).mpr u)) }
  start := f.start
  tracks := f.tracks
  reflects t z u := (ok _).mp ((f.correct t z).mpr ((ok _).mpr u))
  ray := f.ray

def RayPath.reports (ok : ∀ z, ans z ↔ Future z) (f : RayPath e) : Reports ans e where
  read t := (f.charts t).act
  start := f.start
  tracks := f.tracks
  correct t z := (ok _).trans
    (Iff.trans ⟨(f.charts t).moves z,f.reflects t z⟩ (ok _).symm)
  ray := f.ray

include ee ok in
theorem available_iff : Available ans e P ↔ g.FreeEnd e P := by
  rw [← ray_end ee]
  constructor
  · rintro ⟨f,h⟩
    let a := f.taken ok
    have q := exact_screen ee (a.reflects 1) (a.ray 1)
    exact ⟨a,q.unique (unit_seen ee (a.reflects 1) (a.ray 1)) h⟩
  · rintro ⟨f,rfl⟩
    exact ⟨f.reports ok,unit_seen ee (f.reflects 1) (f.ray 1)⟩

include ee in
theorem signal_test :
    FiniteTest (side e) (Available ans e) ↔ g.CanTell e (Available ans e) := by
  have eq : side e = (fun x => g.dot e x = 0) := funext (fun x => propext (side_iff ee x))
  rw [eq]
  exact Iff.rfl

include ok in
theorem signal_dimension (g : Metric V) : SignalMemory ans ↔ Module.finrank ℝ V = 3 := by
  rw [← rank_iff (g := g)]
  constructor
  · rintro ⟨e,u,s⟩
    have q : g.dot e e = 1 := by rw [g.square,u,one_pow]
    have n : e ≠ 0 := norm_ne_zero_iff.mp (by rw [u]; norm_num)
    exact ((signal_test (ans := ans) q).mp s).necessary n
      (fun _ z => (available_iff q ok).mpr z.free) (fun _ => (available_iff q ok).mp)
  · rintro ⟨e,a,b,p⟩
    have t := p.ee
    rw [g.square] at t
    exact ⟨e,by nlinarith [norm_nonneg e],(signal_test (ans := ans) p.ee).mpr
      (p.can_tell (fun _ z => (available_iff p.ee ok).mpr z.free)
        (fun _ => (available_iff p.ee ok).mp))⟩

end
end Radar.Metric
