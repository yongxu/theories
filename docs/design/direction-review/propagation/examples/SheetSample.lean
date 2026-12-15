import SheetTidal

/-! Reduce the source measurement to a finite set of local
tidal readings at a single event and the local energy density. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

structure Sample where
  main : ℝ
  ahead : ℝ
  aside : ℝ
  axial : ℝ
  energy : ℝ

namespace Sample
variable (r : Sample)

def radiation := 4*(r.main-r.ahead)/3
def mixed := (4*r.ahead-r.main)/3
def plane := (25*r.main-16*r.aside)/9
def bend := r.axial-2*r.mixed+r.plane
def offset := 2*r.mixed+r.plane
def fits (j Λ : ℝ) := r.radiation = j*r.energy ∧ r.axial = r.plane ∧ r.offset = Λ

end Sample

variable [FiniteDimensional ℝ V] (m : Potential) {b : ℝ × V}

def read (q : (ℝ × V) → ℝ) (x v b : W) : Sample where
  main := S.tide m x v S.a
  ahead := S.tide m x (boost v (S.turn v)) S.a
  aside := S.tide m x (boost v b) S.a
  axial := S.tide m x v (S.turn v)
  energy := S.matter q x v v

variable {S} (s : S.Rider v) (d : S.Second b) (q : (ℝ × V) → ℝ)
include s d

theorem Rider.sample (i : x ∈ S.zone) :
    (S.read m q x v b).radiation = S.response m d x v ∧
    (S.read m q x v b).mixed = S.mixedValue m d x ∧
    (S.read m q x v b).plane = S.sectionValue m d x ∧
    (S.read m q x v b).axial = S.axisValue m d x := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Sample.radiation,read,s.boost_tide m d i,s.tide m i,S.corrected m d i s.forward]
    ring
  · simp only [Sample.mixed,read,s.boost_tide m d i,s.tide m i,mixedValue,S.first_cross m d i]
    ring
  · simp only [Sample.plane,read,s.tilt_tide m d i]
    ring
  simp only [read,s.axis_tide m i,axisValue,S.along m d i]

theorem Rider.recovers (i : x ∈ S.zone) :
    (S.read m q x v b).bend = (S.device d).difference (S.curvature m x) := by
  obtain ⟨_,u,t,r⟩ := s.sample m d q i
  rw [Sample.bend,u,t,r,axisValue,sectionValue,mixedValue,S.along m d i,S.first_cross m d i,
    S.across m d i,S.difference m d i]
  ring

theorem Rider.local_test (n : S.active = 2) (i : x ∈ S.zone) (j Λ : ℝ) :
    S.FieldLaw m x (S.matter q x) (2*j) Λ ↔
    (S.read m q x v b).fits j Λ ∧ (Λ = 0 ∨ S.Full) := by
  obtain ⟨a,u,t,r⟩ := s.sample m d q i
  rw [S.local_iff m d n i s.forward,Sample.fits,Sample.offset,a,u,t,r]
  rfl

end Sheet
end
end Radar.Optics
