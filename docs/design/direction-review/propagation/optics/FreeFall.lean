import InitialBundle
import ScreenTrace

/-! Read the components of the initial-value solution. Each
connecting vector is an infinitesimal geodesic deviation. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {g : Metric V} {e a b : V} {p : g.Basis3 e a b}
  {x : U} {k : ℝ × V}

structure FreeFall (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b)
    (x : U) (k : ℝ × V) where
  pos : ℝ → U
  vel : ℝ → W
  start : pos 0 = x
  initial : vel 0 = k
  moves : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt pos (F.vec (pos s) (vel s)) s
  geodesic : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt vel (-F.omega p (pos s) (vel s) (vel s)) s

namespace FreeFall
variable (r : F.FreeFall p x k)

def rot (s : ℝ) := F.omega p (r.pos s) (r.vel s)

def Along (Y B : ℝ → W) :=
  ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt Y (B s - r.rot s (Y s)) s

structure Variation (u : V) where
  sep : ℝ → W
  rel : ℝ → W
  atOrigin : sep 0 = (0,u)
  atRest : rel 0 = 0
  speed : r.Along sep rel
  force : r.Along rel (fun s => -F.riem p (r.pos s) (sep s) (r.vel s) (r.vel s))

theorem near : Tendsto r.pos (𝓝 0) (𝓝 x) := by
  simpa only [r.start] using r.moves.self_of_nhds.continuousAt.tendsto

theorem inside (h : x ∈ F.region) : ∀ᶠ s in 𝓝 (0:ℝ), r.pos s ∈ F.region :=
  r.near.eventually (F.opened.mem_nhds h)

theorem parallel : r.Along r.vel 0 := by
  simpa [Along,rot] using r.geodesic

end FreeFall

structure Bundle (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b)
    (x : U) (k : ℝ × V) where
  ray : F.FreeFall p x k
  l : V
  m : V
  axes : g.Basis3 k.2 l m
  left : ray.Variation l
  right : ray.Variation m

private theorem leftD {f : ℝ → U × V} {d : U × V} {s : ℝ} (h : HasDerivAt f d s) :
    HasDerivAt (fun t => (f t).1) d.1 s :=
  (ContinuousLinearMap.fst ℝ U V).hasFDerivAt.comp_hasDerivAt s h

private theorem rightD {f : ℝ → U × V} {d : U × V} {s : ℝ} (h : HasDerivAt f d s) :
    HasDerivAt (fun t => (f t).2) d.2 s :=
  (ContinuousLinearMap.snd ℝ U V).hasFDerivAt.comp_hasDerivAt s h

def Launch.center {l m : V} (L : F.Launch p x k l m) : F.FreeFall p x k where
  pos := fun s => (L.beam s).1.1
  vel := fun s => (L.beam s).1.2
  start := by simp [L.initial]
  initial := by simp [L.initial]
  moves := L.evolves.mono fun _ h => leftD (leftD h)
  geodesic := L.evolves.mono fun _ h => rightD (leftD h)

theorem free_fall (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b)
    (h : x ∈ F.region) (u : W) : Nonempty (F.FreeFall p x u) := by
  obtain ⟨L⟩ := F.launch p h u 0 0
  exact ⟨L.center⟩

def Launch.bundle {l m : V} (L : F.Launch p x k l m) (axes : g.Basis3 k.2 l m) :
    F.Bundle p x k where
  ray := L.center
  l := l
  m := m
  axes := axes
  left := {
    sep := fun s => (L.beam s).2.1.1
    rel := fun s => (L.beam s).2.1.2
    atOrigin := by simp [L.initial]
    atRest := by simp [L.initial]
    speed := L.evolves.mono fun _ h => leftD (leftD (rightD h))
    force := L.evolves.mono fun _ h => rightD (leftD (rightD h)) }
  right := {
    sep := fun s => (L.beam s).2.2.1
    rel := fun s => (L.beam s).2.2.2
    atOrigin := by simp [L.initial]
    atRest := by simp [L.initial]
    speed := L.evolves.mono fun _ h => leftD (rightD (rightD h))
    force := L.evolves.mono fun _ h => rightD (rightD (rightD h)) }

theorem bundle (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b)
    (h : x ∈ F.region) (k : W) (one : k.1 = 1) (null : g.tensor k k = 0) :
    Nonempty (F.Bundle p x k) := by
  have n : g.dot k.2 k.2 = 1 := by
    rw [Metric.tensor_apply,one] at null
    linarith
  obtain ⟨l,m,q⟩ := p.extend_unit n
  obtain ⟨L⟩ := F.launch p h k l m
  exact ⟨L.bundle q⟩

end
end Radar.LocalFrame
