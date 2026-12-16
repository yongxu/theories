import RelabelClock
import SignalLeg

/-! Free fall and first-reception records transfer under relabeling.
Each clock may set its origin independently. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {l m n : V} (q : g.Basis3 l m n)
  {F H : LocalFrame (ℝ × V) (ℝ × V)} {O : Overlap F H} {c : ℝ}
variable (d : Relabel O g c) (C : Clock F p) (z : ℝ)

include d in
theorem Relabel.stationary {x : W} (h : x ∈ F.region) (v : W) :
    F.D v (O.factor g) x = 0 := by
  rw [F.D_congr h (g := fun _ => c^2) d.scale]
  simp [LocalFrame.D]

theorem Relabel.free (f : C.Free) : (d.moved q C z).Free := by
  intro s i
  let t := old c z s
  have m : t ∈ C.duration := i
  have k := C.inside _ m
  let v (y) := O.matrix (C.pos y) (C.vel y)
  have a : HasDerivAt v (-H.omega q (O.atPoint (C.pos t)) (v t) (v t)) t := by
    have j := (((O.regular k).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      _ (C.time _ m)).clm_apply (f _ m)
    have change := d.future.no_change p q k (d.stationary k) (C.vel t) (C.vel t)
    have eq : -H.omega q (O.atPoint (C.pos t)) (v t) (v t) =
        F.D (C.vel t) O.matrix (C.pos t) (C.vel t) +
        O.matrix (C.pos t) (-F.omega p (C.pos t) (C.vel t) (C.vel t)) := by
      rw [Overlap.difference,Overlap.adapted,sub_eq_zero] at change
      rw [map_neg,← change]
      unfold v
      abel
    rw [eq]
    exact j
  have b := (a.scomp s (old_deriv c z s)).const_smul c⁻¹
  change HasDerivAt (fun y => c⁻¹ • v (old c z y))
    (-H.omega q (O.atPoint (C.pos t)) (c⁻¹ • v t) (c⁻¹ • v t)) s
  rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,← smul_neg,← smul_neg]
  exact b

theorem Relabel.mem (i : t ∈ C.duration) : (c*t+z) ∈ (d.moved q C z).duration := by
  change old c z (c*t+z) ∈ C.duration
  rwa [undo d.positive]

theorem Relabel.position (t : ℝ) : (d.moved q C z).pos (c*t+z) = O.atPoint (C.pos t) := by
  change O.atPoint (C.pos (old c z (c*t+z))) = _
  rw [undo d.positive]

theorem Relabel.first {x : W} (h : x ∈ F.region) (a : First x C t) :
    First (O.atPoint x) (d.moved q C z) (c*t+z) := by
  refine ⟨d.mem q C z a.1,?_,?_⟩
  · rw [d.position]
    exact carries_path d.future a.2.1
  · intro s i e b
    have m : old c z s ∈ C.duration := i
    have k := old_increasing d.positive z e
    rw [undo d.positive] at k
    exact a.2.2 _ m k (d.reflects _ h _ (C.inside _ m) b)

end
end Radar.Gradiometer
