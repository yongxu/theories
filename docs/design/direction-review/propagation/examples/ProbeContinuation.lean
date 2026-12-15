import ChargedLaunch
import Mathlib.Analysis.ODE.Gronwall

/-! A particular solution does not yet predict the result
of a launch. Compare with any solution up to any common
positive time, using only regularity where the paths run. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Model
variable {M : Model U V} {x : U} {u : ℝ × V} {e : ℝ}

namespace Probe
variable (p q : M.Probe x u e) {t : ℝ}

def state (t : ℝ) := (p.path t,p.speed t)

theorem on_path (i : t ∈ p.domain) :
    HasDerivAt p.state (M.flow e (p.state t)) t := by
  have a := p.moves.force _ i
  rw [Pi.zero_apply,zero_add] at a
  exact (p.moves.moves _ i).prodMk a

theorem same (m : M.Ready) (a : 0 ≤ t) (i : t ∈ p.domain) (j : t ∈ q.domain) :
    p.state t = q.state t := by
  have b := (isPreconnected_iff_ordConnected.mp p.connected).out p.now i
  have c := (isPreconnected_iff_ordConnected.mp q.connected).out q.now j
  have h : ContinuousOn p.state (Icc 0 t) := fun _ r =>
    (p.on_path (b r)).continuousAt.continuousWithinAt
  have f : ContinuousOn q.state (Icc 0 t) := fun _ r =>
    (q.on_path (c r)).continuousAt.continuousWithinAt
  let D := p.state '' Icc 0 t ∪ q.state '' Icc 0 t
  have k : IsCompact D := (isCompact_Icc.image_of_continuousOn h).union
    (isCompact_Icc.image_of_continuousOn f)
  have z : LocallyLipschitzOn D (M.flow e) := by
    intro y hy
    have v : y.1 ∈ M.frame.region := by
      rcases hy with ⟨r,r',rfl⟩|⟨r,r',rfl⟩
      · exact p.moves.inside _ (b r')
      exact q.moves.inside _ (c r')
    obtain ⟨K,S,w,l⟩ := (m.flow v y.2 e).exists_lipschitzOnWith
    exact ⟨K,S,mem_nhdsWithin_of_mem_nhds w,l⟩
  obtain ⟨K,r⟩ := z.exists_lipschitzOnWith_of_compact k
  have d := ODE_solution_unique_of_mem_Icc_right (v := fun _ => M.flow e) (s := fun _ => D)
    (fun _ _ => r) h
    (fun _ w => (p.on_path (b (Ico_subset_Icc_self w))).hasDerivWithinAt)
    (fun _ w => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self w))) f
    (fun _ w => (q.on_path (c (Ico_subset_Icc_self w))).hasDerivWithinAt)
    (fun _ w => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self w)))
    (by simp only [state,p.start,q.start,p.initial,q.initial])
  exact d (right_mem_Icc.mpr a)

theorem same_path (m : M.Ready) (a : 0 ≤ t) (i : t ∈ p.domain) (j : t ∈ q.domain) :
    p.path t = q.path t := congrArg Prod.fst (p.same q m a i j)

end Probe
end Model
end
end Radar.Optics.Extra
