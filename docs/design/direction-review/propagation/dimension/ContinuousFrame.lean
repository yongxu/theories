import TwoTilts
import Mathlib.Topology.Order.IntermediateValue

/-! Keep a directed reference and let the apparatus move continuously
from rest. No choice of orientation or of a reflection group enters
the definition. We do not even require that each isometry be onto. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)


structure Frame (g : Metric V) (e : V) where
  atTime : ℝ → V →ₗ[ℝ] V
  start : ∀ x, atTime 0 x = x
  tracks : ∀ x, Continuous fun t => atTime t x
  axis : ∀ t, atTime t e = e
  iso : ∀ t x y, g.dot (atTime t x) (atTime t y) = g.dot x y

def Frame.still (e : V) : g.Frame e where
  atTime _ := LinearMap.id
  start _ := rfl
  tracks _ := continuous_const
  axis _ := rfl
  iso _ _ _ := rfl

theorem dot_cont {f h : ℝ → V} (u : Continuous f) (v : Continuous h) :
    Continuous fun t => g.dot (f t) (h t) := by
  have eq : (fun t => g.dot (f t) (h t)) = fun t =>
      (‖f t + h t‖^2 - ‖f t‖^2 - ‖h t‖^2) / 2 := by
    funext t
    linarith [g.polar (f t) (h t)]
  rw [eq]
  fun_prop

theorem normalized {x : V} (a : g.dot x x = 1) : unit x = x := by
  rw [g.square] at a
  have p : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  rw [unit,p,inv_one,one_smul]

variable {g} {e b w : V}

theorem half_turn (bb : g.dot b b = 1) (ww : g.dot w w = 1)
    (be : g.dot b e = 0) (we : g.dot w e = 0) (wb : g.dot w b = 0) :
    ∃ f : g.Frame e, ∀ x, f.atTime 1 x = g.mirror w (g.mirror b x) := by
  let y (s : ℝ) := (1-s) • b + s • w
  have ny (s : ℝ) : y s ≠ 0 := by
    intro eq
    have u := congrArg (fun x => g.dot w x) eq
    have v := congrArg (fun x => g.dot b x) eq
    simp [y,wb,g.sym b w,bb,ww] at u v
    linarith
  have cy : Continuous y := by unfold y; fun_prop
  let n (s : ℝ) := unit (y s)
  have cn : Continuous n :=
    (cy.norm.inv₀ fun s => norm_ne_zero_iff.mpr (ny s)).smul cy
  have ne (s : ℝ) : g.dot (n s) e = 0 := by
    apply g.unit_normal
    simp [y,be,we]
  have nn (s : ℝ) : g.dot (n s) (n s) = 1 := g.dot_unit (ny s)
  have h₀ : n 0 = b := by simp [n,y,normalized g bb]
  have h₁ : n 1 = w := by simp [n,y,normalized g ww]
  refine ⟨{
    atTime := fun s => (g.mirror (n s)).comp (g.mirror b)
    start := fun x => by simp only [LinearMap.comp_apply,h₀,g.twice bb]
    tracks := fun x => ?_
    axis := fun s => by simp only [LinearMap.comp_apply,g.fixed be,g.fixed (ne s)]
    iso := fun s x y => by simp only [LinearMap.comp_apply,g.isometry (nn s),g.isometry bb]
  },fun x => by simp only [LinearMap.comp_apply,h₁]⟩
  simp only [LinearMap.comp_apply,mirror_apply]
  exact continuous_const.sub ((continuous_const.mul
    (g.dot_cont cn continuous_const)).smul cn)

end
end Radar.Metric
