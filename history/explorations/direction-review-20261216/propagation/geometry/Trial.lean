import Report
import Boosts

/-! Vary raw clocks and station reports. The infinitesimal readout
is required only on the clock and each actual translation. -/
namespace Relay.Travel
noncomputable section
open Set Radar
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (D : Travel G) (a : G →+ V)

/-- A first-order velocity attainable using the integer delivery tests. -/
def Can (v : V) :=
  ∃ (u : ℝ → ℝ × V) (r : ℝ → G →+ (ℝ × V)) (c : ℝ),
    u 0 = (1,0) ∧ (∀ x, r 0 x = (-D.gauge.drift x,a x)) ∧
    (∀ s, D.Passes (u s) (r s)) ∧ HasDerivAt u (c,v) 0 ∧
    ∀ x, DifferentiableAt ℝ (fun s => r s x) 0

def Free := Submodule.span ℝ {v | D.Can a v} = ⊤

theorem can_iff (sync : D.gauge.Reciprocal)
    (full : Submodule.span ℝ (range a) = ⊤)
    (size : ∀ x, ‖a x‖ = D.gauge.radar.time x) (v : V) :
    D.Can a v ↔ ∃ m : Motion V, m.drift = v := by
  constructor
  · rintro ⟨u,r,c,start,rest,passes,d,k⟩
    choose F tick site using fun s => (D.pass_iff sync full size).mp (passes s)
    let idC : Chart V := ⟨AddMonoidHom.id _,fun _ p => p⟩
    have ident (z) : (F 0).act z = z := by
      apply chart_unique full (F 0) idC ((tick 0).trans start) _ z
      intro x
      rw [site,start,rest]
      simp [Prod.smul_mk,idC]
    have dx (x : V) : DifferentiableAt ℝ (fun s => (F s).act (0,x)) 0 := by
      have hx : x ∈ Submodule.span ℝ (range a) := by rw [full]; trivial
      induction hx using Submodule.span_induction with
      | mem x p =>
        obtain ⟨y,rfl⟩ := p
        simp only [site]
        exact (d.differentiableAt.const_smul (D.gauge.drift y)).add (k y)
      | zero =>
        simp only [show ((0,0):ℝ × V) = 0 from rfl,map_zero]
        exact differentiableAt_const _
      | add x y _ _ l m =>
        simp only [show ((0,x+y) : ℝ × V) = (0,x) + (0,y) by simp,map_add]
        exact l.add m
      | smul t x _ p =>
        simp only [show ((0,t • x) : ℝ × V) = t • ((0,x):ℝ × V) by
          simp [Prod.smul_mk],Chart.linear]
        exact p.const_smul t
    have dh (z : ℝ × V) : DifferentiableAt ℝ (fun s => (F s).act z) 0 := by
      have eq (s) : (F s).act z = z.1 • u s + (F s).act (0,z.2) := by
        rw [← tick,← Chart.linear,← map_add]
        simp [Prod.smul_mk]
      simp only [eq]
      exact (d.differentiableAt.const_smul z.1).add (dx z.2)
    let m : Motion V := ⟨F,ident,fun z => deriv (fun s => (F s).act z) 0,
      fun z => (dh z).hasDerivAt⟩
    refine ⟨m,?_⟩
    change (deriv (fun s => (F s).act (1,0)) 0).2 = v
    simp only [tick,d.deriv]
  · rintro ⟨m,rfl⟩
    let u := fun s => (m.atTime s).act (1,0)
    let r (s : ℝ) : G →+ (ℝ × V) :=
      { toFun := fun x => (m.atTime s).act (0,a x) - D.gauge.drift x • u s
        map_zero' := by simp [Gauge.drift,show ((0,0):ℝ × V) = 0 from rfl]
        map_add' := fun x y => by
          rw [map_add,show ((0,a x+a y):ℝ × V) = (0,a x)+(0,a y) by simp,
            map_add,D.gauge.reciprocal_iff.mp sync,add_smul]
          abel }
    refine ⟨u,r,(m.slope (1,0)).1,m.start _,?_,?_,m.smooth _,?_⟩
    · intro x
      simp [r,u,m.start,Prod.smul_mk]
    · intro s
      refine (D.pass_iff sync full size).mpr ⟨m.atTime s,rfl,fun x => ?_⟩
      simp [r]
    · intro x
      exact (m.smooth (0,a x)).differentiableAt.sub
        ((m.smooth (1,0)).differentiableAt.const_smul (D.gauge.drift x))

theorem free_iff (sync : D.gauge.Reciprocal)
    (full : Submodule.span ℝ (range a) = ⊤)
    (size : ∀ x, ‖a x‖ = D.gauge.radar.time x) :
    D.Free a ↔ Nonempty (Radar.Metric V) := by
  have eq : {v | D.Can a v} = range (Motion.drift (V := V)) := by
    ext v
    exact D.can_iff a sync full size v
  rw [Free,eq,← Radar.Metric.exact_criterion]
  rfl

end
end Relay.Travel
