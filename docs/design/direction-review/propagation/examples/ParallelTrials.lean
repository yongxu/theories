import ExtendTrains

/-! In every constructed extension, all local solutions
with the specified three initial states give the same experiment.
The quantifier includes solutions not supplied as copies. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

open Optics Relay.Lattice LocalFrame CausalCuts

theorem same_observed {N : World} {x y : N.Site} {u v : ℝ × N.Space} {a b : ℝ}
    {P : N.model.Probe x u a} {Q : N.model.Probe y v b}
    (e : P.domain = Q.domain) (h : EqOn P.path Q.path Q.domain) :
    observed (N := N) P = observed (N := N) Q := by
  unfold observed
  rw [e]
  exact Set.EqOn.image_eq (fun _ i => h i.1)

variable {s c : ℝ} {e a b : E 3} (p : (euclidean 3).Basis3 e a b) (d : s^2 = 1)
local notation "O" => ((1,0) : ℝ × E 3)

def CompleteTrial (c : ℝ) {N : World}
    (r : Slice (panel p d).model (panel p d).geom N.model N.geom 0) :=
  ∀ (Q : N.model.Probe (r.point 0) (r.axis O) 0)
    (P : N.model.Probe (r.point 0) (r.axis O) 1)
    (B : N.model.Probe (r.point 0) (r.axis (launch e c)) 0),
    ∀ᶠ t in 𝓝[>] 0, t ∈ Q.domain ∧
      let R := N.model.frame.Reaches N.geom
      let C := pastOf R (Q.path t)
      ByTrains R (NullLink N) (C (observed (N := N) Q)) (C (observed (N := N) P))
        (C (observed (N := N) B)) s

variable (hc : 1 < c)
include hc

theorem any_trains {N : World} (r : Slice (panel p d).model (panel p d).geom
    N.model N.geom 0) (h : r.Trapped) : CompleteTrial p d c (N := N) r := by
  intro Q P B
  obtain ⟨Q',j,k,_⟩ := h.reflect Q
  obtain ⟨P',l,m,_⟩ := h.reflect P
  obtain ⟨B',n,o,_⟩ := h.reflect B
  have a := same_observed (N := N) (P := r.copy Q') (Q := Q) j k
  have b := same_observed (N := N) (P := r.copy P') (Q := P) l m
  have g := same_observed (N := N) (P := r.copy B') (Q := B) n o
  filter_upwards [image_trains p d hc (N := N) r Q' P' B'] with t v
  have u : t ∈ Q.domain := j ▸ (show t ∈ Q'.domain from v.1)
  have q : (r.copy Q').path t = Q.path t := k u
  refine ⟨u,?_⟩
  dsimp only
  rw [← q,← a,← b,← g]
  exact v.2

theorem even_trials (n : ℕ) :
    let N := (panel p d).pairs 0 0 n
    N.size = 4+2*n ∧ N.model.Solution N.geom 4 0 ∧ N.model.Pure N.geom ∧
    ∃ r : Slice (panel p d).model (panel p d).geom N.model N.geom 0,
      CompleteTrial p d c (N := N) r ∧
      Nonempty (N.model.Probe (r.point 0) (r.axis O) 0) ∧
      Nonempty (N.model.Probe (r.point 0) (r.axis O) 1) ∧
      Nonempty (N.model.Probe (r.point 0) (r.axis (launch e c)) 0) := by
  obtain ⟨i,j,k,r,h⟩ := panels p d n
  exact ⟨i,j,k,r,any_trains p d hc (N := (panel p d).pairs 0 0 n) r h,
    ⟨r.copy (flight p d 0)⟩,⟨r.copy (flight p d 1)⟩,⟨r.copy (shuttle p d hc)⟩⟩

end
end Radar.Radiation.Signal
