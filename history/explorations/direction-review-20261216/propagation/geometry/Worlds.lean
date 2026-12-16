import OperationalTest
import MetricClock
import Measuring
import Lattice

/-! Same named ports. Same answers to every finite log specified
in advance and every delivery question within any chosen horizon.
The two stable, reciprocal, freely variable geometries separate all
sites, yet have real dimensions three and four respectively. -/
namespace Relay.Lattice
noncomputable section
open Travel Set Radar

def euclidean (n : ℕ) : Radar.Metric (E n) where
  dot := innerₗ (E n)
  sym x y := real_inner_comm y x
  square := real_inner_self_eq_norm_sq

def A := roundUp three
def B := roundUp four

theorem bounded_four : B.LocallyFinite := by
  intro n
  exact (bounded n).subset (fun _ h => (inside four).mp h)

theorem finite_A (m : ℕ) : (A.hide B m).LocallyFinite :=
  A.hidden_finite B m bounded_four

theorem finite_B (m : ℕ) : (B.hide A m).LocallyFinite := by
  intro n
  exact (bounded_four n).subset (fun x h => (le_max_left (B.ticks x) _).trans
    (show (B.hide A m).ticks x ≤ n from h))

def AtDimension (D : Travel Sites) (n : ℕ) :=
  D.LocallyFinite ∧ ∃ (s : D.Separated) (a : Sites →+ E n),
    let M := D.realize s
    Function.Injective a ∧ Submodule.span ℝ (range a) = ⊤ ∧
    M.clock.gauge.Reciprocal ∧ (∀ x, ‖a x‖ = M.clock.gauge.radar.time x) ∧
    M.Freedom a ∧ (∀ t v, M.EventuallyCovers a t v ↔ ‖v‖ ≤ t) ∧
    Module.finrank ℝ M.clock.gauge.build.carrier = n

theorem at_dim {n : ℕ} {a : Sites →+ E n} (inj : Function.Injective a)
    (full : Submodule.span ℝ (range a) = ⊤)
    (C : Travel Sites) (m : ℕ) (finite : ((roundUp a).hide C m).LocallyFinite) :
    AtDimension ((roundUp a).hide C m) n := by
  let D := (roundUp a).hide C m
  let s : D.Separated := (roundUp a).hidden_sep C m (distinct a inj)
  let M := D.realize s
  have rate (x) : M.clock.rate x = ‖a x‖ := by
    rw [show M.clock = D from D.clock_eq s]
    exact ((roundUp a).hidden_rate C m x).trans (round_rate a x)
  obtain ⟨sync,size⟩ := faithful a M.clock rate
  have comp := uniform_iff.mp M.converting
  refine ⟨finite,s,a,inj,full,sync,size,(M.free_test comp sync full size).mpr ⟨euclidean n⟩,
    M.eventual a comp sync full size,?_⟩
  let model := M.clock.gauge.build
  obtain ⟨F,_⟩ := rigid model.position a model.generating full
    (fun x => (model.measured x).trans (size x).symm)
  exact F.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin

theorem split (F : Finset Sites) (N : ℕ) :
    ∃ C H : Travel Sites, AtDimension C 3 ∧ AtDimension H 4 ∧
      (∀ x ∈ F, C.ticks x = H.ticks x) ∧
      (∀ i j : Sites × ℕ, i.2 < N → (C.Edge i j ↔ H.Edge i j)) ∧
      ∀ x y k, k ≤ N →
        (Delivers C.wiring k (floorPort x ()) (floorPort y ()) ↔
         Delivers H.wiring k (floorPort x ()) (floorPort y ())) := by
  obtain ⟨m,le,h⟩ := A.logs B F N
  exact ⟨_,_,at_dim distinct_three full_three B m (finite_A m),
    at_dim distinct_four full_four A m (finite_B m),h,
    fun i j p => A.same_edge B m i j (p.trans_le le),
    fun x y _ p => A.table B (distinct three distinct_three)
      (distinct four distinct_four) m (p.trans le) x y⟩

end
end Relay.Lattice
