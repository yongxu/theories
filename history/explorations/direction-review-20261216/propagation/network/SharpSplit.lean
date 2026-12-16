import SameLog
import ExactRate
import Worlds
import FiniteReach
import Interaction

/-! A pair of reversible media. All observations at depths k and
program lengths l with k+l ≤ N, plus any prescribed finite list of
exact terminal times, do not fix the common cone dimension. -/
namespace Relay.TrackPlan
noncomputable section
open Lattice Radar Set

section
variable {G : Type*} [AddCommGroup G]

def Shape (D : TrackPlan G) (n : ℕ) (a : G →+ E n) :=
  ∃ h : Function.Surjective D.jump,
    let M := D.medium h
    M.clock.Separated ∧ M.clock.LocallyFinite ∧
    (∀ (w : List Key) x, D.play w.reverse (D.play w x) = x) ∧
    (∀ i, ∃ t : Finset (Site G), t.card ≤ 5 ∧ ∀ j,
      ((survey G).Direct D.controls i j ∨ (survey G).Direct D.controls j i) → j ∈ t) ∧
    Function.Injective a ∧ Submodule.span ℝ (range a) = ⊤ ∧
    D.Fits a ∧ (∀ d i, ‖D.location a (D.swap d i) - D.location a i‖ ≤ 1) ∧
    (∀ x, M.clock.rate x = ‖a x‖) ∧ M.clock.gauge.Reciprocal ∧
    (∀ x, ‖a x‖ = M.clock.gauge.radar.time x) ∧ M.Freedom a ∧
    (∀ t v, M.EventuallyCovers a t v ↔ ‖v‖ ≤ t) ∧
    Module.finrank ℝ M.clock.gauge.build.carrier = n

theorem Catalog.shape (C : Catalog G) {n : ℕ} (a : G →+ E n)
    (inj : Function.Injective a) (full : Submodule.span ℝ (range a) = ⊤)
    (q : ℕ → ℕ) (m : ℕ) : (C.layout a q m).Shape n a := by
  let M := C.lab a q m
  have rate := C.rate a q m
  obtain ⟨sync,size⟩ := Travel.faithful a M.clock rate
  have comp := uniform_iff.mp M.converting
  let D := C.layout a q m
  refine ⟨C.all,D.separate C.all,D.finite_clock C.all,D.play_reverse,D.width,
    inj,full,C.fits a q m,(C.layout a q m).one_hop a (C.fits a q m),
    rate,sync,size,(M.free_test comp sync full size).mpr ⟨euclidean n⟩,
    M.eventual a comp sync full size,?_⟩
  let model := M.clock.gauge.build
  obtain ⟨F,_⟩ := rigid model.position a model.generating full
    (fun x => (model.measured x).trans (size x).symm)
  exact F.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin

end

def SameData (D H : TrackPlan Sites) (F : Finset Sites) (N : ℕ) :=
  ∃ (a : Function.Surjective D.jump) (b : Function.Surjective H.jump),
    (∀ x ∈ F, (D.medium a).clock.ticks x = (H.medium b).clock.ticks x) ∧
    D.Indistinguishable H N ∧ ∀ x y n, n ≤ N →
      (Delivers D.controls n (terminal x ()) (terminal y ()) ↔
        Delivers H.controls n (terminal x ()) (terminal y ()))

theorem SameData.interactive {D H : TrackPlan Sites} {F : Finset Sites} {N : ℕ}
    (h : D.SameData H F N) {C : Type*} {k n : ℕ} (choose : Policy Sites C k)
    (c : C) {x y : State Sites} (budget : k+n ≤ N) (same : Agree (k+n) x y) :
    D.session choose n c x = H.session choose n c y := by
  obtain ⟨_,_,_,p,_⟩ := h
  exact p.adaptive choose n c budget same

theorem sharp_split (F : Finset Sites) (N : ℕ) :
    ∃ D H : TrackPlan Sites, D.Shape 3 three ∧ H.Shape 4 four ∧ D.SameData H F N := by
  obtain ⟨C⟩ := catalog_exists Sites
  obtain ⟨m,le,same,h⟩ := C.same (C.sizes three) (C.sizes four) F N
  exact ⟨_,_,C.shape three distinct_three full_three (C.sizes four) m,
    C.shape four distinct_four full_four (C.sizes three) m,
    C.all,C.all,h,fun w i z t => same w i z (t.trans le),
    fun x y _ a => same.table x y (a.trans le)⟩

end
end Relay.TrackPlan
