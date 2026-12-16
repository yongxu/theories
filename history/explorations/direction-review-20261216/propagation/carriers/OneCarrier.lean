import FromReturn
import AllEffects

/-! A representation of the *signal labels* and *admissible
counts* of one port. The dimension is inferred, not provided.
This is an order isomorphism and a classification of additive
functions on the full cone. Using it for physical counters
requires a separate link from preparations to these labels,
with sufficient coverage and indistinguishability. -/
namespace Relay.Medium
noncomputable section
open Radar Radar.Carrier
open scoped ComplexOrder
variable {G W I O K Q V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → K → Port S} (M : Medium L P)
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Op" => Spin.Op

def Reached (a : G →+ V) (z : ℝ × V) := M.EventuallyCovers a z.1 z.2

structure Representation (a : G →+ V) (F : (ℝ × V) →ₗ[ℝ] Op) : Prop where
  injective : Function.Injective F
  surjective : ∀ A : Op, A.IsHermitian ↔ ∃ x, F x = A
  order : ∀ x y, M.Reached a (y-x) ↔ (F y - F x).PosSemidef
  signal : ∀ x, M.Reached a x ↔ (F x).PosSemidef
  weight : ∀ x, (F x).trace = (x.1 : ℂ)
  states : ∀ A : Op, A.PosSemidef ∧ A.trace = 1 ↔ ∃ u, ‖u‖ ≤ 1 ∧ F (ray u) = A
  light : ∀ u, (F (ray u)).det = 0 ↔ ‖u‖ = 1
  rule : ∀ f, Counts f ↔ ∃! A, Born F f A
  effects : ∀ A, Effect A ↔ ∃ f, Counts f ∧ Born F f A
  sharp : ∀ f u, Sharp f u → ∀ x, M.Reached a x →
    (F (ray u)*F x).trace = (f x : ℂ)

variable {M} {a : G →+ V} {g : Radar.Metric V}

theorem Reconstruction.future (h : M.Reconstruction a g) (z : ℝ × V) :
    M.Reached a z ↔ Future z :=
  (h.cone z).trans (g.future_iff z).symm

theorem Reconstruction.amplitudes (h : M.Reconstruction a g) (p : g.Three) :
    ∃ F, M.Representation a F := by
  obtain ⟨e,u,v,r⟩ := p
  refine ⟨asMatrix g e u v,fun _ _ => (unchanged r _ _).mp,represents r,
    fun x y => (h.future _).trans (ordered r x y).symm,
    fun x => (h.future x).trans (Carrier.future r x).symm,
    total_weight g e u v,density r,singular r,?_,?_,?_⟩
  · exact fun _ => ⟨Counts.rule r,fun ⟨_,b,_⟩ => Born.counts r b⟩
  · exact fun _ => ⟨realizes r,fun ⟨_,_,s⟩ => s.1⟩
  exact fun _ _ b _ i => sharp_trace r ((h.future _).mp i) b

variable (M)

theorem one_carrier [FiniteDimensional ℝ M.clock.gauge.build.carrier]
    (comp : Comparable L P) (sync : M.clock.gauge.Reciprocal)
    (mobile : M.Freedom M.clock.gauge.build.position)
    (T : Test M.clock.gauge.build.carrier Q) (r : T.Steering)
    {ε : ℝ} (c : T.Stable ε) (b : T.Contrast ε) :
    FourOnly M.SendsBefore ∧ FourOnly M.ReturnsBefore ∧
    Module.finrank ℝ (ℝ × M.clock.gauge.build.carrier) = 4 ∧
    ∃ F, M.Representation M.clock.gauge.build.position F := by
  obtain ⟨s,t,_,d,_,h,p⟩ := M.return_dimension comp sync mobile T r c b
  exact ⟨s,t,d,h.amplitudes p⟩

end
end Relay.Medium
