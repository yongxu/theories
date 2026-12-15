import DeliveryChords
import EchoOrder

/-! The same station and timestamp assignment represents all events
of every conformal clock example. This identifies the reachability
test, without inferring which labels a physical device will adopt. -/
namespace Relay
noncomputable section
open Filter Topology Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W I O T : Type*} {S : Survey W I O} {L : Lab W} {P : G → T → Port S}
open Radar Radar.Gradiometer
namespace Medium

/-- Only appointments and scalable communication are being
identified. No equation of motion is imposed on any clock. -/
structure Representation (M : Medium L P) (a : G →+ V) (N : ℕ → ℕ) where
  atEvent : (ℝ × V) → Appointment G
  placed : ∀ x, M.Placed a N (atEvent x) x
  signal : ∀ x y, M.Timely N (atEvent x) (atEvent y) ↔ Future (y-x)

variable {g : Radar.Metric V} {e b l : V} {p : g.Basis3 e b l}
  {A : Ruler (ℝ × V)} {x y : ℝ × V} {C R : Clock A.frame p} {r s t u : ℝ}
  {M : Medium L P} {a : G →+ V} {N : ℕ → ℕ}

theorem represent (full : Submodule.span ℝ (range a) = ⊤)
    (sync : M.clock.gauge.Reciprocal) (all : M.AllTargets a)
    (large : Tendsto N atTop atTop) : Nonempty (Representation M a N) := by
  choose F q using M.place a N large full
  exact ⟨F,q,fun x y => (q x).signal (q y) sync all large⟩

namespace Representation
variable (U : Representation M a N)

theorem injective : Function.Injective U.atEvent := by
  intro x y k
  have same : Future (y-x) := (U.signal x y).mp (by rw [k,U.signal]; simp [Future])
  have back : Future (x-y) := (U.signal y x).mp (by rw [k,U.signal]; simp [Future])
  change ‖y.2-x.2‖ ≤ y.1-x.1 at same
  change ‖x.2-y.2‖ ≤ x.1-y.1 at back
  apply Prod.ext
  · linarith [norm_nonneg (y.2-x.2),norm_nonneg (x.2-y.2)]
  · apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    linarith [norm_nonneg (y.2-x.2)]

def row (C : Clock A.frame p) : Stations G where
  window := C.duration
  interval := C.interval
  visit s := U.atEvent (C.pos s)

include p in
theorem joined (cv : Convex ℝ A.region) (i : x ∈ A.region) (j : y ∈ A.region) :
    M.Timely N (U.atEvent x) (U.atEvent y) ↔
      LocalFrame.Joined A.region (A.frame.causal g) x y := by
  rw [U.signal]
  exact ⟨fun f => segment_signal cv i j f g,needed p (A := A)⟩

theorem keeps (C : Clock A.frame p) : M.Waits N (U.row C) := by
  intro s t i j le
  exact (U.signal _ _).mpr (needed p (A := A) (C.reach i j le))

theorem first_iff (cv : Convex ℝ A.region) (i : x ∈ A.region) :
    M.Earliest N (U.atEvent x) (U.row C) t ↔ First x C t := by
  constructor
  · rintro ⟨m,q,k⟩
    exact ⟨m,(U.joined (p := p) cv i (C.inside _ m)).mp q,
      fun s h l f => k _ h l ((U.joined (p := p) cv i (C.inside _ h)).mpr f)⟩
  · rintro ⟨m,q,k⟩
    exact ⟨m,(U.joined (p := p) cv i (C.inside _ m)).mpr q,
      fun s h l f => k _ h l ((U.joined (p := p) cv i (C.inside _ h)).mp f)⟩

end Representation
end Medium
end
end Relay
