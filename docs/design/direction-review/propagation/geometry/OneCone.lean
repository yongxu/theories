import SharedRate
import LargeScale
import Boosts

/-! All starting stations and all mixed pairs of encodings use the same
integer scale and displacement. The actual implementation may differ.
Time differences are computed using two fixed site clocks. -/
namespace Relay.Gauge
noncomputable section
universe u
variable {G : Type u} [AddCommGroup G]

/-- Package the real span so subsequent changes of frame need only
refer to its measured properties. -/
structure Model (p : Gauge G) where
  carrier : Type u
  [normed : NormedAddCommGroup carrier]
  [space : NormedSpace ℝ carrier]
  position : G →+ carrier
  generating : Submodule.span ℝ (Set.range position) = ⊤
  measured : ∀ x, ‖position x‖ = p.radar.time x

attribute [instance] Model.normed Model.space

def build (p : Gauge G) : Model p where
  carrier := p.Space
  position := p.place
  generating := p.full
  measured := p.size

end
end Relay.Gauge

namespace Relay.Medium
noncomputable section
open Radar
universe u v w p q z
variable {W : Type u} {I : Type v} {O : Type w} {G : Type p} {T : Type q}
  {S : Survey W I O} {L : Lab W} [AddCommGroup G] {P : G → T → Port S}
  {V : Type z} [NormedAddCommGroup V] [NormedSpace ℝ V] (M : Medium L P)

def Covers (a : G →+ V) (t : ℝ) (v : V) := ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
  ∃ (n : ℕ) (x : G), N < n ∧ ‖a x - (n:ℝ) • v‖ < n*ε ∧
    ∀ y i j, ∃ k, Delivers L k (P y i) (P (y+x) j) ∧
      (k:ℝ) - (M.clock.gauge.drift (y+x) - M.clock.gauge.drift y) ≤ n*(t+ε)

theorem common_region (c : Comparable L P) (a : G →+ V) (t : ℝ) (v : V) :
    M.Covers a t v ↔ M.clock.Approachable a t v := by
  constructor
  · intro h N ε p
    obtain ⟨n,x,w,d,b⟩ := h N ε p
    refine ⟨n,x,w,d,fun y => ?_⟩
    obtain ⟨k,q,le⟩ := b y M.ref M.ref
    have r := M.translate q (-y)
    rw [neg_add_cancel,neg_add_cancel_left] at r
    have e : M.clock.ticks x ≤ k := (duration_le (M.reach x)).mpr r
    have m := (Nat.cast_le (α := ℝ)).mpr e
    linarith
  · rintro h N ε p
    obtain ⟨r,comp⟩ := c
    obtain ⟨m,hm⟩ := exists_nat_gt ((r:ℝ)/(ε/2))
    obtain ⟨n,x,w,d,b⟩ := h (max N m) (ε/2) (half_pos p)
    have pn := max_lt_iff.mp w
    have spare := (div_lt_iff₀ (half_pos p)).mp (hm.trans (Nat.cast_lt.mpr pn.2))
    refine ⟨n,x,pn.1,d.trans (by linarith [Nat.cast_nonneg (α := ℝ) r]),?_⟩
    intro y i j
    have u := M.translate (fastest (M.reach x)) y
    rw [add_zero] at u
    refine ⟨M.clock.ticks x+r,comp _ _ _ _ _ _ _ u,?_⟩
    rw [Nat.cast_add]
    linarith [b y]

theorem covered [Fintype T] (sync : M.clock.gauge.Reciprocal) (a : G →+ V)
    (full : Submodule.span ℝ (Set.range a) = ⊤)
    (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x) (t : ℝ) (v : V) :
    M.Covers a t v ↔ ‖v‖ ≤ t :=
  (M.common_region (uniform_iff.mp M.converting) a t v).trans
    (M.clock.region sync a full size t v)

theorem common_cone_on [Fintype T] (sync : M.clock.gauge.Reciprocal) (a : G →+ V)
    (full : Submodule.span ℝ (Set.range a) = ⊤)
    (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x) (frame : Mobile V) :
    ∃ g : Radar.Metric V, ∀ t x,
      M.Covers a t x ↔ 0 ≤ t ∧ 0 ≤ g.lorentz (t,x) (t,x) := by
  obtain ⟨g⟩ := produces_metric frame
  exact ⟨g,fun t x => (M.covered sync a full size t x).trans (g.future_iff (t,x))⟩

theorem common_cone [Fintype T] (sync : M.clock.gauge.Reciprocal)
    (frame : Mobile M.clock.gauge.build.carrier) :
    ∃ g : Radar.Metric M.clock.gauge.build.carrier, ∀ t x,
      M.Covers M.clock.gauge.build.position t x ↔ 0 ≤ t ∧ 0 ≤ g.lorentz (t,x) (t,x) :=
  M.common_cone_on sync _ M.clock.gauge.build.generating M.clock.gauge.build.measured frame

end
end Relay.Medium
