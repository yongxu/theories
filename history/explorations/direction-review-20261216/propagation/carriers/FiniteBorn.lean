import FiniteCounts
import OneCarrier

/-! The matrix formula is required only on genuine, finite,
integer-deadline deliveries. A single effect fits them all.
All effects yield admissible answers there. -/
namespace Relay.Medium
noncomputable section
open Set Radar Radar.Carrier
open scoped ComplexOrder
variable {G W I O K Q V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → K → Port S} {M : Medium L P}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a : G →+ V} {w f : ℕ → G → ℝ}

local notation "Op" => Spin.Op
variable {F : (ℝ × V) →ₗ[ℝ] Op} {A : Op}

def FitsSends (M : Medium L P) (a : G →+ V) (f : ℕ → G → ℝ)
    (F : (ℝ × V) →ₗ[ℝ] Op) (A : Op) :=
  Effect A ∧ ∀ k x, Delivers L k (P 0 M.ref) (P x M.ref) →
    (A*F (M.clock.label a k x)).trace = (f k x : ℂ)

theorem delivered_iff (M : Medium L P) (k : ℕ) (x : G) :
    Delivers L k (P 0 M.ref) (P x M.ref) ↔ M.clock.ticks x ≤ k :=
  (duration_le (M.reach x)).symm

variable (r : M.clock.Coordinates a) (h : M.Representation a F)
  (d : M.clock.Fair w)

include r in
theorem on_packets {m : (ℝ × V) → ℝ} (c : Born F m A) :
    M.FitsSends a f F A ↔ M.clock.Agrees a f m := by
  constructor
  · intro b k x p
    apply Complex.ofReal_injective
    rw [← c.2 _ (r.label_future p),b.2 k x ((M.delivered_iff _ _).mpr p)]
  intro b
  refine ⟨c.1,fun k x p => ?_⟩
  have t := (M.delivered_iff _ _).mp p
  rw [c.2 _ (r.label_future t),b k x t]

include r h d

theorem Representation.finite_rule :
    M.clock.Counter w f ↔ ∃! A, M.FitsSends a f F A := by
  constructor
  · intro c
    obtain ⟨m,s,b⟩ := c.extend d r
    obtain ⟨A,p,u⟩ := (h.rule m).mp s
    refine ⟨A,(on_packets r p).mpr b,fun B q => ?_⟩
    obtain ⟨n,t,j⟩ := (h.effects B).mp q.1
    have i := (on_packets r j).mp q
    refine u B ⟨q.1,fun z l => ?_⟩
    rw [j.2 z l,r.unique_count t s i b z l]
  rintro ⟨B,p,_⟩
  obtain ⟨m,s,c⟩ := (h.effects B).mp p.1
  exact r.restrict d s ((on_packets r c).mp p)

theorem Representation.finite_effect :
    Effect A ↔ ∃ f, M.clock.Counter w f ∧ M.FitsSends a f F A := by
  constructor
  · intro p
    obtain ⟨m,s,b⟩ := (h.effects A).mp p
    let f := fun k x => m (M.clock.label a k x)
    have u : M.clock.Agrees a f m := fun _ _ _ => rfl
    exact ⟨f,r.restrict d s u,(on_packets r b).mpr u⟩
  rintro ⟨_,_,c⟩
  exact c.1

end
end Relay.Medium
