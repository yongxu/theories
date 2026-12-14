import Services
import ClockExtension
import RoundTrip

/-! A sharp finite family of decoding services forces even the
unadjusted one-way rate to be supported by finitely many additive
clocks. Pair the directions to remove any synchronization hypothesis. -/
namespace Relay.Medium
noncomputable section
open Set
variable {G W I O T : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} (M : Medium L P) (E : Finset (Service G T))

abbrev Faces := ↥(↑E : Set (Service G T)).powerset

theorem finite_support (sharp : M.Sharp E) :
    ∃ (clocks : G → G →+ ℝ) (code : G → Faces E),
      (∀ x y, clocks x y ≤ M.clock.rate y) ∧
      (∀ x y, code x = code y → clocks x y = M.clock.rate y) := by
  choose f bound touch using M.clock.gauge.support
  let tag (x) : Faces E := ⟨M.tight E (f x),fun _ h => h.1⟩
  refine ⟨f,tag,bound,fun x y eq => ?_⟩
  have same : M.tight E (f y) = M.tight E (f x) := congrArg Subtype.val eq.symm
  obtain ⟨C,_,le⟩ := M.limit_comparison E sharp (φ := f y) (ψ := f x) (bound y) same.subset
  have h : f y y = M.clock.rate y := touch y
  have r := le y
  rw [h,sub_self,mul_zero] at r
  exact le_antisymm (bound x y) (by linarith)

theorem finite_radar (sharp : M.Sharp E) :
    ∃ code : G → Faces E × Faces E, ∀ x y, code x = code y →
      M.clock.gauge.radar.time (x+y) =
        M.clock.gauge.radar.time x + M.clock.gauge.radar.time y := by
  obtain ⟨f,c,b,h⟩ := M.finite_support E sharp
  have add (x y) (eq : c x = c y) : M.clock.rate (x+y) = M.clock.rate x + M.clock.rate y := by
    have r := b x (x+y)
    rw [map_add,h x x rfl,h x y eq] at r
    exact le_antisymm (M.clock.triangle x y) r
  refine ⟨fun x => (c x,c (-x)),fun x y e => ?_⟩
  simp only [Relay.Gauge.radar,Relay.Travel.gauge,neg_add,add x y (congrArg Prod.fst e),
    add (-x) (-y) (congrArg Prod.snd e)]
  ring

theorem no_strict_family (f : ℕ → G)
    (strict : ∀ i j, i ≠ j → M.clock.gauge.radar.time (f i+f j) <
      M.clock.gauge.radar.time (f i) + M.clock.gauge.radar.time (f j)) :
    ¬M.Sharp E := by
  intro h
  obtain ⟨c,add⟩ := M.finite_radar E h
  haveI : Finite (Faces E) := E.finite_toSet.powerset.to_subtype
  have inj : Function.Injective (c ∘ f) := by
    intro i j eq
    by_contra n
    exact (strict i j n).ne (add _ _ eq)
  haveI := Finite.of_injective _ inj
  exact _root_.not_finite ℕ

end
end Relay.Medium
