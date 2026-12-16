import Directions

/-! The deficit survives both a freely chosen, unrestricted return
and an approximate endpoint. Only the outward leg uses the menu.
All observable quantities on the two sides are round-trip ones. -/
namespace Relay.Medium
noncomputable section
open Set
variable {G W I O T : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} (M : Medium L P) (E : Finset (Service G T))

theorem split_support (f : ℕ → G)
    (strict : ∀ i j, i ≠ j → M.clock.gauge.radar.time (f i+f j) <
      M.clock.gauge.radar.time (f i) + M.clock.gauge.radar.time (f j)) :
    ∃ (φ ψ : G →+ ℝ) (x : G), (∀ y, φ y ≤ M.clock.rate y) ∧
      (∀ y, ψ y ≤ M.clock.rate y) ∧ M.tight E φ ⊆ M.tight E ψ ∧
      φ x = M.clock.rate x ∧ ψ x < φ x := by
  by_contra! deny
  choose l b t using M.clock.gauge.support
  let tag (x) : Faces E := ⟨M.tight E (l x),fun _ h => h.1⟩
  have add (x y) (eq : tag x = tag y) : M.clock.rate (x+y) = M.clock.rate x + M.clock.rate y := by
    have inc : M.tight E (l y) ⊆ M.tight E (l x) := (congrArg Subtype.val eq.symm).subset
    have touch : l x y = M.clock.rate y :=
      le_antisymm (b _ _) ((t y).symm.le.trans (deny (l y) (l x) y (b y) (b x) inc (t y)))
    have r := b x (x+y)
    rw [map_add,touch] at r
    exact le_antisymm (M.clock.triangle x y) (by simpa only [t] using r)
  haveI : Finite (Faces E) := E.finite_toSet.powerset.to_subtype
  have inj : Function.Injective (fun i => (tag (f i),tag (-f i))) := by
    intro i j eq
    by_contra n
    have d := strict i j n
    simp only [Gauge.radar,Travel.gauge,neg_add,add _ _ (congrArg Prod.fst eq),
      add _ _ (congrArg Prod.snd eq)] at d
    linarith
  haveI := Finite.of_injective _ inj
  exact _root_.not_finite ℕ

theorem clock_distance {φ ψ : G →+ ℝ} (a : ∀ x, φ x ≤ M.clock.rate x)
    (b : ∀ x, ψ x ≤ M.clock.rate x) (x : G) :
    ψ x - φ x ≤ 2*M.clock.gauge.radar.time x := by
  have h := a (-x)
  rw [map_neg] at h
  simp only [Gauge.radar,Travel.gauge]
  linarith [b x]

theorem round_gap (f : ℕ → G)
    (strict : ∀ i j, i ≠ j → M.clock.gauge.radar.time (f i+f j) <
      M.clock.gauge.radar.time (f i) + M.clock.gauge.radar.time (f j)) :
    ∃ z : G, ∃ δ : ℝ, 0 < δ ∧ ∀ (n k r : ℕ) (u : G),
      M.Chain E (n • z + u) M.ref k →
      Delivers L r (P (n • z + u) M.ref) (P 0 M.ref) →
      n*(2*M.clock.gauge.radar.time z + δ) ≤ k + (r:ℝ) + 3*M.clock.gauge.radar.time u := by
  obtain ⟨φ,ψ,z,a,b,inc,touch,gap⟩ := M.split_support E f strict
  obtain ⟨C,p,le⟩ := M.compare E a inc
  obtain ⟨χ,d,back⟩ := M.clock.gauge.support (-z)
  have q : 0 < C+2 := by linarith
  refine ⟨z,(φ z-ψ z)/(C+2),div_pos (sub_pos.mpr gap) q,fun n k r u out ret => ?_⟩
  have ret' := M.translate ret (-(n • z + u))
  rw [neg_add_cancel,add_zero] at ret'
  have low := M.balance χ d ret'
  have high := M.balance φ a (M.chain_delivers E out)
  have both := M.add_losses E le out
  simp only [add_sub_cancel_right,map_neg,map_add,map_nsmul,nsmul_eq_mul] at low high both
  rw [map_neg] at back
  have dist := M.clock_distance a b u
  have comp := M.clock_distance a d u
  have extra : (n:ℝ)*((φ z-ψ z)/(C+2)) ≤
      (k:ℝ) - (n * φ z + φ u) + M.clock.gauge.radar.time u := by
    rw [← mul_div_assoc,div_le_iff₀ q]
    have hp := mul_nonneg p.le (M.clock.gauge.radar.pos u)
    linarith
  have s : 2*M.clock.gauge.radar.time z = φ z - χ z := by
    rw [touch]
    simp only [Gauge.radar,Travel.gauge] at back ⊢
    linarith
  rw [s]
  linarith

end
end Relay.Medium
