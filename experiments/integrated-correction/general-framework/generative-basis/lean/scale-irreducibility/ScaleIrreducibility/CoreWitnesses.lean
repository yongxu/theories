import ScaleIrreducibility.CoreTheory

/-!
# Scale Irreducibility Concrete Witnesses (`ScaleIrreducibility.CoreWitnesses`)

Split leaf for `ScaleIrreducibility.Core`: explicit positive-drain and cross-supply
withdrawal non-vacuity witnesses.
-/

namespace ScaleIrreducibility

open Becoming
open Generative

/-- Non-vacuity witness for `additive_drain_breaches_pos`: `r t := r₀ - t * δ` satisfies the
saturating drain premise for every `r₀, δ : Nat`. -/
theorem additive_drain_breaches_pos_witness (r₀ δ : Nat) :
    ∀ t, r₀ - (t + 1) * δ ≤ (r₀ - t * δ) - δ := fun t =>
  Nat.le_of_eq ((congrArg (r₀ - ·) (Nat.succ_mul t δ)).trans (Naturals.sub_sub r₀ (t * δ) δ).symm)

/-- Explicit boundary (Astra counterexample): identical solo consumers exhaust under clamped
draining dynamics (non-vacuously inhabited for every `r0`), whereas identical consumers CAN rescue
each other via symmetric resource pooling without component-type asymmetry. -/
theorem symmetric_harvest_pooling_rescues :
    (∀ r0 : Nat, ∃ r : Nat → Nat, r 0 = r0 ∧ ∀ k, r (k + 1) = r k - 1) ∧
    (∀ r0 : Nat, ∀ r : Nat → Nat, r 0 = r0 →
      (∀ k, r (k + 1) = r k - 1) → r r0 = 0 ∧ ¬ (1 ≤ r r0)) ∧
    (∃ r1 r2 : Nat → Nat, r1 0 = 1 ∧ r2 0 = 1 ∧
      ∀ (h : Nat → Bool) (t : Nat),
        let h1 := fun k => if h k then 2 else 0
        let h2 := fun k => if h k then 0 else 2
        1 ≤ r1 t ∧ 1 ≤ r2 t ∧
        r1 (t + 1) + 1 = r1 t + (h1 t + h2 t) / 2 ∧
        r2 (t + 1) + 1 = r2 t + (h1 t + h2 t) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r0
    exact ⟨fun k => r0 - k, Nat.sub_zero r0, fun _ => rfl⟩
  · intro r0 r hr0 hStep
    have hInv : ∀ k, r k = r0 - k := by
      intro k
      induction k with
      | zero => exact hr0
      | succ k ih => rw [hStep k, ih]; rfl
    have hZ : r r0 = 0 := by rw [hInv r0, Nat.sub_self]
    refine ⟨hZ, fun h1 => ?_⟩
    have hBad : 1 ≤ 0 := hZ ▸ h1
    exact Nat.not_succ_le_zero 0 hBad
  · refine ⟨fun _ => 1, fun _ => 1, rfl, rfl, ?_⟩
    intro h t
    refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_, ?_⟩ <;>
    · dsimp only
      cases h t <;> rfl


def simClampTraj (r0 : Nat) (step : Nat → Nat → Nat) : Nat → Nat
  | 0 => r0
  | t + 1 => step t (simClampTraj r0 step t)

/-- Non-vacuity witness for `crossSupply_withdrawal_kills_both`: explicitly inhabits
`(rA_b, rB_a, sendA, sendB)` satisfying every hypothesis of `crossSupply_withdrawal_kills_both`
for arbitrary positive `q`, cutoff time `T0`, and initial reserves `(rB0, rA0)`. -/
theorem crossSupply_withdrawal_witness_inhabited (q T0 rB0 rA0 : Nat) :
    ∃ rA_b rB_a sendA sendB : Nat → Nat,
      (∀ t, rB_a (t + 1) = rB_a t + sendA t - q) ∧
      (∀ t, rA_b (t + 1) = rA_b t + sendB t - 1) ∧
      (∀ t, T0 ≤ t → sendA t = 0) ∧
      (∀ t, rB_a t < q → sendB t = 0) ∧
      rB_a T0 = rB0 ∧ rA_b 0 = rA0 := by
  let rB_a : Nat → Nat := fun t => match Nat.ble (t + 1) T0 with | true => rB0 | false => rB0 - (t - T0) * q
  let sendA : Nat → Nat := fun t => match Nat.ble (t + 1) T0 with | true => q | false => 0
  let sendB : Nat → Nat := fun t => match Nat.ble (rB_a t + 1) q with | true => 0 | false => 1
  let rA_b : Nat → Nat := simClampTraj rA0 (fun t cur => cur + sendB t - 1)
  refine ⟨rA_b, rB_a, sendA, sendB, ?_, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro t
    dsimp only [rB_a, sendA]
    cases h1 : Nat.ble (t + 1 + 1) T0 with
    | true =>
        have ht1 : t + 1 ≤ T0 := Nat.le_trans (Nat.le_succ _) (natBle_true_to_le h1)
        have hTrue1 : Nat.ble (t + 1) T0 = true := le_to_natBle_true ht1
        rw [hTrue1]
        exact (Naturals.add_sub_cancel rB0 q).symm
    | false =>
        cases h0 : Nat.ble (t + 1) T0 with
        | true =>
            have hLe : t + 1 ≤ T0 := natBle_true_to_le h0
            have hNotSucc : ¬ (t + 1 + 1 ≤ T0) := fun h => by
              have hFalse := h1
              rw [le_to_natBle_true h] at hFalse
              exact Bool.noConfusion hFalse
            have hT0Eq : t + 1 = T0 := Nat.le_antisymm hLe (Nat.not_lt.mp fun hLt => hNotSucc hLt)
            rw [hT0Eq, Nat.sub_self, Nat.zero_mul, Nat.sub_zero]
            exact (Naturals.add_sub_cancel rB0 q).symm
        | false =>
            have hGt : T0 < t + 1 := Nat.lt_of_not_ge (fun h => by
              have hb := le_to_natBle_true h
              rw [h0] at hb
              exact Bool.noConfusion hb)
            have hGe : T0 ≤ t := Nat.le_of_lt_succ hGt
            have hSub : t + 1 - T0 = (t - T0) + 1 := nat_add_one_sub_of_le hGe
            dsimp only
            rw [hSub, Nat.succ_mul, nat_sub_add_eq_sub_sub, Nat.add_zero]
  · intro t ht
    dsimp only [sendA]
    cases h : Nat.ble (t + 1) T0 with
    | false => rfl
    | true => exact absurd (natBle_true_to_le h) (Nat.not_le_of_gt (Nat.lt_succ_of_le ht))
  · intro t ht
    dsimp only [sendB]
    have hBle : Nat.ble (rB_a t + 1) q = true := le_to_natBle_true ht
    rw [hBle]
  · dsimp only [rB_a]
    cases h : Nat.ble (T0 + 1) T0 with
    | false => rw [Nat.sub_self, Nat.zero_mul, Nat.sub_zero]
    | true => exact absurd (natBle_true_to_le h) (Nat.not_le_of_gt (Nat.lt_succ_self T0))


end ScaleIrreducibility
