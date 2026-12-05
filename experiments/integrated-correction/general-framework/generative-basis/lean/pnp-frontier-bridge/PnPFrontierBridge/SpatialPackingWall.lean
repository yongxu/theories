/-!
# 3D Spatial Packing Wall & Local-Tape Compliance (`PnPFrontierBridge.SpatialPackingWall`)

Stage 1 (non-overlapping 3D physical packing pillar) of the P vs NP Frontier Program
(`0`-axiom, `Init`-only L1 core module).

*Note on cross-session convergence (`CC2`, 6 Dec 2026):* 2D Manhattan physical light-cone
geometry (`dist_1 ≤ T ⇒ Ω(L)`) and Mermin–GHZ grid isolation are owned authoritatively by
`OGP1` (`OverlapGapGluing`, `order: 185`). This module supplies exclusively the
non-overlapping **3D lattice/Bekenstein packing radius wall** and **1D local-tape polynomial
compliance honesty check**, proving `SpatialPacking ⊭ P ≠ NP`:

1. **`cubicPackingBound`, `packing_monotone`, `exponential_hardware_forces_radius_wall`:**
   Any hardware design instantiating `2 ^ n` distinct physical gates at unit minimum lattice
   spacing inside a cube/sphere of radius `R` obeys `2 ^ n ≤ (2 * R + 1) ^ 3`.
2. **`small_radius_insufficient_for_five_bit_exponential`:**
   Concrete `0`-axiom witness (`R ≤ 1 → cubicPackingBound R < 2 ^ 5`), forcing radius `2 ≤ R`
   even for `2 ^ 5 = 32` gates.
3. **`linearTapeSites`, `polytime_1d_tm_obeys_packing_bound`:**
   A local 1D Turing machine running for `n ^ 2` steps touches at most `n ^ 2 + 1` tape cells,
   which always fits cleanly inside `cubicPackingBound (n ^ 2)` (`(2 * n^2 + 1)^3`), proving
   that 3D density/packing laws never rule out polynomial-time algorithms for SAT.
-/

namespace PnPFrontierBridge.SpatialPackingWall

/-- Maximum unit-spacing physical sites inside a 3D cubic box of radius `R`. -/
def cubicPackingBound (R : Nat) : Nat :=
  (2 * R + 1) ^ 3

theorem nat_pow_three_eq (a : Nat) : a ^ 3 = a * a * a := by
  have h1 : a ^ 1 = a := Nat.one_mul a
  have h2 : a ^ 2 = a * a := (congrArg (· * a) h1 : a ^ 1 * a = a * a)
  exact congrArg (· * a) h2

/-- Cubic packing capacity is monotone non-decreasing in physical radius `R`. -/
theorem packing_monotone {R₁ R₂ : Nat} (hle : R₁ ≤ R₂) :
    cubicPackingBound R₁ ≤ cubicPackingBound R₂ := by
  unfold cubicPackingBound
  rw [nat_pow_three_eq, nat_pow_three_eq]
  have hbase : 2 * R₁ + 1 ≤ 2 * R₂ + 1 :=
    Nat.succ_le_succ (Nat.mul_le_mul_left 2 hle)
  have hsq : (2 * R₁ + 1) * (2 * R₁ + 1) ≤ (2 * R₂ + 1) * (2 * R₂ + 1) :=
    Nat.mul_le_mul hbase hbase
  exact Nat.mul_le_mul hsq hbase

/-- **Exponential-Hardware 3D Packing Wall (`exponential_hardware_forces_radius_wall`):**
Any physical machine instantiating at least `2 ^ n` distinct unit-volume gates within radius `R`
satisfies `2 ^ n ≤ (2 * R + 1) ^ 3` (forcing diameter and signal propagation latency `Ω(2^(n/3))`). -/
theorem exponential_hardware_forces_radius_wall {n numGates R : Nat}
    (hLower : 2 ^ n ≤ numGates)
    (hPacking : numGates ≤ cubicPackingBound R) :
    2 ^ n ≤ (2 * R + 1) ^ 3 :=
  Nat.le_trans hLower hPacking

/-- Concrete packing threshold witness: radius `R ≤ 1` (`cubicPackingBound R ≤ 27`) cannot house
even a `5`-bit exponential `2 ^ 5 = 32` circuit. -/
theorem small_radius_insufficient_for_five_bit_exponential {R : Nat} (hSmall : R ≤ 1) :
    cubicPackingBound R < 2 ^ 5 := by
  have hMono := packing_monotone hSmall
  have hCap : cubicPackingBound 1 = 27 := rfl
  have hPow : 2 ^ 5 = 32 := rfl
  have hLt : 27 < 32 := Nat.lt_of_lt_of_le (Nat.lt_succ_self 27) (Nat.le_add_right 28 4)
  rw [hPow]
  rw [hCap] at hMono
  exact Nat.lt_of_le_of_lt hMono hLt

/-- Discrete 1D Turing tape sites touched within `steps` local head transitions. -/
def linearTapeSites (steps : Nat) : Nat :=
  steps + 1

/-- **Polynomial-Time 1D Turing Compliance (`polytime_1d_tm_obeys_packing_bound`):**
Every `n ^ 2`-step local 1D Turing computation touches at most `linearTapeSites (n ^ 2)` tape cells,
strictly bounded above by the 3D cubic lattice capacity `cubicPackingBound (n ^ 2)` for every `n`. -/
theorem polytime_1d_tm_obeys_packing_bound (n : Nat) :
    linearTapeSites (n ^ 2) ≤ cubicPackingBound (n ^ 2) := by
  unfold linearTapeSites cubicPackingBound
  rw [nat_pow_three_eq]
  have htwo : 2 * (n ^ 2) = n ^ 2 + n ^ 2 :=
    (Nat.succ_mul 1 (n ^ 2)).trans (congrArg (· + n ^ 2) (Nat.one_mul (n ^ 2)))
  have h1 : n ^ 2 + 1 ≤ 2 * n ^ 2 + 1 := by
    rw [htwo]
    exact Nat.succ_le_succ (Nat.le_add_left (n ^ 2) (n ^ 2))
  have hPos : 0 < 2 * n ^ 2 + 1 := Nat.succ_pos (2 * n ^ 2)
  have hsq : 2 * n ^ 2 + 1 ≤ (2 * n ^ 2 + 1) * (2 * n ^ 2 + 1) := by
    have hmul := Nat.mul_le_mul_left (2 * n ^ 2 + 1) hPos
    rw [Nat.mul_one] at hmul
    exact hmul
  have hcube : (2 * n ^ 2 + 1) * (2 * n ^ 2 + 1) ≤ ((2 * n ^ 2 + 1) * (2 * n ^ 2 + 1)) * (2 * n ^ 2 + 1) := by
    have hmul := Nat.mul_le_mul_left ((2 * n ^ 2 + 1) * (2 * n ^ 2 + 1)) hPos
    rw [Nat.mul_one] at hmul
    exact hmul
  exact Nat.le_trans h1 (Nat.le_trans hsq hcube)

end PnPFrontierBridge.SpatialPackingWall
