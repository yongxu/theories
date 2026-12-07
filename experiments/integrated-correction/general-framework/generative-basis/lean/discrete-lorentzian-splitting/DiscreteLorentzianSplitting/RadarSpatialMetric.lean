import Becoming.Kernel.Modal
import DiscreteLorentzianSplitting.DiscreteBusemannAndCoRays

/-!
# Purely Causal Radar Spatial Metric, Minkowski 2D Splitting, and Curved-Cone Countermodel (`DiscreteLorentzianSplitting.RadarSpatialMetric`)

Pure `0`-axiom `[]`, `Init`-only `L1` module extending `Becoming.Kernel.Modal` and
`DiscreteLorentzianSplitting.DiscreteBusemannAndCoRays` without `Mathlib`, `Std`, `Lean`,
`propext`, `Classical.choice`, `Quot.sound`, `sorry`, `admit`, or `axiom`.

Formalizes:
1. **Computable causal radar hitting distance (`firstHitAux`, `RadarCausalSlice`, `radarDist`):**
   Defines the earliest future hitting time `radarDist R p q` from `(p, 0)` to worldline `q`
   via bounded search over the decidable causal relation `leBool`.
2. **Spatial metric laws (`radarDist_self`, `radarDist_triangle`, `radarDist_symm_of_time_reversal`):**
   Proves reflexivity (`radarDist R p p = 0`), the triangle inequality
   `radarDist R p r ≤ radarDist R p q + radarDist R q r` directly from causal transitivity and
   worldline shift invariance, and symmetry `radarDist R p q = radarDist R q p` from any
   order-reversing `TimeReversalInvolution`.
3. **2D Minkowski lattice isometric splitting (`minkowskiSpace`, `minkowskiSlice`, `minkowskiGrid2D_splits_isometrically`):**
   Constructs `minkowskiSpace : SignedCausalSpace (Int × Int)` and proves that `Int × Int`
   splits isometrically along `(t, x)` with `radarDist minkowskiSlice x y = Int.natAbs (y - x)`.
4. **Sharp curved-cone countermodel (`flatParallelSpace`, `curvedConeSpace`, `curved_cone_gap_strictly_positive`):**
   Constructs two `SignedCausalSpace (Int × Bool)` models sharing the identical base line `γ`,
   identical causal order everywhere, and identical on-line proper time, yet splitting
   `ZeroOffLineBusemannGap` (`0` vs. `2 > 0`). Via `Becoming.Kernel.Modal.agree_refutes_closed_cert`
   and `widening_refines_separates`, no line-only certificate can detect global splitting, while
   widening to off-line Busemann gap strictly separates flat vs. curved regimes.
-/

namespace DiscreteLorentzianSplitting

open Becoming.Kernel.Modal

/-! ## 1. Shared `0`-Axiom `Int` Helpers and Computable Bounded Search `firstHitAux` -/

theorem int_sub_telescope (a b c : Int) : (b - a) + (c - b) = c - a := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      int_add_comm b (-a), int_add_assoc (-a) b (c + -b),
      ← int_add_assoc b c (-b), int_add_comm b c, int_add_assoc c b (-b),
      int_add_neg_cancel, int_add_zero_eq, int_add_comm (-a) c]

theorem int_sub_add_sub_pair (a b u v : Int) : (a - u) + (b - v) = (a + b) - (u + v) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_neg_add_eq]
  calc a + -u + (b + -v)
      = a + (-u + (b + -v)) := int_add_assoc a (-u) (b + -v)
    _ = a + ((b + -v) + -u) := by rw [int_add_comm (-u) (b + -v)]
    _ = a + (b + (-v + -u)) := by rw [int_add_assoc b (-v) (-u)]
    _ = a + (b + (-u + -v)) := by rw [int_add_comm (-v) (-u)]
    _ = a + b + (-u + -v) := (int_add_assoc a b (-u + -v)).symm

theorem int_sub_le_sub_left_zero {a b : Int} (c : Int) (h : a ≤ b) : c - b ≤ c - a := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact int_add_le_add_both (int_le_refl c) (int_neg_le_neg_of_le h)

theorem int_sub_le_sub_right_zero {a b : Int} (c : Int) (h : a ≤ b) : a - c ≤ b - c := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact int_add_le_add_both h (int_le_refl (-c))

/-- Constructive `Bool` order check on `Int` without `propext` or `Classical`. -/
def intBle (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

theorem intBle_true_iff (a b : Int) : intBle a b = true ↔ a ≤ b := by
  unfold intBle
  cases h : b - a with
  | ofNat n =>
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    have h0 : (0 : Int) ≤ b - a := h ▸ Int.natCast_nonneg n
    have hAdd := int_add_le_add_both h0 (int_le_refl a)
    rw [int_zero_add_eq, int_sub_add_cancel_eq] at hAdd
    exact hAdd
  | negSucc n =>
    refine ⟨fun hFalse => Bool.noConfusion hFalse, fun hLe => ?_⟩
    have hSub := int_sub_le_sub_right_zero a hLe
    rw [int_sub_self_zero, h] at hSub
    cases hSub

/-- Earliest `d` in `[k, k + fuel]` satisfying `p d = true`, defaulting to `k + fuel`. -/
def firstHitAux (p : Nat → Bool) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => match p k with
    | true => k
    | false => firstHitAux p fuel (k + 1)

theorem firstHitAux_le_add (p : Nat → Bool) :
    ∀ (fuel k : Nat), firstHitAux p fuel k ≤ k + fuel
  | 0, k => Nat.le_refl k
  | fuel + 1, k => by
    change (match p k with | true => k | false => firstHitAux p fuel (k + 1)) ≤ k + (fuel + 1)
    cases hp : p k with
    | true => exact Nat.le_add_right k (fuel + 1)
    | false =>
      have ih := firstHitAux_le_add p fuel (k + 1)
      have hAssoc : k + 1 + fuel = k + (fuel + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 fuel]
      exact hAssoc ▸ ih

theorem firstHitAux_ge (p : Nat → Bool) :
    ∀ (fuel k : Nat), k ≤ firstHitAux p fuel k
  | 0, k => Nat.le_refl k
  | fuel + 1, k => by
    change k ≤ (match p k with | true => k | false => firstHitAux p fuel (k + 1))
    cases hp : p k with
    | true => exact Nat.le_refl k
    | false => exact Nat.le_trans (Nat.le_succ k) (firstHitAux_ge p fuel (k + 1))

theorem firstHitAux_le_of_true (p : Nat → Bool) :
    ∀ (fuel k m : Nat), k ≤ m → m ≤ k + fuel → p m = true → firstHitAux p fuel k ≤ m
  | 0, k, m, hkm, hmk, _ => Nat.le_of_eq (Nat.le_antisymm hmk hkm).symm
  | fuel + 1, k, m, hkm, hmk, hm => by
    change (match p k with | true => k | false => firstHitAux p fuel (k + 1)) ≤ m
    cases hp : p k with
    | true => exact hkm
    | false =>
      have hNe : k ≠ m := fun heq => by
        rw [heq, hm] at hp
        exact Bool.noConfusion hp
      have hStep : k + 1 ≤ m := Nat.lt_of_le_of_ne hkm hNe
      have hHi : m ≤ (k + 1) + fuel := by
        have hAssoc : (k + 1) + fuel = k + (fuel + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 fuel]
        exact hAssoc ▸ hmk
      exact firstHitAux_le_of_true p fuel (k + 1) m hStep hHi hm

theorem firstHitAux_spec (p : Nat → Bool) :
    ∀ (fuel k : Nat), p (k + fuel) = true → p (firstHitAux p fuel k) = true
  | 0, k, h => h
  | fuel + 1, k, h => by
    change p (match p k with | true => k | false => firstHitAux p fuel (k + 1)) = true
    cases hp : p k with
    | true => exact hp
    | false =>
      have hAssoc : (k + 1) + fuel = k + (fuel + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 fuel]
      exact firstHitAux_spec p fuel (k + 1) (hAssoc ▸ h)

theorem firstHitAux_eq_zero (p : Nat → Bool) (fuel : Nat) (h0 : p 0 = true) :
    firstHitAux p fuel 0 = 0 := by
  cases fuel with
  | zero => rfl
  | succ f =>
    change (match p 0 with | true => 0 | false => firstHitAux p f 1) = 0
    rw [h0]

/-! ## 2. Purely Causal Radar Hitting Distance on Spatial Slice `Slice` -/

/-- Causal space `X` foliated by shift-invariant timelike worldlines `worldline : Slice → Int → X`
with decidable causal precedence `leBool` and finite radar horizon `bound`. -/
structure RadarCausalSlice (X Slice : Type) where
  space : SignedCausalSpace X
  leBool : X → X → Bool
  le_iff : ∀ x y, leBool x y = true ↔ space.le x y
  worldline : Slice → Int → X
  shift_invariant : ∀ p q s t,
    space.le (worldline p s) (worldline q t) ↔
      space.le (worldline p 0) (worldline q (t - s))
  bound : Slice → Slice → Nat
  bound_hits : ∀ p q, space.le (worldline p 0) (worldline q (Int.ofNat (bound p q)))

/-- Forward radar hitting distance from `(p, 0)` to worldline `q`. -/
def radarDist {X Slice : Type} (R : RadarCausalSlice X Slice) (p q : Slice) : Nat :=
  firstHitAux (fun d => R.leBool (R.worldline p 0) (R.worldline q (Int.ofNat d))) (R.bound p q) 0

theorem radarDist_hits {X Slice : Type} (R : RadarCausalSlice X Slice) (p q : Slice) :
    R.space.le (R.worldline p 0) (R.worldline q (Int.ofNat (radarDist R p q))) := by
  apply (R.le_iff _ _).mp
  exact firstHitAux_spec (fun d => R.leBool (R.worldline p 0) (R.worldline q (Int.ofNat d)))
    (R.bound p q) 0 (by rw [Nat.zero_add]; exact (R.le_iff _ _).mpr (R.bound_hits p q))

theorem radarDist_le_of_le {X Slice : Type} (R : RadarCausalSlice X Slice) {p q : Slice} {d : Nat}
    (hHit : R.space.le (R.worldline p 0) (R.worldline q (Int.ofNat d))) :
    radarDist R p q ≤ d := by
  cases Nat.le_or_le d (R.bound p q) with
  | inl hLe =>
    have hTrue : R.leBool (R.worldline p 0) (R.worldline q (Int.ofNat d)) = true :=
      (R.le_iff _ _).mpr hHit
    exact firstHitAux_le_of_true _ (R.bound p q) 0 d (Nat.zero_le d) (Nat.zero_add _ ▸ hLe) hTrue
  | inr hGe =>
    have hBnd := firstHitAux_le_add
      (fun k => R.leBool (R.worldline p 0) (R.worldline q (Int.ofNat k))) (R.bound p q) 0
    rw [Nat.zero_add] at hBnd
    exact Nat.le_trans hBnd hGe

/-- **Radar Reflexivity (`radarDist_self`, `0` axioms):** `radarDist R p p = 0`. -/
theorem radarDist_self {X Slice : Type} (R : RadarCausalSlice X Slice) (p : Slice) :
    radarDist R p p = 0 := by
  apply firstHitAux_eq_zero
  exact (R.le_iff _ _).mpr (R.space.le_refl (R.worldline p 0))

/-- **Radar Triangle Inequality (`radarDist_triangle`, `0` axioms):**
Derived directly from causal transitivity (`R.space.le_trans`) and worldline shift invariance:
`radarDist R p r ≤ radarDist R p q + radarDist R q r`. -/
theorem radarDist_triangle {X Slice : Type} (R : RadarCausalSlice X Slice) (p q r : Slice) :
    radarDist R p r ≤ radarDist R p q + radarDist R q r := by
  have hpq : R.space.le (R.worldline p 0) (R.worldline q (Int.ofNat (radarDist R p q))) :=
    radarDist_hits R p q
  have hqr0 : R.space.le (R.worldline q 0) (R.worldline r (Int.ofNat (radarDist R q r))) :=
    radarDist_hits R q r
  have hqrShift : R.space.le (R.worldline q (Int.ofNat (radarDist R p q)))
      (R.worldline r (Int.ofNat (radarDist R p q + radarDist R q r))) := by
    apply (R.shift_invariant q r (Int.ofNat (radarDist R p q))
      (Int.ofNat (radarDist R p q + radarDist R q r))).mpr
    have hEq : Int.ofNat (radarDist R p q + radarDist R q r) - Int.ofNat (radarDist R p q) =
        Int.ofNat (radarDist R q r) := by
      change (Int.ofNat (radarDist R p q) + Int.ofNat (radarDist R q r)) -
          Int.ofNat (radarDist R p q) = Int.ofNat (radarDist R q r)
      rw [int_add_comm (Int.ofNat (radarDist R p q)) (Int.ofNat (radarDist R q r)),
          int_add_sub_cancel_eq]
    rw [hEq]
    exact hqr0
  exact radarDist_le_of_le R (R.space.le_trans hpq hqrShift)

/-- Time-reversal involution on a `RadarCausalSlice`, reversing causal order and negating
worldline parameter `t ↦ -t`. -/
structure TimeReversalInvolution {X Slice : Type} (R : RadarCausalSlice X Slice) where
  rev : X → X
  le_rev : ∀ x y, R.space.le x y → R.space.le (rev y) (rev x)
  worldline_rev : ∀ p t, rev (R.worldline p t) = R.worldline p (-t)

/-- **Radar Symmetry from Time-Reversal (`radarDist_symm_of_time_reversal`, `0` axioms):**
Every `TimeReversalInvolution` forces `radarDist R p q = radarDist R q p`. -/
theorem radarDist_symm_of_time_reversal {X Slice : Type} {R : RadarCausalSlice X Slice}
    (T : TimeReversalInvolution R) (p q : Slice) :
    radarDist R p q = radarDist R q p := by
  have symm_le : ∀ a b (d : Nat),
      R.space.le (R.worldline a 0) (R.worldline b (Int.ofNat d)) →
      R.space.le (R.worldline b 0) (R.worldline a (Int.ofNat d)) := by
    intro a b d h
    have hRev := T.le_rev _ _ h
    rw [T.worldline_rev, T.worldline_rev] at hRev
    have hNeg0 : -(0 : Int) = 0 := rfl
    rw [hNeg0] at hRev
    have hShift := (R.shift_invariant b a (- Int.ofNat d) 0).mp hRev
    have hSub0 : (0 : Int) - (- Int.ofNat d) = Int.ofNat d := by
      rw [int_sub_neg_add_eq, int_zero_add_eq]
    rw [hSub0] at hShift
    exact hShift
  have h1 : radarDist R p q ≤ radarDist R q p :=
    radarDist_le_of_le R (symm_le q p (radarDist R q p) (radarDist_hits R q p))
  have h2 : radarDist R q p ≤ radarDist R p q :=
    radarDist_le_of_le R (symm_le p q (radarDist R p q) (radarDist_hits R p q))
  exact Nat.le_antisymm h1 h2

/-! ## 3. Concrete 2D Minkowski Lattice Isometric Splitting (`minkowskiGrid2D_splits_isometrically`) -/

theorem int_natAbs_eq_parts : ∀ x : Int, Int.natAbs x = posPart x + negPart x
  | Int.ofNat n => (Nat.add_zero n).symm
  | Int.negSucc n => (Nat.zero_add (n + 1)).symm

theorem int_natAbs_subNatNat_le (a b : Nat) : Int.natAbs (Int.subNatNat a b) ≤ a + b := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    obtain ⟨k, hb, hS⟩ := subNatNat_of_lt hab
    rw [hS]
    change k + 1 ≤ a + b
    rw [hb, ← Nat.add_assoc]
    exact Nat.le_add_left (k + 1) (a + a)
  | inr hba =>
    rw [subNatNat_of_le hba]
    change a - b ≤ a + b
    exact Nat.le_trans (Nat.sub_le a b) (Nat.le_add_right a b)

theorem int_natAbs_add_le_zero (x y : Int) :
    Int.natAbs (x + y) ≤ Int.natAbs x + Int.natAbs y := by
  rw [int_natAbs_eq_parts x, int_natAbs_eq_parts y]
  have hEqXY : x + y = Int.subNatNat (posPart x + posPart y) (negPart x + negPart y) := by
    calc x + y = Int.subNatNat (posPart x) (negPart x) + Int.subNatNat (posPart y) (negPart y) :=
          (congrArg (· + y) (int_eq_subNatNat x)).trans
            (congrArg (Int.subNatNat (posPart x) (negPart x) + ·) (int_eq_subNatNat y))
      _ = Int.subNatNat (posPart x + posPart y) (negPart x + negPart y) :=
          int_add_subNatNat (posPart x) (negPart x) (posPart y) (negPart y)
  have hSum : Int.natAbs (x + y) ≤ (posPart x + posPart y) + (negPart x + negPart y) :=
    hEqXY ▸ int_natAbs_subNatNat_le (posPart x + posPart y) (negPart x + negPart y)
  rw [nat_add4_swap (posPart x) (posPart y) (negPart x) (negPart y)] at hSum
  exact hSum

theorem int_natAbs_sub_triangle (x y z : Int) :
    Int.natAbs (z - x) ≤ Int.natAbs (y - x) + Int.natAbs (z - y) := by
  rw [← int_sub_telescope x y z]
  exact int_natAbs_add_le_zero (y - x) (z - y)

/-- Concrete `2D` discrete Minkowski space on `Int × Int` (`(t, x)`). -/
def minkowskiSpace : SignedCausalSpace (Int × Int) where
  le p q := Int.ofNat (Int.natAbs (q.2 - p.2)) ≤ q.1 - p.1
  tau p q := (q.1 - p.1) - Int.ofNat (Int.natAbs (q.2 - p.2))
  le_refl p := by
    rw [int_sub_self_zero, int_sub_self_zero, Int.natAbs_zero]
    exact int_le_refl 0
  le_trans := by
    intro p q r hpq hqr
    have hTri : Int.ofNat (Int.natAbs (r.2 - p.2)) ≤
        Int.ofNat (Int.natAbs (q.2 - p.2)) + Int.ofNat (Int.natAbs (r.2 - q.2)) :=
      int_ofNat_le_of_le (int_natAbs_sub_triangle p.2 q.2 r.2)
    have hAdd := int_add_le_add_both hpq hqr
    rw [int_sub_telescope p.1 q.1 r.1] at hAdd
    exact int_le_trans hTri hAdd
  tau_nonneg := by
    intro p q hpq
    have hSub := int_sub_le_sub_right_zero (Int.ofNat (Int.natAbs (q.2 - p.2))) hpq
    rw [int_sub_self_zero] at hSub
    exact hSub
  tau_self p := by
    rw [int_sub_self_zero, int_sub_self_zero, Int.natAbs_zero]
    rfl
  reverse_triangle := by
    intro p q r _ _
    have hTri : Int.ofNat (Int.natAbs (r.2 - p.2)) ≤
        Int.ofNat (Int.natAbs (q.2 - p.2)) + Int.ofNat (Int.natAbs (r.2 - q.2)) :=
      int_ofNat_le_of_le (int_natAbs_sub_triangle p.2 q.2 r.2)
    have hSub := int_sub_le_sub_left_zero (r.1 - p.1) hTri
    rw [int_sub_add_sub_pair, int_sub_telescope p.1 q.1 r.1]
    exact hSub

/-- Decidable causal check on `minkowskiSpace` using `intBle` (`0`-axiom `Bool`). -/
def minkowskiLeBool (p q : Int × Int) : Bool :=
  intBle (Int.ofNat (Int.natAbs (q.2 - p.2))) (q.1 - p.1)

/-- Concrete `RadarCausalSlice` on `Int × Int` with spatial slice `Slice = Int`. -/
def minkowskiSlice : RadarCausalSlice (Int × Int) Int where
  space := minkowskiSpace
  leBool := minkowskiLeBool
  le_iff p q := intBle_true_iff _ _
  worldline x t := (t, x)
  shift_invariant p q s t := by
    change (Int.ofNat (Int.natAbs (q - p)) ≤ t - s) ↔
      (Int.ofNat (Int.natAbs (q - p)) ≤ (t - s) - 0)
    rw [int_sub_zero_eq]
  bound p q := Int.natAbs (q - p)
  bound_hits p q := by
    change Int.ofNat (Int.natAbs (q - p)) ≤ Int.ofNat (Int.natAbs (q - p)) - 0
    rw [int_sub_zero_eq]
    exact int_le_refl _

theorem minkowski_radarDist_eq (x y : Int) :
    radarDist minkowskiSlice x y = Int.natAbs (y - x) := by
  have hLe : radarDist minkowskiSlice x y ≤ Int.natAbs (y - x) := by
    apply radarDist_le_of_le
    change Int.ofNat (Int.natAbs (y - x)) ≤ Int.ofNat (Int.natAbs (y - x)) - 0
    rw [int_sub_zero_eq]
    exact int_le_refl _
  have hHit := radarDist_hits minkowskiSlice x y
  change Int.ofNat (Int.natAbs (y - x)) ≤ Int.ofNat (radarDist minkowskiSlice x y) - 0 at hHit
  rw [int_sub_zero_eq] at hHit
  exact Nat.le_antisymm hLe (int_le_of_ofNat_le hHit)

/-- Explicit time-reversal involution `(t, x) ↦ (-t, x)` on `minkowskiSlice`. -/
def minkowskiTimeReversal : TimeReversalInvolution minkowskiSlice where
  rev p := (-p.1, p.2)
  le_rev := by
    intro p q hpq
    change Int.ofNat (Int.natAbs (p.2 - q.2)) ≤ -p.1 - -q.1
    have hAbs : Int.natAbs (p.2 - q.2) = Int.natAbs (q.2 - p.2) := by
      have hNeg : p.2 - q.2 = -(q.2 - p.2) := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_neg_add_eq, Int.neg_neg, int_add_comm]
      rw [hNeg, Int.natAbs_neg]
    have hTime : -p.1 - -q.1 = q.1 - p.1 := by
      rw [Int.sub_eq_add_neg, Int.neg_neg, int_add_comm, ← Int.sub_eq_add_neg]
    rw [hAbs, hTime]
    exact hpq
  worldline_rev _ _ := rfl

/-- Record characterizing an isometric causal and proper-time product splitting `Int × Slice → X`
with respect to a `RadarCausalSlice`. -/
structure IsometricProductSplitting {X Slice : Type} (R : RadarCausalSlice X Slice)
    (Φ : Int × Slice → X) : Prop where
  fiber_lines : ∀ σ : Slice, IsCompleteTimelikeLine R.space (fun t => Φ (t, σ))
  causal_cone : ∀ (s t : Int) (p q : Slice),
    R.space.le (Φ (s, p)) (Φ (t, q)) ↔ Int.ofNat (radarDist R p q) ≤ t - s
  tau_cone : ∀ (s t : Int) (p q : Slice),
    R.space.tau (Φ (s, p)) (Φ (t, q)) = (t - s) - Int.ofNat (radarDist R p q)

/-- **2D Minkowski Grid Isometric Splitting (`minkowskiGrid2D_splits_isometrically`, `0` axioms):**
The concrete 2D Minkowski lattice `minkowskiSpace` splits isometrically over `(Int, radarDist)`
with symmetric radar metric `radarDist minkowskiSlice x y = Int.natAbs (y - x)`. -/
theorem minkowskiGrid2D_splits_isometrically :
    IsometricProductSplitting minkowskiSlice id ∧
    (∀ x y : Int, radarDist minkowskiSlice x y = radarDist minkowskiSlice y x) ∧
    (∀ x y z : Int, radarDist minkowskiSlice x z ≤
      radarDist minkowskiSlice x y + radarDist minkowskiSlice y z) := by
  refine ⟨?_, radarDist_symm_of_time_reversal minkowskiTimeReversal,
    radarDist_triangle minkowskiSlice⟩
  constructor
  · intro σ
    constructor
    · intro s t hst
      change Int.ofNat (Int.natAbs (σ - σ)) ≤ t - s
      rw [int_sub_self_zero, Int.natAbs_zero]
      have hSub := int_sub_le_sub_right_zero s hst
      rw [int_sub_self_zero] at hSub
      exact hSub
    · intro s t _
      change (t - s) - Int.ofNat (Int.natAbs (σ - σ)) = t - s
      rw [int_sub_self_zero, Int.natAbs_zero]
      exact int_sub_zero_eq (t - s)
  · intro s t p q
    rw [minkowski_radarDist_eq]
    exact Iff.rfl
  · intro s t p q
    rw [minkowski_radarDist_eq]
    rfl

/-! ## 4. Sharp Curved-Cone Countermodel (`curved_cone_gap_strictly_positive`) -/

/-- Two-worldline carrier `Int × Bool`: `false` is the base line `γ`, `true` is the off-line
worldline containing `twoLineOff = (0, true)`. -/
abbrev TwoLineCarrier := Int × Bool

/-- Distinguished complete timelike base line `γ(t) = (t, false)`. -/
def twoLineBase (t : Int) : TwoLineCarrier := (t, false)

/-- Off-line witness event `(0, true)`. -/
def twoLineOff : TwoLineCarrier := (0, true)

/-- Decidable `Bool` spatial offset (`0` on same worldline, `1` across worldlines). -/
def boolSep : Bool → Bool → Int
  | false, false => 0
  | true, true => 0
  | false, true => 1
  | true, false => 1

theorem boolSep_triangle (a b c : Bool) : boolSep a c ≤ boolSep a b + boolSep b c := by
  cases a <;> cases b <;> cases c <;> exact Int.NonNeg.mk _

theorem boolSep_nonneg (a b : Bool) : (0 : Int) ≤ boolSep a b := by
  cases a <;> cases b <;> exact Int.NonNeg.mk _

/-- Flat parallel two-line `SignedCausalSpace` where off-line events have zero Busemann gap. -/
def flatParallelSpace : SignedCausalSpace TwoLineCarrier where
  le p q := boolSep p.2 q.2 ≤ q.1 - p.1
  tau p q := q.1 - p.1
  le_refl p := by
    cases p.2 with
    | false =>
      change (0 : Int) ≤ p.1 - p.1
      rw [int_sub_self_zero]
      exact int_le_refl 0
    | true =>
      change (0 : Int) ≤ p.1 - p.1
      rw [int_sub_self_zero]
      exact int_le_refl 0
  le_trans := by
    intro p q r hpq hqr
    have hAdd := int_add_le_add_both hpq hqr
    rw [int_sub_telescope p.1 q.1 r.1] at hAdd
    exact int_le_trans (boolSep_triangle p.2 q.2 r.2) hAdd
  tau_nonneg := fun hpq => int_le_trans (boolSep_nonneg _ _) hpq
  tau_self p := int_sub_self_zero p.1
  reverse_triangle := by
    intro p q r _ _
    rw [int_sub_telescope p.1 q.1 r.1]
    exact int_le_refl _

/-- Curved-cone two-line `SignedCausalSpace`: identical causal order `le` and identical on-line
proper time to `flatParallelSpace`, but pinched off-line proper time `(q.1 - p.1) - 1`. -/
def curvedConeSpace : SignedCausalSpace TwoLineCarrier where
  le p q := boolSep p.2 q.2 ≤ q.1 - p.1
  tau p q := (q.1 - p.1) - boolSep p.2 q.2
  le_refl p := flatParallelSpace.le_refl p
  le_trans := flatParallelSpace.le_trans
  tau_nonneg := by
    intro p q hpq
    have hSub := int_sub_le_sub_right_zero (boolSep p.2 q.2) hpq
    rw [int_sub_self_zero] at hSub
    exact hSub
  tau_self p := by
    cases hb : p.2 with
    | false =>
      change (p.1 - p.1) - boolSep false false = 0
      rw [int_sub_self_zero]; rfl
    | true =>
      change (p.1 - p.1) - boolSep true true = 0
      rw [int_sub_self_zero]; rfl
  reverse_triangle := by
    intro p q r _ _
    have hSub := int_sub_le_sub_left_zero (r.1 - p.1) (boolSep_triangle p.2 q.2 r.2)
    rw [int_sub_add_sub_pair, int_sub_telescope p.1 q.1 r.1]
    exact hSub

/-- Line-only indistinguishability: two `SignedCausalSpace TwoLineCarrier` models agree on
every causal relation `le` and every on-line proper time `tau (twoLineBase s) (twoLineBase t)`. -/
def LineOnlyAgree (S₁ S₂ : SignedCausalSpace TwoLineCarrier) : Prop :=
  (∀ p q, S₁.le p q ↔ S₂.le p q) ∧
  (∀ s t, S₁.tau (twoLineBase s) (twoLineBase t) = S₂.tau (twoLineBase s) (twoLineBase t))

/-- Line-plus-cone observation adding off-line Busemann gap at `twoLineOff`. -/
def LineAndGapAgree (S₁ S₂ : SignedCausalSpace TwoLineCarrier) : Prop :=
  LineOnlyAgree S₁ S₂ ∧
  busemannGap S₁ twoLineBase twoLineOff 1 1 = busemannGap S₂ twoLineBase twoLineOff 1 1

/-- Vanishing Busemann gap predicate at `twoLineOff` along `twoLineBase`. -/
def ZeroOffLineBusemannGap (S : SignedCausalSpace TwoLineCarrier) : Prop :=
  busemannGap S twoLineBase twoLineOff 1 1 = 0

theorem twoLineBase_complete_flat : IsCompleteTimelikeLine flatParallelSpace twoLineBase := by
  constructor
  · intro s t hst
    change (0 : Int) ≤ t - s
    have hSub := int_sub_le_sub_right_zero s hst
    rw [int_sub_self_zero] at hSub
    exact hSub
  · intro _ _ _; rfl

theorem twoLineBase_complete_curved : IsCompleteTimelikeLine curvedConeSpace twoLineBase := by
  constructor
  · intro s t hst
    exact twoLineBase_complete_flat.causal hst
  · intro s t _
    change (t - s) - 0 = t - s
    exact int_sub_zero_eq (t - s)

theorem flat_vs_curved_busemann_gaps :
    busemannGap flatParallelSpace twoLineBase twoLineOff 1 1 = 0 ∧
    busemannGap curvedConeSpace twoLineBase twoLineOff 1 1 = 2 := by
  refine ⟨rfl, rfl⟩

theorem zero_lt_two_int : (0 : Int) < 2 := Int.NonNeg.mk 1

theorem two_ne_zero_int : (2 : Int) ≠ 0 := fun h => Int.ofNat.inj h |> Nat.noConfusion

/-- **Sharp Curved-Cone Gap & Line-Only Blindness Countermodel (`curved_cone_gap_strictly_positive`, `0` axioms):**
1. `flatParallelSpace` and `curvedConeSpace` agree identically on all causal orders and on-line
   proper times (`LineOnlyAgree`), while `flatParallelSpace` has `busemannGap = 0` and
   `curvedConeSpace` has strictly positive gap `busemannGap = 2 > 0`.
2. Via `Becoming.Kernel.Modal.agree_refutes_closed_cert`, no `LineOnlyAgree`-closed certificate
   can be both complete and sound for `ZeroOffLineBusemannGap`.
3. Widening to `LineAndGapAgree` strictly refines `LineOnlyAgree` and separates flat vs. curved
   cone regimes (`Becoming.Kernel.Modal.widening_refines_separates`). -/
theorem curved_cone_gap_strictly_positive
    (cert : SignedCausalSpace TwoLineCarrier → Prop)
    (hClosed : Closed LineOnlyAgree cert) :
    ((0 : Int) < busemannGap curvedConeSpace twoLineBase twoLineOff 1 1) ∧
    (((∀ S, cert S → ZeroOffLineBusemannGap S) → ¬ cert flatParallelSpace) ∧
     ¬ ((∀ S, ZeroOffLineBusemannGap S → cert S) ∧ (∀ S, cert S → ZeroOffLineBusemannGap S))) ∧
    ((¬ ∃ c : SignedCausalSpace TwoLineCarrier → Prop,
        Closed LineOnlyAgree c ∧ ∀ S, c S ↔ ZeroOffLineBusemannGap S) ∧
     ¬ LineAndGapAgree flatParallelSpace curvedConeSpace) := by
  have hAgree : LineOnlyAgree flatParallelSpace curvedConeSpace := by
    refine ⟨fun _ _ => Iff.rfl, fun s t => ?_⟩
    change t - s = (t - s) - 0
    exact (int_sub_zero_eq (t - s)).symm
  have hYes : ZeroOffLineBusemannGap flatParallelSpace := rfl
  have hNo : ¬ ZeroOffLineBusemannGap curvedConeSpace := by
    intro h
    change (2 : Int) = 0 at h
    exact two_ne_zero_int h
  have hRef := agree_refutes_closed_cert hAgree hYes hNo cert hClosed
  have hExactGap : ∃ c : SignedCausalSpace TwoLineCarrier → Prop,
      Closed LineAndGapAgree c ∧ ∀ S, c S ↔ ZeroOffLineBusemannGap S :=
    ⟨ZeroOffLineBusemannGap,
     fun _ hZ _ hPair => hPair.2.symm.trans hZ,
     fun _ => Iff.rfl⟩
  have hWide := widening_refines_separates
    (AgreeCoarse := LineOnlyAgree) (AgreeWide := LineAndGapAgree)
    (PropU := ZeroOffLineBusemannGap)
    (fun _ _ h => h.1) hAgree hYes hNo hExactGap
  exact ⟨zero_lt_two_int, ⟨hRef.1, hRef.2.2⟩, ⟨hWide.2.1, hWide.2.2.1⟩⟩

end DiscreteLorentzianSplitting
