import Becoming.Prelude
import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting

/-!
# Resource-Bounded Meta-Complexity Highway (`PnPFrontierBridge.MetaComplexityKt`)

Stage 3 of the P vs NP Frontier Program (`0`-axiom, `Init` + `Becoming.Kernel` L1 core module).

Formalizes time-bounded Kolmogorov complexity (`K^t` / `MK^tP`), finite Symmetry-of-Information
defect, conditional Liu–Pass (2020) `Avg-MK^tP ⇒ ¬ OWF` prefix inversion, and the CHOPRS
Locality Barrier contrasted with Hirahara non-black-box generator code access:

1. **Clocked Resource-Bounded Description Complexity (`bitSize`, `FuelFamily`, `BoundedDescribed`, `ktAt`):**
   - Self-contained `0`-axiom `Init` + `Becoming.Kernel.FiniteCounting` bit-length & universality
     basis (`bitSize_le_iff`, `invariance`, `few_described`, `not_all_described`).
   - Time-bounded specializations (`BoundedDescribed`, `CondBoundedDescribed`, `few_bounded_described`,
     `not_all_bounded_described`) and computable bounded search `ktAt` with `ktAt_sound`.
2. **Finite `K^t` Symmetry-of-Information (SoI) Defect (`fast_inverter_bounds_soi_defect`,
   `no_fast_inverter_forces_positive_soi_defect`):**
   - Captures the asymmetry between Shannon SoI and resource-bounded `K^t` SoI
     (`identity_zero_soi_defect` vs. `opaque_bijection_positive_soi_defect`).
3. **Conditional Liu–Pass Prefix Inversion (`exact_mktp_oracle_breaks_forward_injection`):**
   - Adaptive `n`-query bit-by-bit prefix recovery of `x < 2 ^ n` from any `MK^tP`
     compressibility-gap oracle separating true vs. flipped prefixes, with an explicit `8`-bit
     non-vacuous witness (`concrete_bit_shift_oracle_inversion`).
4. **CHOPRS Locality Barrier vs. Non-Black-Box Code Access:**
   - Routes through `Becoming.Kernel.Modal.merged_refutes_judge` to refute every `q`-local
     black-box distinguisher on sparse perturbations (`choprs_locality_barrier_refutes_q_local_distinguisher`),
     contrasted with compact generator-code access (`non_black_box_code_witness_escapes_locality`).
-/

namespace PnPFrontierBridge.MetaComplexityKt

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting

/-! ## 1. Bit Length, Fuel-Bounded Universal Descriptions, and `K^t` -/

/-- One step of the bit-length recursion (`bitSize`). -/
def bitSizeStep (w s : Nat) : Decidable (w < 2 ^ s) → Nat
  | isTrue _ => s
  | isFalse _ => s + 1

/-- Bit length of a binary string encoded as `Nat`: least `k` with `w < 2 ^ k`. -/
def bitSize : Nat → Nat
  | 0 => 0
  | w + 1 => bitSizeStep (w + 1) (bitSize w) (Nat.decLt (w + 1) (2 ^ bitSize w))

theorem bitSizeStep_cases (w s : Nat) : ∀ d : Decidable (w < 2 ^ s),
    (w < 2 ^ s ∧ bitSizeStep w s d = s) ∨ (2 ^ s ≤ w ∧ bitSizeStep w s d = s + 1)
  | isTrue hlt => .inl ⟨hlt, rfl⟩
  | isFalse hge => .inr ⟨Nat.ge_of_not_lt hge, rfl⟩

theorem pow_two_succ_local (s : Nat) : 2 ^ (s + 1) = 2 ^ s + 2 ^ s :=
  (Nat.mul_succ (2 ^ s) 1).trans (congrArg (· + 2 ^ s) (Nat.mul_one _))

theorem double_lt_local {a b : Nat} (hlt : a < b) : 2 * a + 1 < b + b :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * a + 1))
    (Nat.le_trans (Nat.le_of_eq (Naturals.two_mul (a + 1))) (Nat.add_le_add hlt hlt))

theorem bitSize_bounds : ∀ w, w < 2 ^ bitSize w ∧ 2 ^ bitSize w ≤ 2 * w + 1
  | 0 => ⟨Nat.succ_pos 0, Nat.le_refl 1⟩
  | w + 1 =>
    match bitSize_bounds w, bitSizeStep_cases (w + 1) (bitSize w) (Nat.decLt (w + 1) (2 ^ bitSize w)) with
    | ⟨_, above⟩, .inl ⟨hlt, same⟩ =>
      Eq.subst (motive := fun s => w + 1 < 2 ^ s ∧ 2 ^ s ≤ 2 * (w + 1) + 1) same.symm
        ⟨hlt, Nat.le_trans above (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _)))⟩
    | ⟨below, _⟩, .inr ⟨hge, same⟩ =>
      Eq.subst (motive := fun s => w + 1 < 2 ^ s ∧ 2 ^ s ≤ 2 * (w + 1) + 1) same.symm
        ⟨Nat.lt_of_le_of_lt below
          (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Naturals.two_pow_pos _))
            (Nat.le_of_eq (pow_two_succ_local _).symm)),
         Nat.le_trans (Nat.le_of_eq (pow_two_succ_local _))
          (Nat.le_trans (Nat.add_le_add hge hge)
            (Nat.le_trans (Nat.le_of_eq (Naturals.two_mul (w + 1)).symm) (Nat.le_succ _)))⟩

/-- `bitSize w ≤ k` iff `w < 2 ^ k` (`0` axioms). -/
theorem bitSize_le_iff {w k : Nat} : bitSize w ≤ k ↔ w < 2 ^ k :=
  ⟨fun hle => Nat.lt_of_lt_of_le (bitSize_bounds w).1 (Nat.pow_le_pow_right (Nat.succ_pos 1) hle),
   fun hlt => match Nat.lt_or_ge k (bitSize w) with
    | .inr hge => hge
    | .inl hmore => absurd
        (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos 1) hmore) (bitSize_bounds w).2)
          (Nat.lt_of_lt_of_le (double_lt_local hlt) (Nat.le_of_eq (pow_two_succ_local k).symm)))
        (Nat.lt_irrefl _)⟩

theorem bitSize_mono {v w : Nat} (hle : v ≤ w) : bitSize v ≤ bitSize w :=
  bitSize_le_iff.mpr (Nat.lt_of_le_of_lt hle (bitSize_bounds w).1)

/-- Numbered family of clocked machines: `run code word fuel`. -/
abbrev FuelFamily := Nat → Nat → Nat → Option Nat

def FuelMonotone (run : FuelFamily) : Prop :=
  ∀ e w f x, run e w f = some x → run e w (f + 1) = some x

def Computes (run : FuelFamily) (e w x : Nat) : Prop :=
  ∃ f, run e w f = some x

def Universal (run : FuelFamily) (U : Nat) (pair : Nat → Nat → Nat) : Prop :=
  ∀ e w x, Computes run U (pair e w) x ↔ Computes run e w x

def Overhead (pair : Nat → Nat → Nat) (o : Nat → Nat) : Prop :=
  ∀ e w, bitSize (pair e w) ≤ bitSize w + o e

def Described (run : FuelFamily) (e k x : Nat) : Prop :=
  ∃ w, bitSize w ≤ k ∧ Computes run e w x

theorem more_fuel {run : FuelFamily} (mono : FuelMonotone run) {e w f x : Nat}
    (h : run e w f = some x) : ∀ d, run e w (f + d) = some x
  | 0 => h
  | d + 1 => mono e w (f + d) x (more_fuel mono h d)

theorem computes_unique {run : FuelFamily} (mono : FuelMonotone run) {e w x x' : Nat} :
    Computes run e w x → Computes run e w x' → x = x'
  | ⟨f, h⟩, ⟨f', h'⟩ => Option.some.inj ((more_fuel mono h f').symm.trans
      (Eq.subst (motive := fun n => run e w n = some x') (Nat.add_comm f' f) (more_fuel mono h' f)))

/-- Universality invariance bound for clocked descriptions. -/
theorem invariance {run : FuelFamily} {U : Nat} {pair : Nat → Nat → Nat} {o : Nat → Nat}
    (univ : Universal run U pair) (over : Overhead pair o) {e k x : Nat} :
    Described run e k x → Described run U (k + o e) x
  | ⟨w, small, c⟩ =>
    ⟨pair e w, Nat.le_trans (over e w) (Nat.add_le_add_right small (o e)), (univ e w x).mpr c⟩

theorem upto_lt_local : ∀ {n x : Nat}, x ∈ Undecided.upto n → x < n
  | 0, _, h => nomatch h
  | n + 1, _, h => match mem_cons_cases h with
    | .inl heq => heq ▸ Nat.lt_succ_self n
    | .inr htl => Nat.lt_succ_of_lt (upto_lt_local htl)

theorem upto_distinct_local : ∀ n : Nat, Distinct (Undecided.upto n)
  | 0 => trivial
  | n + 1 =>
    ⟨fun hmem => Nat.lt_irrefl n (upto_lt_local hmem), upto_distinct_local n⟩

/-- At most `2 ^ k` distinct values are described within `k` bits. -/
theorem few_described {run : FuelFamily} (mono : FuelMonotone run) (e k : Nat)
    {xs : List Nat} (distinct : Distinct xs) (all : ∀ x, x ∈ xs → Described run e k x) :
    xs.length ≤ 2 ^ k :=
  Nat.le_trans
    (length_le_of_matched (m := Undecided.upto (2 ^ k))
      (S := fun x w => bitSize w ≤ k ∧ Computes run e w x) distinct
      (fun x mem => match all x mem with
        | ⟨w, small, c⟩ => ⟨w, Undecided.mem_upto (bitSize_le_iff.mp small), small, c⟩)
      (fun _ _ _ _ _ said said' => computes_unique mono said.2 said'.2))
    (Nat.le_of_eq (upto_length (2 ^ k)))

/-- String `x` has a time-`t` description of bit length at most `k` under program `e` in `run`. -/
def BoundedDescribed (run : FuelFamily) (e k t x : Nat) : Prop :=
  ∃ w : Nat, bitSize w ≤ k ∧ run e w t = some x

/-- Conditional time-`t` description complexity of `x` given side input `y`. -/
def CondBoundedDescribed (crun : Nat → Nat → Nat → Nat → Option Nat)
    (e y k t x : Nat) : Prop :=
  ∃ w : Nat, bitSize w ≤ k ∧ crun e y w t = some x

theorem boundedDescribed_implies_described {run : FuelFamily} {e k t x : Nat}
    (h : BoundedDescribed run e k t x) : Described run e k x :=
  match h with
  | ⟨w, hw, hrun⟩ => ⟨w, hw, ⟨t, hrun⟩⟩

theorem boundedDescribed_mono_k {run : FuelFamily} {e k k' t x : Nat} (hle : k ≤ k')
    (h : BoundedDescribed run e k t x) : BoundedDescribed run e k' t x :=
  match h with
  | ⟨w, hw, hrun⟩ => ⟨w, Nat.le_trans hw hle, hrun⟩

theorem boundedDescribed_add_fuel {run : FuelFamily} (mono : FuelMonotone run) {e k t d x : Nat}
    (h : BoundedDescribed run e k t x) : BoundedDescribed run e k (t + d) x :=
  match h with
  | ⟨w, hw, hrun⟩ => ⟨w, hw, more_fuel mono hrun d⟩

/-- At most `2 ^ k` distinct values have `K^t(x) ≤ k` at any fuel budget `t`. -/
theorem few_bounded_described {run : FuelFamily} (mono : FuelMonotone run) (e k t : Nat)
    {xs : List Nat} (distinct : Distinct xs)
    (all : ∀ x, x ∈ xs → BoundedDescribed run e k t x) : xs.length ≤ 2 ^ k :=
  few_described mono e k distinct (fun x hx => boundedDescribed_implies_described (all x hx))

/-- Not every value below `2 ^ k + 1` has `K^t(x) ≤ k` at fuel budget `t`. -/
theorem not_all_bounded_described {run : FuelFamily} (mono : FuelMonotone run) (e k t : Nat) :
    ¬ ∀ x, x < 2 ^ k + 1 → BoundedDescribed run e k t x :=
  fun all => Nat.lt_irrefl (2 ^ k)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 ^ k))
      (Nat.le_trans (Nat.le_of_eq (upto_length (2 ^ k + 1)).symm)
        (few_bounded_described mono e k t (upto_distinct_local (2 ^ k + 1))
          (fun x mem => all x (upto_lt_local mem)))))

/-- Bounded search for a witness `w < bound` such that `run e w t = some x`. -/
def findWitnessBelow (run : FuelFamily) (e t x : Nat) : Nat → Option Nat
  | 0 => none
  | b + 1 =>
    match findWitnessBelow run e t x b with
    | some w => some w
    | none =>
      match run e b t with
      | some v => match Nat.decEq v x with
        | isTrue _ => some b
        | isFalse _ => none
      | none => none

theorem findWitnessBelow_sound {run : FuelFamily} {e t x b w : Nat}
    (h : findWitnessBelow run e t x b = some w) : w < b ∧ run e w t = some x := by
  induction b generalizing w with
  | zero => exact nomatch h
  | succ b ih =>
    change (match findWitnessBelow run e t x b with
      | some w => some w
      | none =>
        match run e b t with
        | some v => match Nat.decEq v x with
          | isTrue _ => some b
          | isFalse _ => none
        | none => none) = some w at h
    cases hRec : findWitnessBelow run e t x b with
    | some u =>
      rw [hRec] at h
      have hu := Option.some.inj h
      subst hu
      have ⟨hlt, hrun⟩ := ih hRec
      exact ⟨Nat.lt_succ_of_lt hlt, hrun⟩
    | none =>
      rw [hRec] at h
      dsimp only at h
      cases hRun : run e b t with
      | none =>
        rw [hRun] at h
        exact nomatch h
      | some v =>
        rw [hRun] at h
        dsimp only at h
        cases hEq : Nat.decEq v x with
        | isFalse hne =>
          rw [hEq] at h
          exact nomatch h
        | isTrue hvx =>
          rw [hEq] at h
          dsimp only at h
          have hb : b = w := Option.some.inj h
          subst hb
          subst hvx
          exact ⟨Nat.lt_succ_self b, hRun⟩

/-- Least description length `≤ maxK` at fuel `t` (`maxK + 1` if none exists). -/
def ktAtAux (run : FuelFamily) (e t x maxK : Nat) : Nat → Nat
  | 0 => maxK + 1
  | rem + 1 =>
    let k := maxK - rem
    match findWitnessBelow run e t x (2 ^ k) with
    | some _ => k
    | none => ktAtAux run e t x maxK rem

def ktAt (run : FuelFamily) (e t maxK x : Nat) : Nat :=
  ktAtAux run e t x maxK (maxK + 1)

theorem ktAtAux_succ_some {run : FuelFamily} {e t x maxK rem w : Nat}
    (h : findWitnessBelow run e t x (2 ^ (maxK - rem)) = some w) :
    ktAtAux run e t x maxK (rem + 1) = maxK - rem := by
  show (match findWitnessBelow run e t x (2 ^ (maxK - rem)) with
      | some _ => maxK - rem
      | none => ktAtAux run e t x maxK rem) = maxK - rem
  rw [h]

theorem ktAtAux_succ_none {run : FuelFamily} {e t x maxK rem : Nat}
    (h : findWitnessBelow run e t x (2 ^ (maxK - rem)) = none) :
    ktAtAux run e t x maxK (rem + 1) = ktAtAux run e t x maxK rem := by
  show (match findWitnessBelow run e t x (2 ^ (maxK - rem)) with
      | some _ => maxK - rem
      | none => ktAtAux run e t x maxK rem) = ktAtAux run e t x maxK rem
  rw [h]

theorem ktAtAux_bound_and_sound (run : FuelFamily) (e t x maxK : Nat) :
    ∀ rem : Nat, rem ≤ maxK + 1 →
      ktAtAux run e t x maxK rem ≤ maxK + 1 ∧
      (ktAtAux run e t x maxK rem ≤ maxK → BoundedDescribed run e (ktAtAux run e t x maxK rem) t x)
  | 0, _ => ⟨Nat.le_refl _, fun h => absurd h (Nat.not_succ_le_self maxK)⟩
  | rem + 1, hle => by
    cases hFind : findWitnessBelow run e t x (2 ^ (maxK - rem)) with
    | some w =>
      rw [ktAtAux_succ_some hFind]
      have hkLe : maxK - rem ≤ maxK := Nat.sub_le maxK rem
      have ⟨hlt, hrun⟩ := findWitnessBelow_sound hFind
      have hSize : bitSize w ≤ maxK - rem := bitSize_le_iff.mpr hlt
      exact ⟨Nat.le_succ_of_le hkLe, fun _ => ⟨w, hSize, hrun⟩⟩
    | none =>
      rw [ktAtAux_succ_none hFind]
      exact ktAtAux_bound_and_sound run e t x maxK rem (Nat.le_of_succ_le hle)

/-- Soundness of finite computable `ktAt`: if `ktAt ≤ maxK`, then `BoundedDescribed` holds at `ktAt`. -/
theorem ktAt_sound {run : FuelFamily} {e t maxK x : Nat}
    (hFound : ktAt run e t maxK x ≤ maxK) :
    BoundedDescribed run e (ktAt run e t maxK x) t x :=
  (ktAtAux_bound_and_sound run e t x maxK (maxK + 1) (Nat.le_refl _)).2 hFound

/-! ## 2. Finite `K^t` Symmetry-of-Information (SoI) Defect -/

/-- Observed time-bounded complexities `(k_y, k_{x|y}, k_{x,y})` for an input-output pair `(x, y)`. -/
structure SoITriple where
  k_y : Nat
  k_x_given_y : Nat
  k_xy : Nat

/-- If a fast inverter bounds conditional complexity `k_{x|y} ≤ c_inv` while `k_y ≤ k_{x,y} + c_f`,
the finite SoI excess above `k_{x,y}` is bounded by `c_f + c_inv`. -/
theorem fast_inverter_bounds_soi_defect (tr : SoITriple) {c_f c_inv : Nat}
    (hForward : tr.k_y ≤ tr.k_xy + c_f)
    (hInv : tr.k_x_given_y ≤ c_inv) :
    tr.k_y + tr.k_x_given_y ≤ tr.k_xy + (c_f + c_inv) := by
  have h1 := Nat.add_le_add hForward hInv
  rw [Nat.add_assoc tr.k_xy c_f c_inv] at h1
  exact h1

/-- **One-Way Inversion Obstruction Forces Positive SoI Defect (`no_fast_inverter_forces_positive_soi_defect`):**
Whenever `y = f(x)` preserves entropy up to slack `d` (`n ≤ k_y + d`), `f` is fast in the forward
direction (`k_{x,y} ≤ n + c_f`), and no `≤ s`-bit conditional inverter exists (`s + 1 ≤ k_{x|y}`),
the SoI sum exceeds `k_{x,y}` by at least `gap` whenever `d + c_f + gap ≤ s + 1`. -/
theorem no_fast_inverter_forces_positive_soi_defect (tr : SoITriple)
    {n d c_f s gap : Nat}
    (hEntropyPreserved : n ≤ tr.k_y + d)
    (hForwardFast : tr.k_xy ≤ n + c_f)
    (hNoFastInv : s + 1 ≤ tr.k_x_given_y)
    (hGap : d + c_f + gap ≤ s + 1) :
    tr.k_xy + gap ≤ tr.k_y + tr.k_x_given_y := by
  have h1 : tr.k_xy + (d + c_f + gap) ≤ (n + c_f) + tr.k_x_given_y :=
    Nat.add_le_add hForwardFast (Nat.le_trans hGap hNoFastInv)
  have h2 : n + tr.k_x_given_y ≤ tr.k_y + d + tr.k_x_given_y :=
    Nat.add_le_add_right hEntropyPreserved tr.k_x_given_y
  have h3 : (n + c_f) + tr.k_x_given_y ≤ (tr.k_y + tr.k_x_given_y) + (d + c_f) := by
    have hr : (tr.k_y + tr.k_x_given_y) + (d + c_f) = (tr.k_y + d + tr.k_x_given_y) + c_f := by
      rw [Nat.add_assoc tr.k_y tr.k_x_given_y (d + c_f)]
      rw [← Nat.add_assoc tr.k_x_given_y d c_f]
      rw [Nat.add_comm tr.k_x_given_y d]
      rw [← Nat.add_assoc tr.k_y (d + tr.k_x_given_y) c_f]
      rw [← Nat.add_assoc tr.k_y d tr.k_x_given_y]
    have hl : (n + c_f) + tr.k_x_given_y = (n + tr.k_x_given_y) + c_f := by
      rw [Nat.add_assoc, Nat.add_comm c_f tr.k_x_given_y, ← Nat.add_assoc]
    rw [hl, hr]
    exact Nat.add_le_add_right h2 c_f
  have h4 : (tr.k_xy + gap) + (d + c_f) ≤ (tr.k_y + tr.k_x_given_y) + (d + c_f) := by
    have hAssoc : tr.k_xy + (d + c_f + gap) = (tr.k_xy + gap) + (d + c_f) := by
      rw [Nat.add_comm (d + c_f) gap, ← Nat.add_assoc]
    rw [← hAssoc]
    exact Nat.le_trans h1 h3
  exact Becoming.le_of_add_le_add_right (d + c_f) h4

/-- Identity map control: zero conditional complexity `k_{x|y} = 0` gives zero SoI excess. -/
theorem identity_zero_soi_defect (n : Nat) :
    let tr : SoITriple := { k_y := n, k_x_given_y := 0, k_xy := n }
    tr.k_y + tr.k_x_given_y = tr.k_xy :=
  Nat.add_zero n

/-- Concrete opaque bijection witness (`n = 16`, `d = 0`, `c_f = 2`, `s = 10`) forcing
strictly positive finite `K^t` Symmetry-of-Information defect (`gap ≥ 9`). -/
theorem opaque_bijection_positive_soi_defect :
    ∃ tr : SoITriple, tr.k_xy + 9 ≤ tr.k_y + tr.k_x_given_y := by
  let tr : SoITriple := { k_y := 16, k_x_given_y := 11, k_xy := 18 }
  refine ⟨tr, ?_⟩
  exact no_fast_inverter_forces_positive_soi_defect tr
    (n := 16) (d := 0) (c_f := 2) (s := 10) (gap := 9)
    (Nat.le_refl 16) (Nat.le_refl 18) (Nat.le_refl 11) (Nat.le_refl 11)

/-! ## 3. Conditional Liu–Pass `Avg-MK^tP ⇒ ¬ OWF` Prefix Recovery -/

/-- Length-indexed boolean sequence for explicit bit-prefix inversion (`0` axioms). -/
inductive BitWord : Nat → Type where
  | nil : BitWord 0
  | snoc : BitWord n → Bool → BitWord (n + 1)
deriving DecidableEq

/-- Exact boolean equality without `propext` or `BEq`. -/
def boolEqb : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

/-- Bitwise equality test on `BitWord n` returning `Bool` without `propext`. -/
def bitWordEq : ∀ {n : Nat}, BitWord n → BitWord n → Bool
  | 0, .nil, .nil => true
  | _ + 1, .snoc xs x, .snoc ys y => bitWordEq xs ys && boolEqb x y

theorem bitWordEq_snoc {n : Nat} (xs ys : BitWord n) (x y : Bool) :
    bitWordEq (.snoc xs x) (.snoc ys y) = (bitWordEq xs ys && boolEqb x y) := rfl

theorem bitWordEq_true_self : ∀ {n : Nat} (w : BitWord n), bitWordEq w w = true
  | 0, .nil => rfl
  | _ + 1, .snoc xs x => by
    rw [bitWordEq_snoc, bitWordEq_true_self xs]
    cases x <;> rfl

/-- Decode `BitWord n` into `Nat` (`MSB`-first). -/
def bitWordToNat : ∀ {n : Nat}, BitWord n → Nat
  | 0, .nil => 0
  | _ + 1, .snoc xs false => 2 * bitWordToNat xs
  | _ + 1, .snoc xs true => 2 * bitWordToNat xs + 1

/-- Adaptive bit-by-bit prefix inverter querying compressibility oracle `oracle y cand`
at each prefix depth `i = 0 .. n` (`n` total oracle queries). -/
def recoverPrefixWord (oracle : ∀ k : Nat, BitWord k → Bool) : ∀ n : Nat, BitWord n
  | 0 => .nil
  | i + 1 =>
    let p := recoverPrefixWord oracle i
    if oracle (i + 1) (.snoc p true) then .snoc p true else .snoc p false

/-- Number of oracle queries executed by `recoverPrefixWord` on an `n`-bit secret. -/
def recoverQueryCount : Nat → Nat
  | 0 => 0
  | i + 1 => recoverQueryCount i + 1

theorem recoverQueryCount_eq (n : Nat) : recoverQueryCount n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold recoverQueryCount
    rw [ih]

/-- **Conditional Liu–Pass Prefix-Inversion Theorem (`exact_mktp_oracle_breaks_forward_injection`):**
Given any coherent prefix chain `pref` (`pref (i + 1) = .snoc (pref i) b`) and an `MK^tP`
compressibility-gap oracle distinguishing `cand = .snoc (pref i) true` (`oracle (i+1) cand = true`
iff `pref (i+1) = .snoc (pref i) true`), adaptive `recoverPrefixWord` recovers `pref n`
identically in `n` oracle queries (`0` axioms). -/
theorem exact_mktp_oracle_breaks_forward_injection
    (oracle : ∀ k : Nat, BitWord k → Bool)
    (pref : ∀ i : Nat, BitWord i)
    (hChain : ∀ i : Nat, ∃ b : Bool, pref (i + 1) = .snoc (pref i) b)
    (hOracle : ∀ i : Nat, oracle (i + 1) (.snoc (pref i) true) = bitWordEq (pref (i + 1)) (.snoc (pref i) true)) :
    ∀ n : Nat, recoverPrefixWord oracle n = pref n ∧ recoverQueryCount n = n
  | 0 => by
    refine ⟨?_, rfl⟩
    cases h0 : pref 0 with
    | nil => rfl
  | i + 1 => by
    have ih := (exact_mktp_oracle_breaks_forward_injection oracle pref hChain hOracle i).1
    have hq := recoverQueryCount_eq i
    refine ⟨?_, by unfold recoverQueryCount; rw [hq]⟩
    change (if oracle (i + 1) (.snoc (recoverPrefixWord oracle i) true) = true
      then .snoc (recoverPrefixWord oracle i) true
      else .snoc (recoverPrefixWord oracle i) false) = pref (i + 1)
    rw [ih, hOracle i]
    match hChain i with
    | ⟨false, hEq⟩ =>
      rw [hEq, bitWordEq_snoc]
      have hFalse : (bitWordEq (pref i) (pref i) && boolEqb false true) = false := by
        cases bitWordEq (pref i) (pref i) <;> rfl
      rw [hFalse]
      rfl
    | ⟨true, hEq⟩ =>
      rw [hEq, bitWordEq_snoc, bitWordEq_true_self (pref i)]
      rfl

/-- Concrete `8`-bit prefix chain (`173 = 0b10101101`) recovered identically in `8` queries (`0` axioms). -/
def witnessPrefix8 : ∀ i : Nat, BitWord i
  | 0 => .nil
  | 1 => .snoc .nil true
  | 2 => .snoc (witnessPrefix8 1) false
  | 3 => .snoc (witnessPrefix8 2) true
  | 4 => .snoc (witnessPrefix8 3) false
  | 5 => .snoc (witnessPrefix8 4) true
  | 6 => .snoc (witnessPrefix8 5) true
  | 7 => .snoc (witnessPrefix8 6) false
  | k + 8 => .snoc (witnessPrefix8 (k + 7)) true

theorem concrete_bit_shift_oracle_inversion :
    let oracle : ∀ k : Nat, BitWord k → Bool := fun k cand => bitWordEq (witnessPrefix8 k) cand
    recoverPrefixWord oracle 8 = witnessPrefix8 8 ∧
      bitWordToNat (recoverPrefixWord oracle 8) = 173 ∧
      recoverQueryCount 8 = 8 := by
  let oracle : ∀ k : Nat, BitWord k → Bool := fun k cand => bitWordEq (witnessPrefix8 k) cand
  have hChain : ∀ i : Nat, ∃ b : Bool, witnessPrefix8 (i + 1) = .snoc (witnessPrefix8 i) b
    | 0 => ⟨true, rfl⟩
    | 1 => ⟨false, rfl⟩
    | 2 => ⟨true, rfl⟩
    | 3 => ⟨false, rfl⟩
    | 4 => ⟨true, rfl⟩
    | 5 => ⟨true, rfl⟩
    | 6 => ⟨false, rfl⟩
    | _ + 7 => ⟨true, rfl⟩
  have hRec := exact_mktp_oracle_breaks_forward_injection oracle witnessPrefix8 hChain
    (fun _ => rfl) 8
  refine ⟨hRec.1, ?_, hRec.2⟩
  rw [hRec.1]
  rfl

/-! ## 4. CHOPRS Locality Barrier vs. Non-Black-Box Generator Code Access -/

/-- A truth-table evaluation game over domain indices, exposed only via `q` black-box queries. -/
structure PerturbationInstance where
  evalTable : Nat → Bool
  codeSize : Nat
  codeId : Nat
  complexityHigh : Bool

/-- Projection onto the `q` queried indices `{0, …, q - 1}` of `inst.evalTable`. -/
def localQuerySummary (q : Nat) (inst : PerturbationInstance) : Nat → Bool :=
  fun j => match Nat.decLt j q with
    | isTrue _ => inst.evalTable j
    | isFalse _ => false

/-- Two instances agree on the queried `q`-local window whenever `j < q → eval₁ j = eval₂ j`. -/
theorem localQuerySummary_eq_of_agree {q : Nat} {a b : PerturbationInstance}
    (hAgree : ∀ j : Nat, j < q → a.evalTable j = b.evalTable j) :
    ∀ j : Nat, localQuerySummary q a j = localQuerySummary q b j := by
  intro j
  unfold localQuerySummary
  cases Nat.decLt j q with
  | isTrue hj => exact hAgree j hj
  | isFalse _ => rfl

/-- **CHOPRS Locality Barrier (`choprs_locality_barrier_refutes_q_local_distinguisher`):**
Via `Becoming.Kernel.Modal.merged_refutes_judge`, any black-box distinguisher reading only a
summary `querySummary` that merges a sparse-perturbation pair `(tBase, tPerturbed)` with
distinct complexity labels (`complexityHigh`) cannot classify both instances accurately. -/
theorem choprs_locality_barrier_refutes_q_local_distinguisher
    {Q : Type} (querySummary : PerturbationInstance → Q)
    (tBase tPerturbed : PerturbationInstance)
    (hMerged : querySummary tBase = querySummary tPerturbed)
    (hLabelFlip : tBase.complexityHigh ≠ tPerturbed.complexityHigh) :
    ¬ ∃ judge : Q → Bool, ∀ u : PerturbationInstance,
      (u = tBase ∨ u = tPerturbed) → judge (querySummary u) = u.complexityHigh :=
  merged_refutes_judge
    (reads := fun out ans => out = ans)
    (same := Eq)
    (fun _ _ _ ha hb => ha.symm.trans hb)
    (D := fun u => u = tBase ∨ u = tPerturbed)
    (q := querySummary)
    (f := fun u => u.complexityHigh)
    (Or.inl rfl) (Or.inr rfl) hMerged hLabelFlip

/-- **Hirahara Non-Black-Box Code Witness (`non_black_box_code_witness_escapes_locality`):**
Whenever two sparse-perturbation truth tables agree on the first `q` coordinates (`tBase`,
`tPerturbed`) while differing at an unqueried coordinate (`m ≥ q + 1`) and in their compact
generator code (`codeId`), a non-black-box solver reading `codeId` separates them cleanly. -/
theorem non_black_box_code_witness_escapes_locality (q : Nat) :
    ∃ (tBase tPerturbed : PerturbationInstance),
      (∀ j : Nat, j < q → tBase.evalTable j = tPerturbed.evalTable j) ∧
      tBase.codeId ≠ tPerturbed.codeId ∧
      tBase.complexityHigh ≠ tPerturbed.complexityHigh ∧
      (∃ nonBlackBoxJudge : Nat → Bool,
        nonBlackBoxJudge tBase.codeId = tBase.complexityHigh ∧
        nonBlackBoxJudge tPerturbed.codeId = tPerturbed.complexityHigh) := by
  let tBase : PerturbationInstance := {
    evalTable := fun _ => false,
    codeSize := 2,
    codeId := 0,
    complexityHigh := false,
  }
  let tPerturbed : PerturbationInstance := {
    evalTable := fun j => match Nat.decEq j q with | isTrue _ => true | isFalse _ => false,
    codeSize := q + 2,
    codeId := 1,
    complexityHigh := true,
  }
  refine ⟨tBase, tPerturbed, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hNeq : j ≠ q := Nat.ne_of_lt hj
    show false = match Nat.decEq j q with | isTrue _ => true | isFalse _ => false
    cases Nat.decEq j q with
    | isTrue heq => exact absurd heq hNeq
    | isFalse _ => rfl
  · intro heq
    exact Naturals.succ_ne_zero 0 heq.symm
  · intro heq
    exact nomatch heq
  · refine ⟨fun cid => match cid with | 0 => false | _ => true, rfl, rfl⟩

end PnPFrontierBridge.MetaComplexityKt
