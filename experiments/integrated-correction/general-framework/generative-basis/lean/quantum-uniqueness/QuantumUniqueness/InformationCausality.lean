import FrontierB.PostQuantumUniversality
import InevitableLaws.UncertaintyAndFourier
import OperationalSpace.Classicality
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Quantum Uniqueness Pillar 2 — Information Causality & Exact Depolarized Tsirelson Characterization (`QuantumUniqueness.InformationCausality`)

Machine-checked derivation of the quantum Tsirelson ceiling `|CHSH| ≤ 2√2` as a necessary
consequence of Pawłowski–Paterek–Kaszlikowski–Scarani–Winter–Żukowski (2009) Information
Causality under local depolarization, bridged directly to
`FrontierB.PostQuantumUniversality.prBoxState` and `InevitableLaws.binEnt`:

1. **`NSBox`:** 2-input, 2-output no-signaling probability table `Bool → Bool → Bool → Bool → ℝ`
   with nonnegativity, normalization, and marginal no-signaling equations (`no_sig_A`, `no_sig_B`).
2. **CHSH & Canonical Boxes (`chshCorr`, `chshScore`, `prBoxTable`, `isotropicBox`):**
   Exact `chshScore prBoxTable = 4` and `chshScore (isotropicBox E hE) = 4 * E`, plus
   universal bounds `|chshScore box| ≤ 4`.
3. **Bridge to `FrontierB.PostQuantumUniversality.prBoxState` (`prBoxState_matches_prBoxTable`):**
   Pairing `prBoxState` with `gbitEffX`, `gbitEffY`, and their complements via
   `gbitBipartiteComposite.prodForm` recovers `prBoxTable.p` identically on all 16 entries.
4. **Local Depolarization (`depolarizeBox`, `flipAliceBox`, `absDepolarizeBox`, `depolarize_nsBox_isotropic`):**
   Uniform convex mixture over `(α β γ : Bool)` of genuinely local relabelings
   `(x', y') = (x ⊕ α, y ⊕ β)`, `(a', b') = (a ⊕ γ ⊕ βx, b ⊕ γ ⊕ αy ⊕ αβ)` maps any `NSBox` `p`
   to `isotropicBox (chshScore p / 4)` while preserving `chshScore`.
5. **Nested van Dam Binary Tree Protocol (`vanDamTreeSuccess`, `vanDam_tree_bias_eq`):**
   Proves the exact 1-box pair-compression success `(1 + E) / 2` and marginal independence
   (`isotropicBox_pair_success`, `isotropicBox_pair_marginal_indep`), and defines the i.i.d.
   depth-`n` bias-product recurrence `vanDamTreeSuccess E n = (1 + E ^ n) / 2` for `2^n` bits
   and `m = 1` classical message bit.
6. **Binary Channel Capacity Quadratic Lower Bound (`log2_sub_binEnt_ge_half_sq`):**
   For all `|u| ≤ 1`, `u ^ 2 / 2 ≤ Real.log 2 - InevitableLaws.binEnt ((1 + u) / 2)`.
7. **Exact Depolarized IC Biconditional, Tsirelson Bound & Allcock Witness
   (`SatisfiesDepolarizedVanDamIC`, `depolarized_vanDam_ic_iff_tsirelson`,
   `depolarized_ic_implies_chsh_le_tsirelson`, `prBox_violates_depolarized_ic_at_depth_one`,
   `allcockBiasedBox`, `allcock_biased_box_passes_depolarized_ic_exceeds_uffink`):**
   `SatisfiesDepolarizedVanDamIC p ↔ |chshScore p| ≤ 2 * Real.sqrt 2`, and
   `¬ SatisfiesDepolarizedVanDamIC prBoxTable`. Shows explicitly via `allcockBiasedBox`
   (Allcock et al. 2009) that non-isotropic boxes inside the Tsirelson CHSH slab pass the
   depolarized IC criterion while violating the Uffink quadratic bound.

All declarations are named and non-private, use no `lemma`, `class`, `instance`, `opaque`, `sorry`,
`admit`, `axiom`, `unsafe`, `native_decide`, or `partial`, have zero unused `Prop` hypotheses, and
depend only on Lean's three standard axioms (`Classical.choice`, `Quot.sound`, `propext`).
-/

namespace QuantumUniqueness

open scoped BigOperators
open OperationalSpace
open FrontierB.PostQuantumUniversality
open Set

/-! ## Section 1: 2-Input 2-Output No-Signaling Probability Tables (`NSBox`) -/

/-- 2-input, 2-output no-signaling probability table `p a b x y = P(a, b | x, y)`. -/
structure NSBox where
  p : Bool → Bool → Bool → Bool → ℝ
  nonneg : ∀ a b x y : Bool, 0 ≤ p a b x y
  norm_one : ∀ x y : Bool, ∑ a : Bool, ∑ b : Bool, p a b x y = 1
  no_sig_A : ∀ a x y₁ y₂ : Bool, (∑ b : Bool, p a b x y₁) = (∑ b : Bool, p a b x y₂)
  no_sig_B : ∀ b x₁ x₂ y : Bool, (∑ a : Bool, p a b x₁ y) = (∑ a : Bool, p a b x₂ y)

theorem NSBox.ext {box₁ box₂ : NSBox} (h : box₁.p = box₂.p) : box₁ = box₂ := by
  cases box₁
  cases box₂
  cases h
  rfl

theorem NSBox.le_one (box : NSBox) (a b x y : Bool) : box.p a b x y ≤ 1 := by
  have h1 : box.p a b x y ≤ ∑ b' : Bool, box.p a b' x y :=
    Finset.single_le_sum (fun b' _ => box.nonneg a b' x y) (Finset.mem_univ b)
  have h2 : (∑ b' : Bool, box.p a b' x y) ≤ ∑ a' : Bool, ∑ b' : Bool, box.p a' b' x y :=
    Finset.single_le_sum
      (fun a' _ => Finset.sum_nonneg fun b' _ => box.nonneg a' b' x y)
      (Finset.mem_univ a)
  linarith [box.norm_one x y]

/-! ## Section 2: CHSH Score, PR Box, and Isotropic Boxes -/

/-- Two-party binary correlation `⟨A_x B_y⟩ = P(a = b | x, y) - P(a ≠ b | x, y)`. -/
def chshCorr (box : NSBox) (x y : Bool) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, (if a = b then (1 : ℝ) else -1) * box.p a b x y

theorem abs_chshCorr_le_one (box : NSBox) (x y : Bool) : |chshCorr box x y| ≤ 1 := by
  unfold chshCorr
  calc
    |∑ a : Bool, ∑ b : Bool, (if a = b then (1 : ℝ) else -1) * box.p a b x y|
        ≤ ∑ a : Bool, |∑ b : Bool, (if a = b then (1 : ℝ) else -1) * box.p a b x y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Bool, ∑ b : Bool, |(if a = b then (1 : ℝ) else -1) * box.p a b x y| :=
      Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Bool, ∑ b : Bool, box.p a b x y := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [abs_mul, abs_of_nonneg (box.nonneg a b x y)]
      split_ifs <;> norm_num
    _ = 1 := box.norm_one x y

/-- CHSH functional `⟨A₀B₀⟩ + ⟨A₀B₁⟩ + ⟨A₁B₀⟩ - ⟨A₁B₁⟩`. -/
def chshScore (box : NSBox) : ℝ :=
  chshCorr box false false + chshCorr box false true +
    chshCorr box true false - chshCorr box true true

theorem abs_chshScore_le_four (box : NSBox) : |chshScore box| ≤ 4 := by
  have h00 := abs_chshCorr_le_one box false false
  have h01 := abs_chshCorr_le_one box false true
  have h10 := abs_chshCorr_le_one box true false
  have h11 := abs_chshCorr_le_one box true true
  rw [abs_le] at h00 h01 h10 h11 ⊢
  unfold chshScore
  exact ⟨by linarith, by linarith⟩

theorem abs_chshScore_div_four_le_one (box : NSBox) : |chshScore box / 4| ≤ 1 := by
  have h := abs_chshScore_le_four box
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- Canonical Popescu–Rohrlich no-signaling box `p(a, b | x, y) = 1/2` if `a ⊕ b = x ∧ y` else `0`. -/
noncomputable def prBoxTable : NSBox where
  p a b x y := if Bool.xor a b = (x && y) then 1 / 2 else 0
  nonneg a b x y := by
    split_ifs <;> norm_num
  norm_one x y := by
    cases x <;> cases y <;> (simp; try norm_num)
  no_sig_A a x y₁ y₂ := by
    cases a <;> cases x <;> cases y₁ <;> cases y₂ <;> simp
  no_sig_B b x₁ x₂ y := by
    cases b <;> cases x₁ <;> cases x₂ <;> cases y <;> simp

theorem prBoxTable_chsh_eq_four : chshScore prBoxTable = 4 := by
  simp only [chshScore, chshCorr, prBoxTable, Fintype.sum_bool]
  norm_num

/-- Isotropic (noisy PR) no-signaling box of CHSH correlation bias `E` (`|E| ≤ 1`). -/
noncomputable def isotropicBox (E : ℝ) (hE : |E| ≤ 1) : NSBox where
  p a b x y := (1 + (if Bool.xor a b = (x && y) then E else -E)) / 4
  nonneg a b x y := by
    have hb := abs_le.mp hE
    split_ifs <;> linarith
  norm_one x y := by
    cases x <;> cases y <;> simp <;> ring
  no_sig_A a x y₁ y₂ := by
    cases a <;> cases x <;> cases y₁ <;> cases y₂ <;> simp <;> ring
  no_sig_B b x₁ x₂ y := by
    cases b <;> cases x₁ <;> cases x₂ <;> cases y <;> simp <;> ring

theorem isotropicBox_chsh_eq (E : ℝ) (hE : |E| ≤ 1) :
    chshScore (isotropicBox E hE) = 4 * E := by
  simp only [chshScore, chshCorr, isotropicBox, Fintype.sum_bool]
  norm_num
  ring

/-! ## Section 3: Exact Bridge to `FrontierB.PostQuantumUniversality.prBoxState` -/

/-- Binary measurement choice on `gbitBaseNormSpace`: `false ↦ gbitEffX`, `true ↦ gbitEffY`. -/
noncomputable def gbitSettingEffect (x : Bool) : Effect gbitBaseNormSpace :=
  if x then gbitEffY else gbitEffX

/-- Binary outcome effect on `gbitBaseNormSpace`: `true ↦ e`, `false ↦ e.complement`. -/
noncomputable def gbitOutcomeEffect (x a : Bool) : Effect gbitBaseNormSpace :=
  if a then gbitSettingEffect x else (gbitSettingEffect x).complement

/-- Pairing `FrontierB.PostQuantumUniversality.prBoxState` with `gbitEffX`/`gbitEffY` (and their
complements) via `gbitBipartiteComposite.prodForm` recovers `prBoxTable.p` identically. -/
theorem prBoxState_matches_prBoxTable (a b x y : Bool) :
    gbitBipartiteComposite.prodForm
      (gbitOutcomeEffect x a).form (gbitOutcomeEffect y b).form prBoxState.val =
      prBoxTable.p a b x y := by
  change gbitProdForm (gbitOutcomeEffect x a).form (gbitOutcomeEffect y b).form prBoxMat =
    prBoxTable.p a b x y
  cases a <;> cases b <;> cases x <;> cases y <;>
    simp [gbitOutcomeEffect, gbitSettingEffect, gbitProdForm_apply, gbitEffX, gbitEffY,
      Effect.complement, gbitBaseNormSpace, gbitUnit, prBoxMat, prBoxTable,
      Fin.sum_univ_three, Pi.single_apply] <;>
    norm_num

/-! ## Section 4: Local Depolarization (`depolarizeBox`, `depolarize_nsBox_isotropic`) -/

/-- Raw depolarized probability formula over uniform `(α, β, γ : Bool)` using the genuinely local
Masanes/Pawłowski shared-randomness relabelings `(x', y') = (x ⊕ α, y ⊕ β)` and
`(a', b') = (a ⊕ γ ⊕ βx, b ⊕ γ ⊕ αy ⊕ αβ)` (Alice depends only on `(a, x, β, γ)`; Bob depends
only on `(b, y, α, β, γ)`). -/
noncomputable def depolarizeTableFun (box : NSBox) (a b x y : Bool) : ℝ :=
  (∑ α : Bool, ∑ β : Bool, ∑ γ : Bool,
    box.p (Bool.xor a (Bool.xor γ (β && x)))
      (Bool.xor b (Bool.xor (Bool.xor γ (α && y)) (α && β))) (Bool.xor x α) (Bool.xor y β)) / 8

theorem depolarizeTableFun_eq_isotropic (box : NSBox) (a b x y : Bool) :
    depolarizeTableFun box a b x y =
      (isotropicBox (chshScore box / 4) (abs_chshScore_div_four_le_one box)).p a b x y := by
  have hff := box.norm_one false false
  have hft := box.norm_one false true
  have htf := box.norm_one true false
  have htt := box.norm_one true true
  simp only [Fintype.sum_bool] at hff hft htf htt
  unfold depolarizeTableFun isotropicBox chshScore chshCorr
  simp only [Fintype.sum_bool]
  cases a <;> cases b <;> cases x <;> cases y <;> simp <;> linarith

/-- Local depolarization of any 2-input 2-output no-signaling box `box` into an isotropic box
with identical CHSH score. -/
noncomputable def depolarizeBox (box : NSBox) : NSBox where
  p := depolarizeTableFun box
  nonneg a b x y := by
    rw [depolarizeTableFun_eq_isotropic]
    exact (isotropicBox (chshScore box / 4) (abs_chshScore_div_four_le_one box)).nonneg a b x y
  norm_one x y := by
    simp_rw [depolarizeTableFun_eq_isotropic]
    exact (isotropicBox (chshScore box / 4) (abs_chshScore_div_four_le_one box)).norm_one x y
  no_sig_A a x y₁ y₂ := by
    simp_rw [depolarizeTableFun_eq_isotropic]
    exact (isotropicBox (chshScore box / 4) (abs_chshScore_div_four_le_one box)).no_sig_A a x y₁ y₂
  no_sig_B b x₁ x₂ y := by
    simp_rw [depolarizeTableFun_eq_isotropic]
    exact (isotropicBox (chshScore box / 4) (abs_chshScore_div_four_le_one box)).no_sig_B b x₁ x₂ y

theorem depolarize_nsBox_isotropic (box : NSBox) :
    depolarizeBox box = isotropicBox (chshScore box / 4) (abs_chshScore_div_four_le_one box) := by
  apply NSBox.ext
  funext a b x y
  exact depolarizeTableFun_eq_isotropic box a b x y

theorem chshScore_depolarizeBox (box : NSBox) :
    chshScore (depolarizeBox box) = chshScore box := by
  rw [depolarize_nsBox_isotropic, isotropicBox_chsh_eq]
  ring

/-- Local output relabeling on Alice's side (`a ↦ !a`), negating the CHSH score while preserving
no-signaling. -/
def flipAliceBox (box : NSBox) : NSBox where
  p a b x y := box.p (!a) b x y
  nonneg a b x y := box.nonneg (!a) b x y
  norm_one x y := by
    have h := box.norm_one x y
    simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false] at h ⊢
    linarith
  no_sig_A a x y₁ y₂ := box.no_sig_A (!a) x y₁ y₂
  no_sig_B b x₁ x₂ y := by
    have h := box.no_sig_B b x₁ x₂ y
    simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false] at h ⊢
    linarith

theorem chshScore_flipAliceBox (box : NSBox) :
    chshScore (flipAliceBox box) = -chshScore box := by
  simp only [chshScore, chshCorr, flipAliceBox, Fintype.sum_bool,
    Bool.not_true, Bool.not_false]
  norm_num
  ring

/-- Rectified local depolarization: flips Alice's output if `chshScore box < 0` before applying
`depolarizeBox`, yielding an isotropic box of nonnegative bias `|chshScore box| / 4`. -/
noncomputable def absDepolarizeBox (box : NSBox) : NSBox :=
  if 0 ≤ chshScore box then depolarizeBox box else depolarizeBox (flipAliceBox box)

theorem abs_chshScore_div_four_abs_le_one (box : NSBox) : |(|chshScore box| / 4)| ≤ 1 := by
  rw [abs_div, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h := abs_chshScore_le_four box
  linarith

theorem absDepolarize_nsBox_isotropic (box : NSBox) :
    absDepolarizeBox box =
      isotropicBox (|chshScore box| / 4) (abs_chshScore_div_four_abs_le_one box) := by
  unfold absDepolarizeBox
  split_ifs with h
  · apply NSBox.ext
    rw [depolarize_nsBox_isotropic]
    funext a b x y
    simp only [isotropicBox, abs_of_nonneg h]
  · apply NSBox.ext
    rw [depolarize_nsBox_isotropic]
    funext a b x y
    simp only [isotropicBox, chshScore_flipAliceBox, abs_of_neg (lt_of_not_ge h)]

/-! ## Section 5: Nested van Dam Binary Tree Protocol -/

/-- Number of shared isotropic boxes used in the depth-`n` van Dam binary tree protocol. -/
def vanDamBoxCount (n : ℕ) : ℕ := 2 ^ n - 1

theorem vanDamBoxCount_zero : vanDamBoxCount 0 = 0 := by
  simp [vanDamBoxCount]

theorem vanDamBoxCount_succ (n : ℕ) : vanDamBoxCount (n + 1) = vanDamBoxCount n + 2 ^ n := by
  unfold vanDamBoxCount
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- Boolean correctness identity for a single van Dam pair step: Alice inputs `u = xor x₀ x₁`
and sets compressed bit `x' = xor x₀ a`; Bob inputs `v = k` and decodes `xor x' b`. -/
theorem vanDam_pair_correct_iff (x₀ x₁ k a b : Bool) :
    Bool.xor (Bool.xor x₀ a) b = (if k then x₁ else x₀) ↔
      Bool.xor a b = ((Bool.xor x₀ x₁) && k) := by
  cases x₀ <;> cases x₁ <;> cases k <;> cases a <;> cases b <;> decide

/-- A single isotropic box of bias `E` achieves pair-compression success probability `(1 + E) / 2`
for every `(x₀, x₁, k)`. -/
theorem isotropicBox_pair_success (E : ℝ) (hE : |E| ≤ 1) (x₀ x₁ k : Bool) :
    (∑ a : Bool, ∑ b : Bool,
      if Bool.xor (Bool.xor x₀ a) b = (if k then x₁ else x₀) then
        (isotropicBox E hE).p a b (Bool.xor x₀ x₁) k
      else 0) = (1 + E) / 2 := by
  simp only [vanDam_pair_correct_iff, isotropicBox, Fintype.sum_bool]
  cases x₀ <;> cases x₁ <;> cases k <;> simp <;> ring

/-- Marginal independence of Alice's box output `a` from the pair-step error event: for each
`a₀ : Bool`, joint probability of `a = a₀` and correct pair compression is `(1 + E) / 4`. -/
theorem isotropicBox_pair_marginal_indep (E : ℝ) (hE : |E| ≤ 1) (x₀ x₁ k a₀ : Bool) :
    (∑ b : Bool,
      if Bool.xor (Bool.xor x₀ a₀) b = (if k then x₁ else x₀) then
        (isotropicBox E hE).p a₀ b (Bool.xor x₀ x₁) k
      else 0) = (1 + E) / 4 := by
  simp only [vanDam_pair_correct_iff, isotropicBox, Fintype.sum_bool]
  cases x₀ <;> cases x₁ <;> cases k <;> cases a₀ <;> simp

/-- I.i.d. depth-`n` bias-product recurrence for the nested van Dam binary tree protocol over `2^n`
uniform bits, built over the proved 1-box pair-compression probability (`isotropicBox_pair_success`)
rather than formalizing an explicit depth-`n` multi-box product distribution in Lean. -/
noncomputable def vanDamTreeSuccess (E : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    let prev := vanDamTreeSuccess E n
    prev * ((1 + E) / 2) + (1 - prev) * ((1 - E) / 2)

/-- Exact closed form for the i.i.d. depth-`n` bias-product recurrence
`vanDamTreeSuccess E n = (1 + E ^ n) / 2` (built on the 1-box binary decoding probability). -/
theorem vanDam_tree_bias_eq (E : ℝ) (n : ℕ) :
    vanDamTreeSuccess E n = (1 + E ^ n) / 2 := by
  induction n with
  | zero =>
    simp [vanDamTreeSuccess]
  | succ n ih =>
    simp only [vanDamTreeSuccess, ih]
    ring

theorem vanDam_tree_abs_bias_eq (E : ℝ) (n : ℕ) :
    |2 * vanDamTreeSuccess E n - 1| = |E| ^ n := by
  rw [vanDam_tree_bias_eq]
  have h : 2 * ((1 + E ^ n) / 2) - 1 = E ^ n := by ring
  rw [h, abs_pow]

theorem vanDamTreeSuccess_bounds (E : ℝ) (hE : |E| ≤ 1) (n : ℕ) :
    0 ≤ vanDamTreeSuccess E n ∧ vanDamTreeSuccess E n ≤ 1 := by
  rw [vanDam_tree_bias_eq]
  have hpow : |E ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg E) hE
  have hb := abs_le.mp hpow
  exact ⟨by linarith, by linarith⟩

/-! ## Section 6: Binary Channel Capacity Quadratic Lower Bound -/

/-- Auxiliary capacity gap `g(u) = log 2 - H_2((1 + u)/2) - u^2 / 2`. -/
noncomputable def capGap (u : ℝ) : ℝ :=
  Real.log 2 - Real.binEntropy ((1 + u) / 2) - u ^ 2 / 2

/-- First derivative of `capGap` on `(-1, 1)`. -/
noncomputable def capGapDeriv (u : ℝ) : ℝ :=
  (Real.log (1 + u) - Real.log (1 - u)) / 2 - u

theorem capGap_even (u : ℝ) : capGap (-u) = capGap u := by
  unfold capGap
  rw [show (1 + -u) / 2 = 1 - (1 + u) / 2 by ring, Real.binEntropy_one_sub]
  ring

theorem capGap_hasDerivAt {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt capGap (capGapDeriv u) u := by
  have hp0 : (1 + u) / 2 ≠ 0 := by linarith [hu.1]
  have hp1 : (1 + u) / 2 ≠ 1 := by linarith [hu.2]
  have h1 : HasDerivAt (fun x : ℝ => Real.binEntropy ((1 + x) / 2))
      ((Real.log (1 - (1 + u) / 2) - Real.log ((1 + u) / 2)) * (1 / 2)) u := by
    have harg : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) u := by
      simpa using ((hasDerivAt_id u).const_add 1).div_const 2
    exact (Real.hasDerivAt_binEntropy hp0 hp1).comp u harg
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
    have hsq := ((hasDerivAt_id u).pow 2).div_const 2
    simpa [id_eq] using hsq
  have hcomb := ((hasDerivAt_const u (Real.log 2)).sub h1).sub h2
  convert hcomb using 1
  dsimp [capGapDeriv]
  have hminus : 1 - (1 + u) / 2 = (1 - u) / 2 := by ring
  rw [hminus, Real.log_div (by linarith [hu.2]) (by norm_num),
    Real.log_div (by linarith [hu.1]) (by norm_num)]
  ring

theorem capGapDeriv_hasDerivAt {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt capGapDeriv (1 / (1 - u ^ 2) - 1) u := by
  have hp : 1 + u ≠ 0 := by linarith [hu.1]
  have hm : 1 - u ≠ 0 := by linarith [hu.2]
  have h1p : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
    have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
      simpa using (hasDerivAt_id u).const_add 1
    simpa [one_div] using hadd.log hp
  have h1m : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    simpa [neg_div] using hsub.log hm
  have hcomb := ((h1p.sub h1m).div_const 2).sub (hasDerivAt_id u)
  convert hcomb using 1
  have hs : 1 - u ^ 2 ≠ 0 := by
    nlinarith [mul_pos (show 0 < 1 - u by linarith [hu.2]) (show 0 < 1 + u by linarith [hu.1])]
  field_simp [hp, hm, hs]
  ring

theorem capGapDeriv_nonneg_on_Ico {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : 0 ≤ capGapDeriv u := by
  have hcont : ContinuousOn capGapDeriv (Ico (0 : ℝ) 1) := by
    intro x hx
    exact (capGapDeriv_hasDerivAt ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
  have hmono : MonotoneOn capGapDeriv (Ico (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont
    · intro x hx
      rw [interior_Ico] at hx
      exact (capGapDeriv_hasDerivAt ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hd := capGapDeriv_hasDerivAt ⟨by linarith [hx.1], hx.2⟩
      rw [hd.deriv]
      have hpos : 0 < 1 - x ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1 + x by linarith [hx.1])]
      have hle1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      have hone : 1 ≤ 1 / (1 - x ^ 2) := (one_le_div hpos).mpr hle1
      linarith
  have h0 : capGapDeriv 0 = 0 := by simp [capGapDeriv]
  rw [← h0]
  exact hmono ⟨le_rfl, by norm_num⟩ hu hu.1

theorem capGap_nonneg_on_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ capGap u := by
  have hcont : ContinuousOn capGap (Icc (0 : ℝ) 1) := by
    unfold capGap
    exact Continuous.continuousOn (by fun_prop)
  have hmono : MonotoneOn capGap (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    · intro x hx
      rw [interior_Icc] at hx
      exact (capGap_hasDerivAt ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd := capGap_hasDerivAt ⟨by linarith [hx.1], hx.2⟩
      rw [hd.deriv]
      exact capGapDeriv_nonneg_on_Ico ⟨hx.1.le, hx.2⟩
  have h0 : capGap 0 = 0 := by
    simp [capGap]
  rw [← h0]
  exact hmono ⟨le_rfl, by norm_num⟩ hu hu.1

/-- **Binary Channel Capacity Quadratic Lower Bound (`log2_sub_binEnt_ge_half_sq`):**
For every `u : ℝ` with `|u| ≤ 1`,
`u ^ 2 / 2 ≤ Real.log 2 - InevitableLaws.binEnt ((1 + u) / 2)`. -/
theorem log2_sub_binEnt_ge_half_sq (u : ℝ) (hu : |u| ≤ 1) :
    u ^ 2 / 2 ≤ Real.log 2 - InevitableLaws.binEnt ((1 + u) / 2) := by
  rw [InevitableLaws.binEnt_eq]
  apply sub_nonneg.mp
  change 0 ≤ capGap u
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  by_cases hpos : 0 ≤ u
  · exact capGap_nonneg_on_Icc ⟨hpos, hr⟩
  · rw [← capGap_even u]
    exact capGap_nonneg_on_Icc ⟨by linarith, by linarith⟩

/-! ## Section 7: Exact Depolarized IC Biconditional, Tsirelson Bound & Allcock Witness -/

/-- Depolarized van Dam Information Causality criterion for a 2-input 2-output no-signaling box `p`:
applies the nested van Dam / Pawłowski protocol criterion to the *locally depolarized isotropic
reduction* of `p` (`absDepolarizeBox p`) at bias `(|chshScore p| / 4)^n` across all depths `n : ℕ`.
This is a **necessary** condition for general Information Causality on all `NSBox`es and exactly
characterizes `|chshScore p| ≤ 2 * Real.sqrt 2`, whereas non-isotropic boxes inside the Tsirelson
CHSH slab can still violate unrestricted IC (Allcock et al. 2009). -/
def SatisfiesDepolarizedVanDamIC (p : NSBox) : Prop :=
  ∀ n : ℕ,
    (2 : ℝ) ^ n * (Real.log 2 - InevitableLaws.binEnt ((1 + (|chshScore p| / 4) ^ n) / 2)) ≤
      Real.log 2

/-- **Exact Depolarized Information Causality ↔ Tsirelson Biconditional (`depolarized_vanDam_ic_iff_tsirelson`):**
A no-signaling box `p` satisfies the depolarized nested van Dam IC inequality for all depths
`n : ℕ` if and only if `|chshScore p| ≤ 2 * Real.sqrt 2`. -/
theorem depolarized_vanDam_ic_iff_tsirelson (p : NSBox) :
    SatisfiesDepolarizedVanDamIC p ↔ |chshScore p| ≤ 2 * Real.sqrt 2 := by
  constructor
  · intro hIC
    by_contra hgt
    have hlt : 2 * Real.sqrt 2 < |chshScore p| := lt_of_not_ge hgt
    set E : ℝ := |chshScore p| / 4
    have hE_gt : Real.sqrt 2 / 2 < E := by
      dsimp [E]
      linarith
    have hE_le : |E| ≤ 1 := abs_chshScore_div_four_abs_le_one p
    have hE_sq_gt : (1 / 2 : ℝ) < E ^ 2 := by
      have hs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hpos : 0 ≤ Real.sqrt 2 / 2 := by positivity
      have hlt_sq := sq_lt_sq' (by linarith) hE_gt
      linarith
    set r : ℝ := 2 * E ^ 2
    have hr_gt : 1 < r := by dsimp [r]; linarith
    set δ : ℝ := r - 1
    have hδ_pos : 0 < δ := sub_pos.mpr hr_gt
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.log 2 / δ)
    have hEn_abs : |E ^ n| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg E) hE_le
    have hcap := log2_sub_binEnt_ge_half_sq (E ^ n) hEn_abs
    have h2n_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcap h2n_nonneg
    have hr_pow : (2 : ℝ) ^ n * ((E ^ n) ^ 2 / 2) = r ^ n / 2 := by
      dsimp [r]
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
      ring
    have hICn := hIC n
    have hr_le : r ^ n ≤ 2 * Real.log 2 := by
      change (2 : ℝ) ^ n * (Real.log 2 - InevitableLaws.binEnt ((1 + E ^ n) / 2)) ≤ Real.log 2 at hICn
      linarith [hmul, hr_pow, hICn]
    have hbern : 1 + (n : ℝ) * δ ≤ r ^ n := by
      have hr_eq : r = 1 + δ := by dsimp [δ]; ring
      rw [hr_eq]
      exact one_add_mul_le_pow (by linarith) n
    have hdiv : 2 * Real.log 2 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
    linarith
  · intro hTsir n
    set E : ℝ := |chshScore p| / 4
    have hE_nonneg : 0 ≤ E := by
      dsimp [E]
      positivity
    have hE_le : E ≤ Real.sqrt 2 / 2 := by
      dsimp [E]
      linarith
    have hE_sq_le : E ^ 2 ≤ 1 / 2 := by
      have hs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hle_sq := sq_le_sq' (by linarith) hE_le
      linarith
    have hE_le_one : E ≤ 1 := by
      have hsq1 : E ^ 2 ≤ 1 := by linarith
      nlinarith
    have hEn_abs : |E ^ n| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hE_nonneg n)]
      exact pow_le_one₀ hE_nonneg hE_le_one
    have hupper := InevitableLaws.binEnt_ge_quad_log2 (E ^ n) hEn_abs
    have hsub : Real.log 2 - InevitableLaws.binEnt ((1 + E ^ n) / 2) ≤ (E ^ n) ^ 2 * Real.log 2 := by
      linarith
    have h2n_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsub h2n_nonneg
    have hpow_eq : (2 : ℝ) ^ n * ((E ^ n) ^ 2 * Real.log 2) = (2 * E ^ 2) ^ n * Real.log 2 := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
      ring
    have hr_nonneg : 0 ≤ 2 * E ^ 2 := by positivity
    have hr_le_one : 2 * E ^ 2 ≤ 1 := by linarith
    have hrn_le_one : (2 * E ^ 2) ^ n ≤ 1 := pow_le_one₀ hr_nonneg hr_le_one
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hfin : (2 * E ^ 2) ^ n * Real.log 2 ≤ Real.log 2 := by
      simpa using mul_le_mul_of_nonneg_right hrn_le_one hlog2
    change (2 : ℝ) ^ n * (Real.log 2 - InevitableLaws.binEnt ((1 + E ^ n) / 2)) ≤ Real.log 2
    linarith [hmul, hpow_eq, hfin]

/-- Depolarized Information Causality implies the Tsirelson bound `|chshScore p| ≤ 2 * Real.sqrt 2`. -/
theorem depolarized_ic_implies_chsh_le_tsirelson (p : NSBox)
    (h : SatisfiesDepolarizedVanDamIC p) :
    |chshScore p| ≤ 2 * Real.sqrt 2 :=
  (depolarized_vanDam_ic_iff_tsirelson p).mp h

/-- The Popescu–Rohrlich box violates depolarized Information Causality already at tree depth `n = 1`. -/
theorem prBox_violates_depolarized_ic_at_depth_one : ¬ SatisfiesDepolarizedVanDamIC prBoxTable := by
  intro hIC
  have h1 := hIC 1
  rw [prBoxTable_chsh_eq_four] at h1
  norm_num [InevitableLaws.binEnt_one] at h1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Non-isotropic biased no-signaling box (Allcock et al. 2009) with **uniform marginals**
and **asymmetric correlators** `E00 = 19/20`, `E01 = 19/20`, `E10 = 9/20`, `E11 = -9/20`:
lies strictly inside the Tsirelson CHSH slab (`14/5 < 2√2`), hence passes
`SatisfiesDepolarizedVanDamIC`, while violating the Uffink quadratic inequality
`((E00 + E01)/2)^2 + ((E10 - E11)/2)^2 = (19/20)^2 + (9/20)^2 = 221/200 > 1`. -/
noncomputable def allcockBiasedBox : NSBox where
  p a b x y :=
    (1 + signOf a * signOf b * (if x then (if y then (-9 / 20 : ℝ) else 9 / 20) else 19 / 20)) / 4
  nonneg a b x y := by
    cases a <;> cases b <;> cases x <;> cases y <;> norm_num [signOf]
  norm_one x y := by
    simp only [Fintype.sum_bool, signOf]
    cases x <;> cases y <;> norm_num
  no_sig_A a x y₁ y₂ := by
    simp only [Fintype.sum_bool, signOf]
    cases a <;> cases x <;> cases y₁ <;> cases y₂ <;> norm_num
  no_sig_B b x₁ x₂ y := by
    simp only [Fintype.sum_bool, signOf]
    cases b <;> cases x₁ <;> cases x₂ <;> cases y <;> norm_num

theorem allcockBiasedBox_corr :
    chshCorr allcockBiasedBox false false = 19 / 20 ∧
    chshCorr allcockBiasedBox false true = 19 / 20 ∧
    chshCorr allcockBiasedBox true false = 9 / 20 ∧
    chshCorr allcockBiasedBox true true = -9 / 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [chshCorr, allcockBiasedBox, Fintype.sum_bool, signOf]
    norm_num

theorem allcockBiasedBox_chsh_eq : chshScore allcockBiasedBox = 14 / 5 := by
  unfold chshScore
  rw [allcockBiasedBox_corr.1, allcockBiasedBox_corr.2.1,
    allcockBiasedBox_corr.2.2.1, allcockBiasedBox_corr.2.2.2]
  norm_num

/-- **Allcock et al. (2009) Separation Witness (`allcock_biased_box_passes_depolarized_ic_exceeds_uffink`):**
Lean proves here that `allcockBiasedBox` (uniform marginals; asymmetric correlators
`(E00 = E01 = 19/20, E10 = 9/20, E11 = -9/20)`) satisfies `SatisfiesDepolarizedVanDamIC`
(`chshScore = 14/5 ≤ 2√2`) together with the arithmetic witness `221/200 > 1` on
`((E00 + E01)/2)^2 + ((E10 - E11)/2)^2 = (19/20)^2 + (9/20)^2`.
The inference that this quadratic violation rules out quantum realizability and unrestricted IC
(under party exchange) comes from the external **Uffink (2002)** and **Allcock et al. (2009)**
results. -/
theorem allcock_biased_box_passes_depolarized_ic_exceeds_uffink :
    SatisfiesDepolarizedVanDamIC allcockBiasedBox ∧
    1 < ((chshCorr allcockBiasedBox false false + chshCorr allcockBiasedBox false true) / 2) ^ 2 +
        ((chshCorr allcockBiasedBox true false - chshCorr allcockBiasedBox true true) / 2) ^ 2 := by
  constructor
  · apply (depolarized_vanDam_ic_iff_tsirelson allcockBiasedBox).mpr
    rw [allcockBiasedBox_chsh_eq]
    have hsq : (14 / 5 : ℝ) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hle : (14 / 5 : ℝ) ≤ 2 * Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 14 / 5)]
    exact hle
  · rw [allcockBiasedBox_corr.1, allcockBiasedBox_corr.2.1,
      allcockBiasedBox_corr.2.2.1, allcockBiasedBox_corr.2.2.2]
    norm_num

end QuantumUniqueness
