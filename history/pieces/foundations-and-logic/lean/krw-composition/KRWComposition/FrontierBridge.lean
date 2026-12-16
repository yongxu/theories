import KRWComposition.StrongComposition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
Frontier Bridge (`KRWComposition.FrontierBridge`): machine-checked formalization of the
surviving positive theorems and sharp structural obstructions discovered by the KRW frontier
tracks (`dv-theory` and `strong-comp`), joined downward to `KRWComposition.TwoStageUniversal`,
`KRWComposition.StrongComposition`, `CompositionalDepth.KRWPotentialAndTilting`, and
`ProbabilityCore.DonskerVaradhan`.

Main results:
1. **Theorem O1 (`static_dv_log_two_n_ceiling`):** Universal obstruction for static
   `DonskerVaradhan` partition functions over `h⁻¹(1) × h⁻¹(0)`: for EVERY Boolean function
   `h : Word n → Bool`, every nonnegative `π`, every `ℓ`, and every `θ`,
   `partitionFn S π ℓ θ ≤ (2 * n : ℝ) * τ` (capping static-DV depth at `log₂(2n)`).
2. **Theorem O3 (`renyi_heavy_branch_drift`, `min_entropy_heavy_branch_drift`,
   `switching_component_kl_jump_witness`):** Exact `θ`-DV phase transition:
   - Unconditional simultaneous heavy-branch drift `D_{1+θ}(A_b; i) ≤ D_{1+θ}(A; i) + (1 + 1/θ) log(1/p_b)`
     for all `θ > 0` across all `m` blocks, sharpening to exact `log(1/p_b)` at `θ = ∞`;
   - Explicit `s = 4` (`XOR_2 ⋄ MAJ_3` fiber) switching-component witness (`|A| = 7 → 4 | 3`)
     where Shannon KL (`θ = 0`) jumps by `log 7 - (8/7) log 2 > log 2` (`7^7 = 823543 > 32768 = 2^15`)
     on BOTH branches simultaneously.
3. **Theorem P1 (`compat_bilinear_compose_leaves_bound`, `xor2_and2_exact_eight_leaves`,
   `xor2_maj3_sixteen_leaves`):** Agreement-compatible `α = 1/2` spectral DV lift `M_compat`
   for **STANDARD** `ComposedKW f g` (no `StrongComposeKW`, no `BalancedWitness` needed!),
   proved purely via `Finset` Cauchy–Schwarz (zero SVD). Concrete payoffs:
   - `xor2_and2_exact_eight_leaves`: `8 ≤ p.leaves` and `3 ≤ p.depth` on standard `XOR_2 ⋄ AND_2`
     (exact, dissolving CB4's `unbalanced_xor_and_khrap_gap`);
   - `xor2_maj3_sixteen_leaves`: `16 ≤ p.leaves` and `4 ≤ p.depth` on standard `XOR_2 ⋄ MAJ_3`
     (dissolving CB4's `krw_cross_block_correlation_wall` and beating Theorem O1's `log₂ 12` ceiling).
4. **Theorem SC5 (`kl_support_density_lower_bound`, `relaxed_strong_compose_mi_decay`):**
   Exact Donsker–Varadhan KL-DPI decay for bounded side-block mutual information relaxation
   `KW_f ⊛_B^{MI} KW_g`: `Real.exp (-B) * |E_1(f)|^2 * κ^2 ≤ p.leaves * |f⁻¹(1)| * |f⁻¹(0)|`
   (sharpening `e^{-2B}` to `e^{-B}` via direct Cauchy–Schwarz over the good support `E`).
-/

namespace KRWComposition

open CompositionalDepth
open ProbabilityCore.DonskerVaradhan
open scoped BigOperators

noncomputable section

/-! ## 1. Theorem O1: Static-DV `log₂(2N)` Ceiling -/

def monoCoverRect {n : Nat} (h : Word n → Bool) (i : Fin n) (b : Bool) : Finset (WordPair n) :=
  ((onesFinset h).filter fun x => x i = b) ×ˢ ((zerosFinset h).filter fun y => y i = !b)

theorem monoCoverRect_subset {n : Nat} (h : Word n → Bool) (i : Fin n) (b : Bool) :
    monoCoverRect h i b ⊆ onesFinset h ×ˢ zerosFinset h :=
  Finset.product_subset_product (Finset.filter_subset ..) (Finset.filter_subset ..)

theorem monoCoverRect_isMonoRect {n : Nat} (h : Word n → Bool) (i : Fin n) (b : Bool) :
    IsMonoRect (monoCoverRect h i b) := by
  refine ⟨⟨_, _, rfl⟩, ⟨i, ?_⟩⟩
  intro z hz
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
  have hxb := (Finset.mem_filter.mp hx).2
  have hyb := (Finset.mem_filter.mp hy).2
  rw [hxb, hyb]
  cases b <;> decide

/-- **Theorem O1 (Static-DV `2N` Leaf / `log₂(2N)` Depth Ceiling):**
For EVERY Boolean function `h : Word n → Bool`, every nonnegative prior `π`, every observable `ℓ`,
and every `θ : ℝ`, if every monochromatic combinatorial rectangle `R ⊆ h⁻¹(1) × h⁻¹(0)` satisfies
`partitionFn R π ℓ θ ≤ τ`, then `partitionFn (h⁻¹(1) × h⁻¹(0)) π ℓ θ ≤ (2 * n : ℝ) * τ`. -/
theorem static_dv_log_two_n_ceiling {n : Nat} (h : Word n → Bool)
    (π ℓ : WordPair n → ℝ) (θ τ : ℝ)
    (hπ : ∀ z ∈ onesFinset h ×ˢ zerosFinset h, 0 ≤ π z)
    (cap : ∀ R ⊆ onesFinset h ×ˢ zerosFinset h, IsMonoRect R → partitionFn R π ℓ θ ≤ τ) :
    partitionFn (onesFinset h ×ˢ zerosFinset h) π ℓ θ ≤ (2 * n : ℝ) * τ := by
  let S := onesFinset h ×ˢ zerosFinset h
  let idx : Finset (Fin n × Bool) := Finset.univ
  have hpoint : ∀ z ∈ S, π z * Real.exp (θ * ℓ z) ≤
      ∑ p ∈ idx, if z ∈ monoCoverRect h p.1 p.2 then π z * Real.exp (θ * ℓ z) else 0 := by
    intro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have hx1 : h x = true := (Finset.mem_filter.mp hx).2
    have hy0 : h y = false := (Finset.mem_filter.mp hy).2
    have hne : x ≠ y := by
      intro heq
      rw [heq] at hx1
      exact Bool.noConfusion (hx1.symm.trans hy0)
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      exact hne (funext fun i => Classical.byContradiction fun hdiff => hall ⟨i, hdiff⟩)
    obtain ⟨i, hi⟩ := hex
    have hmem : (x, y) ∈ monoCoverRect h i (x i) := by
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, rfl⟩, Finset.mem_filter.mpr ⟨hy, ?_⟩⟩
      cases hx' : x i <;> cases hy' : y i <;> simp_all
    have hle := Finset.single_le_sum
      (f := fun p : Fin n × Bool =>
        if (x, y) ∈ monoCoverRect h p.1 p.2 then π (x, y) * Real.exp (θ * ℓ (x, y)) else 0)
      (fun p _ => by
        dsimp only
        split_ifs
        · exact mul_nonneg (hπ _ hxy) (Real.exp_pos _).le
        · exact le_rfl)
      (Finset.mem_univ (i, x i))
    simpa [idx, hmem] using hle
  have hpart : ∀ p ∈ idx,
      (∑ z ∈ S, if z ∈ monoCoverRect h p.1 p.2 then π z * Real.exp (θ * ℓ z) else 0) =
      partitionFn (monoCoverRect h p.1 p.2) π ℓ θ := by
    intro p _
    rw [← Finset.sum_filter]
    have hsub : S.filter (fun z => z ∈ monoCoverRect h p.1 p.2) = monoCoverRect h p.1 p.2 := by
      ext z
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hz => monoCoverRect_subset h p.1 p.2 hz
    rw [hsub]
    rfl
  calc
    partitionFn S π ℓ θ
        = ∑ z ∈ S, π z * Real.exp (θ * ℓ z) := rfl
    _ ≤ ∑ z ∈ S, ∑ p ∈ idx, if z ∈ monoCoverRect h p.1 p.2 then π z * Real.exp (θ * ℓ z) else 0 :=
        Finset.sum_le_sum hpoint
    _ = ∑ p ∈ idx, ∑ z ∈ S, if z ∈ monoCoverRect h p.1 p.2 then π z * Real.exp (θ * ℓ z) else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ idx, partitionFn (monoCoverRect h p.1 p.2) π ℓ θ :=
        Finset.sum_congr rfl hpart
    _ ≤ ∑ _p ∈ idx, τ :=
        Finset.sum_le_sum fun p _ =>
          cap (monoCoverRect h p.1 p.2) (monoCoverRect_subset h p.1 p.2)
            (monoCoverRect_isMonoRect h p.1 p.2)
    _ = (2 * n : ℝ) * τ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [idx, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          Nat.cast_mul, Nat.cast_ofNat]
        ring

/-! ## 2. Theorem O3: Switching-Component Arbitrage & Exact `θ`-DV Phase Transition -/

def blockCount {m : Nat} {α : Type*} [DecidableEq α]
    (A : Finset (Fin m → α)) (i : Fin m) (x : α) : Nat :=
  (A.filter fun w => w i = x).card

def blockMarg {m : Nat} {α : Type*} [DecidableEq α]
    (A : Finset (Fin m → α)) (i : Fin m) (x : α) : ℝ :=
  (blockCount A i x : ℝ) / (A.card : ℝ)

/-- Rényi-`(1 + θ)` block deficiency relative to the uniform distribution on `α` (`|α| = Fintype.card α`),
measured in natural units (`nats`): `(1 / θ) * log ((|α| ^ θ) * ∑ x, P_{A, i}(x)^(1 + θ))`. -/
def renyiBlockDeficiency {m : Nat} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset (Fin m → α)) (i : Fin m) (θ : ℝ) : ℝ :=
  (1 / θ) * Real.log (((Fintype.card α : ℝ) ^ θ) *
    ∑ x : α, (blockMarg A i x) ^ (1 + θ))

/-- Min-entropy (`θ = ∞`) block deficiency relative to the uniform distribution on `α`. -/
def minEntropyBlockDeficiency {m : Nat} {α : Type*} [Fintype α] [DecidableEq α]
    (hα : (Finset.univ : Finset α).Nonempty)
    (A : Finset (Fin m → α)) (i : Fin m) : ℝ :=
  Real.log ((Fintype.card α : ℝ) * (Finset.univ.sup' hα fun x => blockMarg A i x))

/-- **Theorem O3 (Part 1a — Simultaneous Heavy-Branch Drift for all `θ > 0`):**
For EVERY nonempty `B ⊆ A` with conditional mass `p = |B| / |A|`, EVERY block `i : Fin m`,
and EVERY `θ > 0`:
`renyiBlockDeficiency B i θ ≤ renyiBlockDeficiency A i θ + (1 + 1 / θ) * Real.log (1 / p)`. -/
theorem renyi_heavy_branch_drift {m : Nat} {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset (Fin m → α)) (i : Fin m) {θ : ℝ}
    (hBA : B ⊆ A) (hB : B.Nonempty) (hθ : 0 < θ) :
    let p : ℝ := (B.card : ℝ) / (A.card : ℝ)
    renyiBlockDeficiency B i θ ≤
      renyiBlockDeficiency A i θ + (1 + 1 / θ) * Real.log (1 / p) := by
  intro p
  have hA : A.Nonempty := hB.mono hBA
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hpPos : 0 < p := div_pos hBpos hApos
  have hαPos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    obtain ⟨w, _⟩ := hB
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨w i⟩
  have h1θ : 0 < 1 + θ := by linarith
  have hcount : ∀ x : α, (blockCount B i x : ℝ) ≤ (blockCount A i x : ℝ) := by
    intro x
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hBA)
  have hpowSum : (∑ x : α, (blockCount B i x : ℝ) ^ (1 + θ)) ≤
      ∑ x : α, (blockCount A i x : ℝ) ^ (1 + θ) :=
    Finset.sum_le_sum fun x _ => Real.rpow_le_rpow (Nat.cast_nonneg _) (hcount x) h1θ.le
  have hBsumPos : 0 < ∑ x : α, (blockMarg B i x) ^ (1 + θ) := by
    obtain ⟨w, hw⟩ := hB
    have hmem : w ∈ B.filter fun u => u i = w i := Finset.mem_filter.mpr ⟨hw, rfl⟩
    have hcpos : (0 : ℝ) < (blockCount B i (w i) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨w, hmem⟩
    have hmpos : 0 < blockMarg B i (w i) := div_pos hcpos hBpos
    have hterm : 0 < (blockMarg B i (w i)) ^ (1 + θ) := Real.rpow_pos_of_pos hmpos _
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun x _ => Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le) _) (Finset.mem_univ (w i)))
  have hAsumPos : 0 < ∑ x : α, (blockMarg A i x) ^ (1 + θ) := by
    obtain ⟨w, hw⟩ := hA
    have hmem : w ∈ A.filter fun u => u i = w i := Finset.mem_filter.mpr ⟨hw, rfl⟩
    have hcpos : (0 : ℝ) < (blockCount A i (w i) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨w, hmem⟩
    have hmpos : 0 < blockMarg A i (w i) := div_pos hcpos hApos
    have hterm : 0 < (blockMarg A i (w i)) ^ (1 + θ) := Real.rpow_pos_of_pos hmpos _
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun x _ => Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hApos.le) _) (Finset.mem_univ (w i)))
  have hmargScale : ∀ (S : Finset (Fin m → α)) (hSpos : (0 : ℝ) < (S.card : ℝ)),
      (∑ x : α, (blockMarg S i x) ^ (1 + θ)) =
      (∑ x : α, (blockCount S i x : ℝ) ^ (1 + θ)) / ((S.card : ℝ) ^ (1 + θ)) := by
    intro S hSpos
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => Real.div_rpow (Nat.cast_nonneg _) hSpos.le _
  have hmargLe : (∑ x : α, (blockMarg B i x) ^ (1 + θ)) ≤
      (1 / p) ^ (1 + θ) * (∑ x : α, (blockMarg A i x) ^ (1 + θ)) := by
    rw [hmargScale B hBpos, hmargScale A hApos]
    have hratio : (1 / p) ^ (1 + θ) = (A.card : ℝ) ^ (1 + θ) / (B.card : ℝ) ^ (1 + θ) := by
      have hp1 : 1 / p = (A.card : ℝ) / (B.card : ℝ) := by
        simp only [p, one_div_div]
      rw [hp1, Real.div_rpow hApos.le hBpos.le]
    rw [hratio]
    have hA1 : (A.card : ℝ) ^ (1 + θ) ≠ 0 := (Real.rpow_pos_of_pos hApos _).ne'
    have hB1 : 0 < (B.card : ℝ) ^ (1 + θ) := Real.rpow_pos_of_pos hBpos _
    have hsimp : (A.card : ℝ) ^ (1 + θ) / (B.card : ℝ) ^ (1 + θ) *
        ((∑ x : α, (blockCount A i x : ℝ) ^ (1 + θ)) / (A.card : ℝ) ^ (1 + θ)) =
        (∑ x : α, (blockCount A i x : ℝ) ^ (1 + θ)) / (B.card : ℝ) ^ (1 + θ) := by
      field_simp [hA1, hB1.ne']
    rw [hsimp]
    exact div_le_div_of_nonneg_right hpowSum hB1.le
  have hαPowPos : 0 < (Fintype.card α : ℝ) ^ θ := Real.rpow_pos_of_pos hαPos _
  have hmulLe : (Fintype.card α : ℝ) ^ θ * (∑ x : α, (blockMarg B i x) ^ (1 + θ)) ≤
      (1 / p) ^ (1 + θ) * ((Fintype.card α : ℝ) ^ θ * (∑ x : α, (blockMarg A i x) ^ (1 + θ))) := by
    calc
      _ ≤ (Fintype.card α : ℝ) ^ θ * ((1 / p) ^ (1 + θ) * (∑ x : α, (blockMarg A i x) ^ (1 + θ))) :=
          mul_le_mul_of_nonneg_left hmargLe hαPowPos.le
      _ = _ := by ring
  have hlog := Real.log_le_log (mul_pos hαPowPos hBsumPos) hmulLe
  rw [Real.log_mul (Real.rpow_pos_of_pos (one_div_pos.mpr hpPos) _).ne'
      (mul_pos hαPowPos hAsumPos).ne',
      Real.log_rpow (one_div_pos.mpr hpPos)] at hlog
  have hscaled := mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hθ.le)
  unfold renyiBlockDeficiency
  have hcoeff : (1 / θ) * ((1 + θ) * Real.log (1 / p)) = (1 + 1 / θ) * Real.log (1 / p) := by
    have hθ0 : θ ≠ 0 := hθ.ne'
    field_simp [hθ0]
    ring
  linarith [mul_add (1 / θ) ((1 + θ) * Real.log (1 / p))
    (Real.log ((Fintype.card α : ℝ) ^ θ * ∑ x : α, (blockMarg A i x) ^ (1 + θ)))]

/-- **Theorem O3 (Part 1b — Exact `1`-Bit Min-Entropy Drift at `θ = ∞`):** -/
theorem min_entropy_heavy_branch_drift {m : Nat} {α : Type*} [Fintype α] [DecidableEq α]
    (hα : (Finset.univ : Finset α).Nonempty)
    (A B : Finset (Fin m → α)) (i : Fin m)
    (hBA : B ⊆ A) (hB : B.Nonempty) :
    let p : ℝ := (B.card : ℝ) / (A.card : ℝ)
    minEntropyBlockDeficiency hα B i ≤
      minEntropyBlockDeficiency hα A i + Real.log (1 / p) := by
  intro p
  have hA : A.Nonempty := hB.mono hBA
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hpPos : 0 < p := div_pos hBpos hApos
  have hαPos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    obtain ⟨x, _⟩ := hα
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  have hsupBpos : 0 < Finset.univ.sup' hα fun x => blockMarg B i x := by
    obtain ⟨w, hw⟩ := hB
    have hmem : w ∈ B.filter fun u => u i = w i := Finset.mem_filter.mpr ⟨hw, rfl⟩
    have hc : (0 : ℝ) < (blockCount B i (w i) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨w, hmem⟩
    exact lt_of_lt_of_le (div_pos hc hBpos) (Finset.le_sup' (f := fun x => blockMarg B i x) (Finset.mem_univ (w i)))
  have hsupApos : 0 < Finset.univ.sup' hα fun x => blockMarg A i x := by
    obtain ⟨w, hw⟩ := hA
    have hmem : w ∈ A.filter fun u => u i = w i := Finset.mem_filter.mpr ⟨hw, rfl⟩
    have hc : (0 : ℝ) < (blockCount A i (w i) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨w, hmem⟩
    exact lt_of_lt_of_le (div_pos hc hApos) (Finset.le_sup' (f := fun x => blockMarg A i x) (Finset.mem_univ (w i)))
  have hsupLe : (Finset.univ.sup' hα fun x => blockMarg B i x) ≤
      (1 / p) * (Finset.univ.sup' hα fun x => blockMarg A i x) := by
    refine Finset.sup'_le hα _ fun x _ => ?_
    have hcount : (blockCount B i x : ℝ) ≤ (blockCount A i x : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hBA)
    have hpt : blockMarg B i x ≤ (1 / p) * blockMarg A i x := by
      have hp1 : 1 / p = (A.card : ℝ) / (B.card : ℝ) := by simp only [p, one_div_div]
      rw [hp1]
      unfold blockMarg
      have hsimp : (A.card : ℝ) / (B.card : ℝ) * ((blockCount A i x : ℝ) / (A.card : ℝ)) =
          (blockCount A i x : ℝ) / (B.card : ℝ) := by
        field_simp [hApos.ne', hBpos.ne']
      rw [hsimp]
      exact div_le_div_of_nonneg_right hcount hBpos.le
    exact hpt.trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (f := fun y => blockMarg A i y) (Finset.mem_univ x)) (one_div_nonneg.mpr hpPos.le))
  have hmul : (Fintype.card α : ℝ) * (Finset.univ.sup' hα fun x => blockMarg B i x) ≤
      (1 / p) * ((Fintype.card α : ℝ) * (Finset.univ.sup' hα fun x => blockMarg A i x)) := by
    calc
      _ ≤ (Fintype.card α : ℝ) * ((1 / p) * (Finset.univ.sup' hα fun x => blockMarg A i x)) :=
          mul_le_mul_of_nonneg_left hsupLe hαPos.le
      _ = _ := by ring
  have hlog := Real.log_le_log (mul_pos hαPos hsupBpos) hmul
  rw [Real.log_mul (one_div_pos.mpr hpPos).ne' (mul_pos hαPos hsupApos).ne'] at hlog
  unfold minEntropyBlockDeficiency
  linarith

/-- Concrete switching-component split inside `Fin 2 → Fin 4` (realized inside a single
`XOR_2 ⋄ MAJ_3` fiber where each side of `MAJ_3` has cardinality `s = 4`). -/
def switchA0 : Finset (Fin 2 → Fin 4) :=
  Finset.univ.filter fun w => w 0 = 0

def switchA1 : Finset (Fin 2 → Fin 4) :=
  Finset.univ.filter fun w => w 0 ≠ 0 ∧ w 1 = 0

def switchA : Finset (Fin 2 → Fin 4) :=
  switchA0 ∪ switchA1

/-- **Theorem O3 (Part 2 — Switching-Component Arbitrage Witness at `s = 4`):**
On `switchA = switchA0 ⊔ switchA1` (`|A| = 7`, `|A₀| = 4`, `|A₁| = 3`):
- Under Shannon KL (`θ = 0`, `ProbabilityCore.klDiv` against uniform `1/4`), BOTH branches attain
  deficiency `log 4`, while the parent attains `(22/7) log 2 - log 7` on both coordinates;
- The resulting jump `log 4 - ((22/7) log 2 - log 7) = log 7 - (8/7) log 2` strictly exceeds
  `Real.log 2` (`1` bit) on **BOTH** branches simultaneously (since `7^7 = 823543 > 32768 = 2^15`)! -/
theorem switching_component_kl_jump_witness :
    Disjoint switchA0 switchA1 ∧
    switchA.card = 7 ∧ switchA0.card = 4 ∧ switchA1.card = 3 ∧
    let unif4 : Fin 4 → ℝ := fun _ => (1 / 4 : ℝ)
    ProbabilityCore.klDiv Finset.univ (blockMarg switchA0 0) unif4 = Real.log 4 ∧
    ProbabilityCore.klDiv Finset.univ (blockMarg switchA1 1) unif4 = Real.log 4 ∧
    ProbabilityCore.klDiv Finset.univ (blockMarg switchA 0) unif4 =
      (22 / 7 : ℝ) * Real.log 2 - Real.log 7 ∧
    ProbabilityCore.klDiv Finset.univ (blockMarg switchA 1) unif4 =
      (22 / 7 : ℝ) * Real.log 2 - Real.log 7 ∧
    Real.log 2 < Real.log 4 - ((22 / 7 : ℝ) * Real.log 2 - Real.log 7) := by
  have hdisj : Disjoint switchA0 switchA1 := by decide
  have hcA : switchA.card = 7 := by decide
  have hc0 : switchA0.card = 4 := by decide
  have hc1 : switchA1.card = 3 := by decide
  have hcnt00 : blockCount switchA0 0 0 = 4 := by decide
  have hcnt01 : blockCount switchA0 0 1 = 0 := by decide
  have hcnt02 : blockCount switchA0 0 2 = 0 := by decide
  have hcnt03 : blockCount switchA0 0 3 = 0 := by decide
  have hcnt10 : blockCount switchA1 1 0 = 3 := by decide
  have hcnt11 : blockCount switchA1 1 1 = 0 := by decide
  have hcnt12 : blockCount switchA1 1 2 = 0 := by decide
  have hcnt13 : blockCount switchA1 1 3 = 0 := by decide
  have hcntA00 : blockCount switchA 0 0 = 4 := by decide
  have hcntA01 : blockCount switchA 0 1 = 1 := by decide
  have hcntA02 : blockCount switchA 0 2 = 1 := by decide
  have hcntA03 : blockCount switchA 0 3 = 1 := by decide
  have hcntA10 : blockCount switchA 1 0 = 4 := by decide
  have hcntA11 : blockCount switchA 1 1 = 1 := by decide
  have hcntA12 : blockCount switchA 1 2 = 1 := by decide
  have hcntA13 : blockCount switchA 1 3 = 1 := by decide
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : Nat) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hkl0 : ProbabilityCore.klDiv Finset.univ (blockMarg switchA0 0) (fun _ => (1 / 4 : ℝ)) =
      Real.log 4 := by
    unfold ProbabilityCore.klDiv blockMarg
    rw [Fin.sum_univ_four]
    simp only [hcnt00, hcnt01, hcnt02, hcnt03, hc0]
    norm_num
    rw [one_div, Real.log_inv]
    ring
  have hkl1 : ProbabilityCore.klDiv Finset.univ (blockMarg switchA1 1) (fun _ => (1 / 4 : ℝ)) =
      Real.log 4 := by
    unfold ProbabilityCore.klDiv blockMarg
    rw [Fin.sum_univ_four]
    simp only [hcnt10, hcnt11, hcnt12, hcnt13, hc1]
    norm_num
    rw [one_div, Real.log_inv]
    ring
  have hklA0 : ProbabilityCore.klDiv Finset.univ (blockMarg switchA 0) (fun _ => (1 / 4 : ℝ)) =
      (22 / 7 : ℝ) * Real.log 2 - Real.log 7 := by
    unfold ProbabilityCore.klDiv blockMarg
    rw [Fin.sum_univ_four]
    simp only [hcntA00, hcntA01, hcntA02, hcntA03, hcA]
    norm_num
    rw [Real.log_div (by norm_num) (by norm_num), one_div (4 : ℝ), one_div (7 : ℝ),
      Real.log_inv, Real.log_inv, hlog4]
    ring
  have hklA1 : ProbabilityCore.klDiv Finset.univ (blockMarg switchA 1) (fun _ => (1 / 4 : ℝ)) =
      (22 / 7 : ℝ) * Real.log 2 - Real.log 7 := by
    unfold ProbabilityCore.klDiv blockMarg
    rw [Fin.sum_univ_four]
    simp only [hcntA10, hcntA11, hcntA12, hcntA13, hcA]
    norm_num
    rw [Real.log_div (by norm_num) (by norm_num), one_div (4 : ℝ), one_div (7 : ℝ),
      Real.log_inv, Real.log_inv, hlog4]
    ring
  have hjump : Real.log 2 < Real.log 4 - ((22 / 7 : ℝ) * Real.log 2 - Real.log 7) := by
    have hpow : (2 : ℝ) ^ (15 : Nat) < (7 : ℝ) ^ (7 : Nat) := by norm_num
    have hlogPow := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlogPow
    norm_num at hlogPow
    linarith
  exact ⟨hdisj, hcA, hc0, hc1, hkl0, hkl1, hklA0, hklA1, hjump⟩

/-! ## 3. Theorem P1: Agreement-Compatible `α = 1/2` Spectral DV Lift for Standard `KW_{f ⋄ g}` -/

/-- Pure `Finset` nonnegative spectral bound (`2 → 2` operator norm bound `≤ τ`),
requiring zero SVD or `opNorm` machinery. -/
structure SpecBound {α β : Type*} (A : Finset α) (B : Finset β) (M : α → β → ℝ) (τ : ℝ) : Prop where
  bound : ∀ (u : α → ℝ) (v : β → ℝ),
    (∀ x ∈ A, 0 ≤ u x) → (∀ y ∈ B, 0 ≤ v y) →
    ∑ x ∈ A, ∑ y ∈ B, u x * M x y * v y ≤
      τ * Real.sqrt (∑ x ∈ A, u x ^ 2) * Real.sqrt (∑ y ∈ B, v y ^ 2)

theorem specBound_mono_entries {α β : Type*} (A : Finset α) (B : Finset β)
    (M₁ M₂ : α → β → ℝ) {τ : ℝ}
    (hle : ∀ x ∈ A, ∀ y ∈ B, M₁ x y ≤ M₂ x y)
    (h2 : SpecBound A B M₂ τ) : SpecBound A B M₁ τ := ⟨by
  intro u v hu hv
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_).trans (h2.bound u v hu hv)
  have h1 := mul_le_mul_of_nonneg_left (hle x hx y hy) (hu x hx)
  exact mul_le_mul_of_nonneg_right h1 (hv y hy)⟩

theorem specBound_submatrix {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A' A : Finset α} {B' B : Finset β} {M : α → β → ℝ} {τ : ℝ}
    (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hspec : SpecBound A B M τ) : SpecBound A' B' M τ := ⟨by
  intro u v hu hv
  let u' : α → ℝ := fun x => if x ∈ A' then u x else 0
  let v' : β → ℝ := fun y => if y ∈ B' then v y else 0
  have hu' : ∀ x ∈ A, 0 ≤ u' x := fun x _ => by
    dsimp [u']; split_ifs with h
    · exact hu x h
    · exact le_rfl
  have hv' : ∀ y ∈ B, 0 ≤ v' y := fun y _ => by
    dsimp [v']; split_ifs with h
    · exact hv y h
    · exact le_rfl
  have hsum : ∑ x ∈ A', ∑ y ∈ B', u x * M x y * v y =
      ∑ x ∈ A, ∑ y ∈ B, u' x * M x y * v' y := by
    have h1 : ∀ x ∈ A, (∑ y ∈ B, u' x * M x y * v' y) =
        if x ∈ A' then ∑ y ∈ B', u x * M x y * v y else 0 := by
      intro x _
      by_cases hx : x ∈ A'
      · simp only [hx, ↓reduceIte, u']
        rw [← Finset.sum_subset hB]
        · refine Finset.sum_congr rfl fun y hy => by simp [v', hy]
        · intro y _ hyB; simp [v', hyB]
      · simp [u', hx]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_subset hA]
    · refine Finset.sum_congr rfl fun x hx => by simp [hx]
    · intro x _ hxA; simp [hxA]
  have hnu : ∑ x ∈ A, u' x ^ 2 = ∑ x ∈ A', u x ^ 2 := by
    rw [← Finset.sum_subset hA]
    · refine Finset.sum_congr rfl fun x hx => by simp [u', hx]
    · intro x _ hxA; simp [u', hxA]
  have hnv : ∑ y ∈ B, v' y ^ 2 = ∑ y ∈ B', v y ^ 2 := by
    rw [← Finset.sum_subset hB]
    · refine Finset.sum_congr rfl fun y hy => by simp [v', hy]
    · intro y _ hyB; simp [v', hyB]
  have hbound := hspec.bound u' v' hu' hv'
  rw [← hsum, hnu, hnv] at hbound
  exact hbound⟩

theorem cauchy_two_terms (a0 a1 b0 b1 : ℝ) :
    a0 * b0 + a1 * b1 ≤ Real.sqrt (a0 ^ 2 + a1 ^ 2) * Real.sqrt (b0 ^ 2 + b1 ^ 2) := by
  rw [← Real.sqrt_mul (add_nonneg (sq_nonneg a0) (sq_nonneg a1))]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a0 * b1 - a1 * b0)]

theorem specBound_alice_split {α β : Type*} [DecidableEq α]
    {A A0 A1 : Finset α} {B : Finset β} {M : α → β → ℝ} {τ0 τ1 : ℝ}
    (hU : A = A0 ∪ A1) (hd : Disjoint A0 A1)
    (h0 : SpecBound A0 B M τ0) (h1 : SpecBound A1 B M τ1) :
    SpecBound A B M (Real.sqrt (τ0 ^ 2 + τ1 ^ 2)) := ⟨by
  intro u v hu hv
  have hsum : ∑ x ∈ A, ∑ y ∈ B, u x * M x y * v y =
      (∑ x ∈ A0, ∑ y ∈ B, u x * M x y * v y) + (∑ x ∈ A1, ∑ y ∈ B, u x * M x y * v y) := by
    rw [hU, Finset.sum_union hd]
  have hnorm : ∑ x ∈ A, u x ^ 2 = (∑ x ∈ A0, u x ^ 2) + (∑ x ∈ A1, u x ^ 2) := by
    rw [hU, Finset.sum_union hd]
  have b0 := h0.bound u v (fun x hx => hu x (hU ▸ Finset.mem_union_left A1 hx)) hv
  have b1 := h1.bound u v (fun x hx => hu x (hU ▸ Finset.mem_union_right A0 hx)) hv
  have hs0 : 0 ≤ ∑ x ∈ A0, u x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hs1 : 0 ≤ ∑ x ∈ A1, u x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hcs := cauchy_two_terms τ0 τ1 (Real.sqrt (∑ x ∈ A0, u x ^ 2))
    (Real.sqrt (∑ x ∈ A1, u x ^ 2))
  rw [Real.sq_sqrt hs0, Real.sq_sqrt hs1, ← hnorm] at hcs
  calc
    ∑ x ∈ A, ∑ y ∈ B, u x * M x y * v y
      ≤ (τ0 * Real.sqrt (∑ x ∈ A0, u x ^ 2) + τ1 * Real.sqrt (∑ x ∈ A1, u x ^ 2)) *
        Real.sqrt (∑ y ∈ B, v y ^ 2) := by linarith
    _ ≤ (Real.sqrt (τ0 ^ 2 + τ1 ^ 2) * Real.sqrt (∑ x ∈ A, u x ^ 2)) *
        Real.sqrt (∑ y ∈ B, v y ^ 2) :=
        mul_le_mul_of_nonneg_right hcs (Real.sqrt_nonneg _)⟩

theorem specBound_bob_split {α β : Type*} [DecidableEq β]
    {A : Finset α} {B B0 B1 : Finset β} {M : α → β → ℝ} {τ0 τ1 : ℝ}
    (hU : B = B0 ∪ B1) (hd : Disjoint B0 B1)
    (h0 : SpecBound A B0 M τ0) (h1 : SpecBound A B1 M τ1) :
    SpecBound A B M (Real.sqrt (τ0 ^ 2 + τ1 ^ 2)) := ⟨by
  intro u v hu hv
  have hsum : ∑ x ∈ A, ∑ y ∈ B, u x * M x y * v y =
      (∑ x ∈ A, ∑ y ∈ B0, u x * M x y * v y) + (∑ x ∈ A, ∑ y ∈ B1, u x * M x y * v y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by rw [hU, Finset.sum_union hd]
  have hnorm : ∑ y ∈ B, v y ^ 2 = (∑ y ∈ B0, v y ^ 2) + (∑ y ∈ B1, v y ^ 2) := by
    rw [hU, Finset.sum_union hd]
  have b0 := h0.bound u v hu (fun y hy => hv y (hU ▸ Finset.mem_union_left B1 hy))
  have b1 := h1.bound u v hu (fun y hy => hv y (hU ▸ Finset.mem_union_right B0 hy))
  have hs0 : 0 ≤ ∑ y ∈ B0, v y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  have hs1 : 0 ≤ ∑ y ∈ B1, v y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  have hcs := cauchy_two_terms τ0 τ1 (Real.sqrt (∑ y ∈ B0, v y ^ 2))
    (Real.sqrt (∑ y ∈ B1, v y ^ 2))
  rw [Real.sq_sqrt hs0, Real.sq_sqrt hs1, ← hnorm] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg (∑ x ∈ A, u x ^ 2))
  linarith⟩

/-- Induction on any `RelProtocol`: if every monochromatic leaf rectangle obeys `SpecBound · · M τ`,
then the root rectangle obeys `SpecBound A B M (√(p.leaves) * τ)`. -/
theorem specBound_protocol_leaves {α β γ : Type} [DecidableEq α] [DecidableEq β]
    {Rel : SearchRel α β γ} (p : RelProtocol α β γ) (A : Finset α) (B : Finset β)
    (M : α → β → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hsol : ∀ x ∈ A, ∀ y ∈ B, Rel.valid x y → Rel.accepts x y (p.run x y))
    (hcap : ∀ U ⊆ A, ∀ V ⊆ B, (∃ out : γ, ∀ x ∈ U, ∀ y ∈ V, Rel.valid x y → Rel.accepts x y out) →
      SpecBound U V M τ) :
    SpecBound A B M (Real.sqrt (p.leaves : ℝ) * τ) := by
  induction p generalizing A B with
  | leaf out =>
    simpa [RelProtocol.leaves] using hcap A Finset.Subset.rfl B Finset.Subset.rfl ⟨out, hsol⟩
  | alice ask p0 p1 ih0 ih1 =>
    let A0 := A.filter fun x => ask x = false
    let A1 := A.filter fun x => ask x = true
    have hU : A = A0 ∪ A1 := by
      ext x; cases h : ask x <;> simp [A0, A1, h]
    have hd : Disjoint A0 A1 := Finset.disjoint_left.mpr fun x h0 h1 =>
      Bool.noConfusion ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)
    have s0 := ih0 A0 B (fun x hx y hy hv => by
        obtain ⟨hxA, hax⟩ := Finset.mem_filter.mp hx
        simpa [RelProtocol.run, hax] using hsol x hxA y hy hv)
      (fun U hUA V hVB hm => hcap U (hUA.trans (Finset.filter_subset ..)) V hVB hm)
    have s1 := ih1 A1 B (fun x hx y hy hv => by
        obtain ⟨hxA, hax⟩ := Finset.mem_filter.mp hx
        simpa [RelProtocol.run, hax] using hsol x hxA y hy hv)
      (fun U hUA V hVB hm => hcap U (hUA.trans (Finset.filter_subset ..)) V hVB hm)
    have hcomb := specBound_alice_split hU hd s0 s1
    have hcoeff : Real.sqrt ((Real.sqrt (p0.leaves : ℝ) * τ) ^ 2 + (Real.sqrt (p1.leaves : ℝ) * τ) ^ 2) =
        Real.sqrt ((p0.leaves + p1.leaves : Nat) : ℝ) * τ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        ← add_mul, Real.sqrt_mul (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        Real.sqrt_sq hτ, Nat.cast_add]
    simpa [RelProtocol.leaves, hcoeff] using hcomb
  | bob ask p0 p1 ih0 ih1 =>
    let B0 := B.filter fun y => ask y = false
    let B1 := B.filter fun y => ask y = true
    have hU : B = B0 ∪ B1 := by
      ext y; cases h : ask y <;> simp [B0, B1, h]
    have hd : Disjoint B0 B1 := Finset.disjoint_left.mpr fun y h0 h1 =>
      Bool.noConfusion ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)
    have s0 := ih0 A B0 (fun x hx y hy hv => by
        obtain ⟨hyB, hby⟩ := Finset.mem_filter.mp hy
        simpa [RelProtocol.run, hby] using hsol x hx y hyB hv)
      (fun U hUA V hVB hm => hcap U hUA V (hVB.trans (Finset.filter_subset ..)) hm)
    have s1 := ih1 A B1 (fun x hx y hy hv => by
        obtain ⟨hyB, hby⟩ := Finset.mem_filter.mp hy
        simpa [RelProtocol.run, hby] using hsol x hx y hyB hv)
      (fun U hUA V hVB hm => hcap U hUA V (hVB.trans (Finset.filter_subset ..)) hm)
    have hcomb := specBound_bob_split hU hd s0 s1
    have hcoeff : Real.sqrt ((Real.sqrt (p0.leaves : ℝ) * τ) ^ 2 + (Real.sqrt (p1.leaves : ℝ) * τ) ^ 2) =
        Real.sqrt ((p0.leaves + p1.leaves : Nat) : ℝ) * τ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        ← add_mul, Real.sqrt_mul (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        Real.sqrt_sq hτ, Nat.cast_add]
    simpa [RelProtocol.leaves, hcoeff] using hcomb

/-- Direct Sum Lemma: if `M` vanishes between `A0 × B1` and `A1 × B0`, and both diagonal blocks
satisfy `SpecBound · · M τ`, then `(A0 ∪ A1) × (B0 ∪ B1)` satisfies `SpecBound · · M τ`. -/
theorem specBound_directSum {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A A0 A1 : Finset α} {B B0 B1 : Finset β} {M : α → β → ℝ} {τ : ℝ}
    (hA : A = A0 ∪ A1) (hdA : Disjoint A0 A1)
    (hB : B = B0 ∪ B1) (hdB : Disjoint B0 B1) (hτ : 0 ≤ τ)
    (hzero01 : ∀ x ∈ A0, ∀ y ∈ B1, M x y = 0)
    (hzero10 : ∀ x ∈ A1, ∀ y ∈ B0, M x y = 0)
    (h00 : SpecBound A0 B0 M τ) (h11 : SpecBound A1 B1 M τ) :
    SpecBound A B M τ := ⟨by
  intro u v hu hv
  have hsum : ∑ x ∈ A, ∑ y ∈ B, u x * M x y * v y =
      (∑ x ∈ A0, ∑ y ∈ B0, u x * M x y * v y) + (∑ x ∈ A1, ∑ y ∈ B1, u x * M x y * v y) := by
    rw [hA, Finset.sum_union hdA]
    have h0 : ∑ x ∈ A0, ∑ y ∈ B, u x * M x y * v y = ∑ x ∈ A0, ∑ y ∈ B0, u x * M x y * v y := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hB, Finset.sum_union hdB]
      have hz : ∑ y ∈ B1, u x * M x y * v y = 0 :=
        Finset.sum_eq_zero fun y hy => by simp [hzero01 x hx y hy]
      rw [hz, add_zero]
    have h1 : ∑ x ∈ A1, ∑ y ∈ B, u x * M x y * v y = ∑ x ∈ A1, ∑ y ∈ B1, u x * M x y * v y := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hB, Finset.sum_union hdB]
      have hz : ∑ y ∈ B0, u x * M x y * v y = 0 :=
        Finset.sum_eq_zero fun y hy => by simp [hzero10 x hx y hy]
      rw [hz, zero_add]
    rw [h0, h1]
  have b0 := h00.bound u v (fun x hx => hu x (hA ▸ Finset.mem_union_left A1 hx))
    (fun y hy => hv y (hB ▸ Finset.mem_union_left B1 hy))
  have b1 := h11.bound u v (fun x hx => hu x (hA ▸ Finset.mem_union_right A0 hx))
    (fun y hy => hv y (hB ▸ Finset.mem_union_right B0 hy))
  have hcs := cauchy_two_terms
    (Real.sqrt (∑ x ∈ A0, u x ^ 2)) (Real.sqrt (∑ x ∈ A1, u x ^ 2))
    (Real.sqrt (∑ y ∈ B0, v y ^ 2)) (Real.sqrt (∑ y ∈ B1, v y ^ 2))
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg _),
      ← Finset.sum_union hdA, ← hA, ← Finset.sum_union hdB, ← hB] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs hτ
  linarith⟩

/-- Nonnegative Kronecker / Block-Norm Lemma: if `P ≥ 0` has `SpecBound U V P α` and every block
kernel `Q u v` has `SpecBound (A u) (B v) (Q u v) β`, then the lifted kernel on sigma/product blocks
has `SpecBound · · · (α * β)`. -/
theorem specBound_block_lift {ι₁ ι₂ α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset ι₁) (V : Finset ι₂) (P : ι₁ → ι₂ → ℝ) (αB βB : ℝ)
    (hα : SpecBound U V P αB) (hβ0 : 0 ≤ βB)
    (A : ι₁ → Finset α) (B : ι₂ → Finset β)
    (hdA : ∀ u1 ∈ U, ∀ u2 ∈ U, u1 ≠ u2 → Disjoint (A u1) (A u2))
    (hdB : ∀ v1 ∈ V, ∀ v2 ∈ V, v1 ≠ v2 → Disjoint (B v1) (B v2))
    (K : α → β → ℝ)
    (hfactor : ∀ u ∈ U, ∀ v ∈ V,
      SpecBound (A u) (B v) (fun x y => K x y) (P u v * βB)) :
    SpecBound (U.biUnion A) (V.biUnion B) K (αB * βB) := ⟨by
  intro xVec yVec hx hy
  have hsum : ∑ x ∈ U.biUnion A, ∑ y ∈ V.biUnion B, xVec x * K x y * yVec y =
      ∑ u ∈ U, ∑ v ∈ V, ∑ x ∈ A u, ∑ y ∈ B v, xVec x * K x y * yVec y := by
    rw [Finset.sum_biUnion (fun u1 hu1 u2 hu2 hne => hdA u1 hu1 u2 hu2 hne)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_biUnion (fun v1 hv1 v2 hv2 hne => hdB v1 hv1 v2 hv2 hne)]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
  let xBar : ι₁ → ℝ := fun u => Real.sqrt (∑ x ∈ A u, xVec x ^ 2)
  let yBar : ι₂ → ℝ := fun v => Real.sqrt (∑ y ∈ B v, yVec y ^ 2)
  have hinner : ∑ u ∈ U, ∑ v ∈ V, ∑ x ∈ A u, ∑ y ∈ B v, xVec x * K x y * yVec y ≤
      βB * ∑ u ∈ U, ∑ v ∈ V, xBar u * P u v * yBar v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hb := (hfactor u hu v hv).bound xVec yVec
      (fun x hxA => hx x (Finset.mem_biUnion.mpr ⟨u, hu, hxA⟩))
      (fun y hyB => hy y (Finset.mem_biUnion.mpr ⟨v, hv, hyB⟩))
    linarith
  have houter := hα.bound xBar yBar (fun u _ => Real.sqrt_nonneg _) (fun v _ => Real.sqrt_nonneg _)
  have hnx : ∑ u ∈ U, xBar u ^ 2 = ∑ x ∈ U.biUnion A, xVec x ^ 2 := by
    rw [Finset.sum_biUnion (fun u1 hu1 u2 hu2 hne => hdA u1 hu1 u2 hu2 hne)]
    exact Finset.sum_congr rfl fun u _ => Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hny : ∑ v ∈ V, yBar v ^ 2 = ∑ y ∈ V.biUnion B, yVec y ^ 2 := by
    rw [Finset.sum_biUnion (fun v1 hv1 v2 hv2 hne => hdB v1 hv1 v2 hv2 hne)]
    exact Finset.sum_congr rfl fun v _ => Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg _)
  rw [hnx, hny] at houter
  rw [hsum]
  calc
    _ ≤ βB * ∑ u ∈ U, ∑ v ∈ V, xBar u * P u v * yBar v := hinner
    _ ≤ βB * (αB * Real.sqrt (∑ x ∈ U.biUnion A, xVec x ^ 2) *
          Real.sqrt (∑ y ∈ V.biUnion B, yVec y ^ 2)) := mul_le_mul_of_nonneg_left houter hβ0
    _ = _ := by ring⟩

/-- Kronecker product of two nonnegative `SpecBound` kernels. -/
theorem specBound_product {α₁ α₂ β₁ β₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    [DecidableEq β₁] [DecidableEq β₂]
    (A₁ : Finset α₁) (A₂ : Finset α₂) (B₁ : Finset β₁) (B₂ : Finset β₂)
    (M₁ : α₁ → β₁ → ℝ) (M₂ : α₂ → β₂ → ℝ) {τ₁ τ₂ : ℝ}
    (hM₁ : ∀ x ∈ A₁, ∀ y ∈ B₁, 0 ≤ M₁ x y) (hτ₂ : 0 ≤ τ₂)
    (h1 : SpecBound A₁ B₁ M₁ τ₁) (h2 : SpecBound A₂ B₂ M₂ τ₂) :
    SpecBound (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) (fun x y => M₁ x.1 y.1 * M₂ x.2 y.2) (τ₁ * τ₂) := ⟨by
  intro u v hu hv
  let uBar : α₁ → ℝ := fun x₁ => Real.sqrt (∑ x₂ ∈ A₂, u (x₁, x₂) ^ 2)
  let vBar : β₁ → ℝ := fun y₁ => Real.sqrt (∑ y₂ ∈ B₂, v (y₁, y₂) ^ 2)
  have hstep : ∑ x ∈ A₁ ×ˢ A₂, ∑ y ∈ B₁ ×ˢ B₂, u x * (M₁ x.1 y.1 * M₂ x.2 y.2) * v y ≤
      τ₂ * ∑ x₁ ∈ A₁, ∑ y₁ ∈ B₁, uBar x₁ * M₁ x₁ y₁ * vBar y₁ := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun x₁ hx₁ => ?_
    have hsw : ∑ x₂ ∈ A₂, ∑ y ∈ B₁ ×ˢ B₂, u (x₁, x₂) * (M₁ x₁ y.1 * M₂ x₂ y.2) * v y =
        ∑ y₁ ∈ B₁, M₁ x₁ y₁ * ∑ x₂ ∈ A₂, ∑ y₂ ∈ B₂, u (x₁, x₂) * M₂ x₂ y₂ * v (y₁, y₂) := by
      simp_rw [Finset.sum_product]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => by ring
    rw [hsw, Finset.mul_sum]
    refine Finset.sum_le_sum fun y₁ hy₁ => ?_
    have hb2 := h2.bound (fun x₂ => u (x₁, x₂)) (fun y₂ => v (y₁, y₂))
      (fun x₂ hx₂ => hu (x₁, x₂) (Finset.mem_product.mpr ⟨hx₁, hx₂⟩))
      (fun y₂ hy₂ => hv (y₁, y₂) (Finset.mem_product.mpr ⟨hy₁, hy₂⟩))
    have hm := mul_le_mul_of_nonneg_left hb2 (hM₁ x₁ hx₁ y₁ hy₁)
    linarith
  have houter := h1.bound uBar vBar (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
  have hnu : ∑ x₁ ∈ A₁, uBar x₁ ^ 2 = ∑ x ∈ A₁ ×ˢ A₂, u x ^ 2 := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun x₁ _ => Real.sq_sqrt (Finset.sum_nonneg fun x₂ _ => sq_nonneg _)
  have hnv : ∑ y₁ ∈ B₁, vBar y₁ ^ 2 = ∑ y ∈ B₁ ×ˢ B₂, v y ^ 2 := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun y₁ _ => Real.sq_sqrt (Finset.sum_nonneg fun y₂ _ => sq_nonneg _)
  rw [hnu, hnv] at houter
  calc
    _ ≤ τ₂ * ∑ x₁ ∈ A₁, ∑ y₁ ∈ B₁, uBar x₁ * M₁ x₁ y₁ * vBar y₁ := hstep
    _ ≤ τ₂ * (τ₁ * Real.sqrt (∑ x ∈ A₁ ×ˢ A₂, u x ^ 2) * Real.sqrt (∑ y ∈ B₁ ×ˢ B₂, v y ^ 2)) :=
        mul_le_mul_of_nonneg_left houter hτ₂
    _ = _ := by ring⟩

theorem specBound_identity {α : Type*} [DecidableEq α] (A : Finset α) :
    SpecBound A A (fun x y => if x = y then 1 else 0) 1 := ⟨by
  intro u v _ _
  have hdiag : ∑ x ∈ A, ∑ y ∈ A, u x * (if x = y then (1 : ℝ) else 0) * v y =
      ∑ x ∈ A, u x * v x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hrew : ∀ y ∈ A, u x * (if x = y then (1 : ℝ) else 0) * v y =
        if y = x then u x * v x else 0 := by
      intro y _
      by_cases h : y = x
      · subst h; simp
      · have h' : x ≠ y := Ne.symm h; simp [h, h']
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' A x (fun _ => u x * v x), if_pos hx]
  rw [hdiag, one_mul, ← Real.sqrt_mul (Finset.sum_nonneg fun x _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq A u v)⟩

theorem specBound_transpose {α β : Type*} (A : Finset α) (B : Finset β)
    (M : α → β → ℝ) {τ : ℝ} (h : SpecBound A B M τ) :
    SpecBound B A (fun y x => M x y) τ := ⟨by
  intro v u hv hu
  have hsw : ∑ y ∈ B, ∑ x ∈ A, v y * M x y * u x = ∑ x ∈ A, ∑ y ∈ B, u x * M x y * v y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hsw]
  have hb := h.bound u v hu hv
  linarith⟩

theorem specBound_scale {α β : Type*} (A : Finset α) (B : Finset β)
    (M : α → β → ℝ) {c τ : ℝ} (hc : 0 ≤ c) (h : SpecBound A B M τ) :
    SpecBound A B (fun x y => c * M x y) (c * τ) := ⟨by
  intro u v hu hv
  have hrew : ∑ x ∈ A, ∑ y ∈ B, u x * (c * M x y) * v y =
      c * ∑ x ∈ A, ∑ y ∈ B, u x * M x y * v y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hrew]
  calc
    c * ∑ x ∈ A, ∑ y ∈ B, u x * M x y * v y
      ≤ c * (τ * Real.sqrt (∑ x ∈ A, u x ^ 2) * Real.sqrt (∑ y ∈ B, v y ^ 2)) :=
        mul_le_mul_of_nonneg_left (h.bound u v hu hv) hc
    _ = _ := by ring⟩

/-- Symmetric extension `MgSym` of an inner kernel `Mg` across `(1,0)` and `(0,1)` fibers. -/
def symInnerKernel {k : Nat} (g : Word k → Bool) (Mg : Word k → Word k → ℝ) (x y : Word k) : ℝ :=
  if g x = true ∧ g y = false then Mg x y
  else if g x = false ∧ g y = true then Mg y x
  else 0

/-- Per-block factor of `M_compat`: `MgSym / Gg` when `a j ≠ b j`, identity `1[X j = Y j]` when `a j = b j`. -/
def compatBlockFactor {k : Nat} (g : Word k → Bool) (Mg : Word k → Word k → ℝ) (Gg : ℝ)
    (aBit bBit : Bool) (x y : Word k) : ℝ :=
  if aBit ≠ bBit then symInnerKernel g Mg x y / Gg
  else if x = y then 1 else 0

/-- Agreement-compatible lifted kernel `M_compat` for **standard** `ComposedKW f g`. -/
def compatLiftKernel {m k : Nat} (f : Word m → Bool) (g : Word k → Bool)
    (Mf : Word m → Word m → ℝ) (Mg : Word k → Word k → ℝ) (Gg : ℝ)
    (X Y : BlockWord m k) : ℝ :=
  if blockComposeFn f g X = true ∧ blockComposeFn f g Y = false then
    let u := evalBlocks g X
    let v := evalBlocks g Y
    Mf u v * Gg * ∏ j : Fin m, compatBlockFactor g Mg Gg (u j) (v j) (X j) (Y j)
  else 0

/-- Helper: product of `n` nonnegative kernels each with `SpecBound 1` on coordinate fibers
has `SpecBound 1` on `fiberFinset g u × fiberFinset g v`. -/
theorem specBound_fiber_tensor {m k : Nat} (g : Word k → Bool) (Mg : Word k → Word k → ℝ)
    {Gg : ℝ} (hGg : 0 < Gg)
    (hMgNonneg : ∀ x ∈ onesFinset g, ∀ y ∈ zerosFinset g, 0 ≤ Mg x y)
    (hMgSpec : SpecBound (onesFinset g) (zerosFinset g) Mg Gg)
    (u v : Word m) (J : Finset (Fin m)) :
    let fiberJ (w : Word m) : Finset (BlockWord m k) :=
      Finset.univ.filter fun X => (∀ j ∈ J, g (X j) = w j) ∧ (∀ j ∉ J, X j = fun _ => false)
    SpecBound (fiberJ u) (fiberJ v)
      (fun X Y => ∏ j ∈ J, compatBlockFactor g Mg Gg (u j) (v j) (X j) (Y j)) 1 := by
  induction J using Finset.induction_on with
  | empty =>
    intro fiberJ
    refine ⟨fun U V hU hV => ?_⟩
    have hcard : ∀ w : Word m, fiberJ w = {fun _ _ => false} := by
      intro w
      ext X
      simp only [fiberJ, Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty,
        IsEmpty.forall_iff, true_and, Finset.mem_singleton]
      exact ⟨fun h => funext fun j => h.2 j not_false, fun h => ⟨fun _ => trivial, fun j _ => by subst h; rfl⟩⟩
    rw [hcard u, hcard v]
    simp only [Finset.prod_empty, Finset.sum_singleton, mul_one, one_mul]
    rw [Real.sqrt_sq (hU _ (by simp [hcard u])), Real.sqrt_sq (hV _ (by simp [hcard v]))]
  | @insert j₀ J' hj₀ ih =>
    intro fiberJ
    let fiberRest (w : Word m) : Finset (BlockWord m k) :=
      Finset.univ.filter fun X => (∀ j ∈ J', g (X j) = w j) ∧ (∀ j ∉ J', X j = fun _ => false)
    have hFactorSpec : SpecBound (sideFinset g (u j₀)) (sideFinset g (v j₀))
        (compatBlockFactor g Mg Gg (u j₀) (v j₀)) 1 := by
      cases hu : u j₀ <;> cases hv : v j₀
      · simpa [compatBlockFactor, hu, hv] using specBound_identity (sideFinset g false)
      · have hrew : ∀ x ∈ sideFinset g false, ∀ y ∈ sideFinset g true,
            compatBlockFactor g Mg Gg false true x y = Gg⁻¹ * Mg y x := by
          intro x hx y hy
          have hgx := (Finset.mem_filter.mp hx).2
          have hgy := (Finset.mem_filter.mp hy).2
          simp [compatBlockFactor, symInnerKernel, hgx, hgy, div_eq_inv_mul]
        have htr := specBound_scale (zerosFinset g) (onesFinset g) (fun x y => Mg y x)
          (inv_nonneg.mpr hGg.le) (specBound_transpose _ _ Mg hMgSpec)
        have h1 : Gg⁻¹ * Gg = 1 := inv_mul_cancel₀ hGg.ne'
        rw [h1] at htr
        refine specBound_mono_entries _ _ _ (fun x y => Gg⁻¹ * Mg y x) ?_ ?_
        · intro x hx y hy; exact (hrew x hx y hy).le
        · simpa [sideFinset, onesFinset, zerosFinset] using htr
      · have hrew : ∀ x ∈ sideFinset g true, ∀ y ∈ sideFinset g false,
            compatBlockFactor g Mg Gg true false x y = Gg⁻¹ * Mg x y := by
          intro x hx y hy
          have hgx := (Finset.mem_filter.mp hx).2
          have hgy := (Finset.mem_filter.mp hy).2
          simp [compatBlockFactor, symInnerKernel, hgx, hgy, div_eq_inv_mul]
        have hsc := specBound_scale (onesFinset g) (zerosFinset g) Mg
          (inv_nonneg.mpr hGg.le) hMgSpec
        have h1 : Gg⁻¹ * Gg = 1 := inv_mul_cancel₀ hGg.ne'
        rw [h1] at hsc
        refine specBound_mono_entries _ _ _ (fun x y => Gg⁻¹ * Mg x y) ?_ ?_
        · intro x hx y hy; exact (hrew x hx y hy).le
        · simpa [sideFinset, onesFinset, zerosFinset] using hsc
      · simpa [compatBlockFactor, hu, hv] using specBound_identity (sideFinset g true)
    have hFactorNonneg : ∀ x ∈ sideFinset g (u j₀), ∀ y ∈ sideFinset g (v j₀),
        0 ≤ compatBlockFactor g Mg Gg (u j₀) (v j₀) x y := by
      intro x hx y hy
      have hgx := (Finset.mem_filter.mp hx).2
      have hgy := (Finset.mem_filter.mp hy).2
      cases hu : u j₀ <;> cases hv : v j₀
      · simp [compatBlockFactor]; split_ifs <;> norm_num
      · simp only [compatBlockFactor, symInnerKernel, hu, hv, hgx, hgy, ne_eq,
          Bool.false_eq_true, not_false_eq_true, ↓reduceIte, Bool.true_eq_false, and_self]
        exact div_nonneg (hMgNonneg y (by simp [onesFinset, hgy, hv]) x (by simp [zerosFinset, hgx, hu])) hGg.le
      · simp only [compatBlockFactor, symInnerKernel, hu, hv, hgx, hgy, ne_eq,
          Bool.true_eq_false, not_false_eq_true, ↓reduceIte, and_self]
        exact div_nonneg (hMgNonneg x (by simp [onesFinset, hgx, hu]) y (by simp [zerosFinset, hgy, hv])) hGg.le
      · simp [compatBlockFactor]; split_ifs <;> norm_num
    have hprod := specBound_product (sideFinset g (u j₀)) (fiberRest u)
      (sideFinset g (v j₀)) (fiberRest v)
      (compatBlockFactor g Mg Gg (u j₀) (v j₀))
      (fun X Y => ∏ j ∈ J', compatBlockFactor g Mg Gg (u j) (v j) (X j) (Y j))
      hFactorNonneg zero_le_one hFactorSpec ih
    rw [one_mul] at hprod
    -- Transfer SpecBound along the bijection (x, X') ↦ updateBlock X' j₀ x.
    refine ⟨fun U V hU hV => ?_⟩
    let U' : Word k × BlockWord m k → ℝ := fun p => U (updateBlock p.2 j₀ p.1)
    let V' : Word k × BlockWord m k → ℝ := fun q => V (updateBlock q.2 j₀ q.1)
    have hbij : ∀ w : Word m,
        ∀ (F : BlockWord m k → ℝ),
          ∑ X ∈ fiberJ w, F X = ∑ p ∈ sideFinset g (w j₀) ×ˢ fiberRest w, F (updateBlock p.2 j₀ p.1) := by
      intro w F
      refine (Finset.sum_nbij (fun X => (X j₀, updateBlock X j₀ (fun _ => false))) ?_ ?_ ?_ ?_)
      · intro X hX
        obtain ⟨hin, hout⟩ := (Finset.mem_filter.mp hX).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin j₀ (Finset.mem_insert_self ..)⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro j hj
          have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
          simp [updateBlock, hne, hin j (Finset.mem_insert_of_mem hj)]
        · intro j hj
          by_cases heq : j = j₀
          · subst heq; simp [updateBlock]
          · simp [updateBlock, heq, hout j (by simp [heq, hj])]
      · intro X1 _ X2 _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        funext j
        by_cases hj : j = j₀
        · subst hj; exact h1
        · have := congrFun h2 j; simpa [updateBlock, hj] using this
      · intro ⟨x, X'⟩ hp
        obtain ⟨hx, hX'⟩ := Finset.mem_product.mp hp
        obtain ⟨hin, hout⟩ := (Finset.mem_filter.mp hX').2
        have hgx := (Finset.mem_filter.mp hx).2
        dsimp only at hin hout hgx
        refine ⟨updateBlock X' j₀ x, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · simp [updateBlock, hgx]
            · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj')
              simp [updateBlock, hne, hin j hj']
          · intro j hj
            have hne : j ≠ j₀ := fun h => hj (h ▸ Finset.mem_insert_self ..)
            have hnot : j ∉ J' := fun h => hj (Finset.mem_insert_of_mem h)
            simp only [updateBlock, hne, ↓reduceIte]
            exact hout j hnot
        · refine Prod.ext (by simp [updateBlock]) ?_
          funext j
          by_cases hj : j = j₀
          · subst hj
            simp only [updateBlock, ↓reduceIte]
            exact (hout j hj₀).symm
          · simp [updateBlock, hj]
      · intro X _
        have hrec : updateBlock (updateBlock X j₀ (fun _ => false)) j₀ (X j₀) = X := by
          funext j; by_cases hj : j = j₀ <;> simp [updateBlock, hj]
        rw [hrec]
    have hsumEq : ∑ X ∈ fiberJ u, ∑ Y ∈ fiberJ v,
        U X * (∏ j ∈ insert j₀ J', compatBlockFactor g Mg Gg (u j) (v j) (X j) (Y j)) * V Y =
        ∑ p ∈ sideFinset g (u j₀) ×ˢ fiberRest u, ∑ q ∈ sideFinset g (v j₀) ×ˢ fiberRest v,
          U' p * (compatBlockFactor g Mg Gg (u j₀) (v j₀) p.1 q.1 *
            ∏ j ∈ J', compatBlockFactor g Mg Gg (u j) (v j) (p.2 j) (q.2 j)) * V' q := by
      rw [hbij u]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hbij v]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.prod_insert hj₀]
      have hprodEq : ∏ j ∈ J', compatBlockFactor g Mg Gg (u j) (v j)
          (updateBlock p.2 j₀ p.1 j) (updateBlock q.2 j₀ q.1 j) =
          ∏ j ∈ J', compatBlockFactor g Mg Gg (u j) (v j) (p.2 j) (q.2 j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
        simp [updateBlock, hne]
      rw [hprodEq]
      simp only [U', V', updateBlock, ↓reduceIte]
    have hU' : ∀ p ∈ sideFinset g (u j₀) ×ˢ fiberRest u, 0 ≤ U' p := by
      intro p hp
      obtain ⟨hx, hX'⟩ := Finset.mem_product.mp hp
      obtain ⟨hin, hout⟩ := (Finset.mem_filter.mp hX').2
      have hgx := (Finset.mem_filter.mp hx).2
      apply hU
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp [updateBlock, hgx]
        · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj')
          simp [updateBlock, hne, hin j hj']
      · intro j hj
        have hne : j ≠ j₀ := fun h => hj (h ▸ Finset.mem_insert_self ..)
        have hnot : j ∉ J' := fun h => hj (Finset.mem_insert_of_mem h)
        simp [updateBlock, hne, hout j hnot]
    have hV' : ∀ q ∈ sideFinset g (v j₀) ×ˢ fiberRest v, 0 ≤ V' q := by
      intro q hq
      obtain ⟨hy, hY'⟩ := Finset.mem_product.mp hq
      obtain ⟨hin, hout⟩ := (Finset.mem_filter.mp hY').2
      have hgy := (Finset.mem_filter.mp hy).2
      apply hV
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp [updateBlock, hgy]
        · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj')
          simp [updateBlock, hne, hin j hj']
      · intro j hj
        have hne : j ≠ j₀ := fun h => hj (h ▸ Finset.mem_insert_self ..)
        have hnot : j ∉ J' := fun h => hj (Finset.mem_insert_of_mem h)
        simp [updateBlock, hne, hout j hnot]
    have hb := hprod.bound U' V' hU' hV'
    rw [hsumEq, hbij u (fun X => U X ^ 2), hbij v (fun Y => V Y ^ 2)]
    exact hb

/-- **Theorem P1 (Agreement-Compatible `α = 1/2` Spectral DV Composition for STANDARD `KW_{f ⋄ g}`):**
For ANY non-constant `f : Word m → Bool` and ANY non-constant `g : Word k → Bool`
(no `StrongComposeKW`, no `BalancedWitness` needed!), given nonnegative kernels `Mf`, `Mg` with:
- outer witness vectors `(af, bf)` achieving `Gf = afᵀ Mf bf` and monochromatic leaf cap `τf`,
- inner witness vectors `(ag, bg)` achieving `Gg = agᵀ Mg bg > 0`, full-matrix `SpecBound G H Mg Gg`,
  and monochromatic leaf cap `τg`,
every deterministic protocol `p` solving **STANDARD** `ComposedKW f g` obeys:
`(Gf * Gg) ^ 2 ≤ (p.leaves : ℝ) * (τf * τg) ^ 2`. -/
theorem compat_bilinear_compose_leaves_bound {m k : Nat}
    (f : Word m → Bool) (g : Word k → Bool)
    (Mf : Word m → Word m → ℝ) (Mg : Word k → Word k → ℝ)
    (af bf : Word m → ℝ) (ag bg : Word k → ℝ)
    {Gf Gg τf τg : ℝ}
    (hMfNonneg : ∀ u ∈ onesFinset f, ∀ v ∈ zerosFinset f, 0 ≤ Mf u v)
    (hMgNonneg : ∀ x ∈ onesFinset g, ∀ y ∈ zerosFinset g, 0 ≤ Mg x y)
    (haf : ∀ u ∈ onesFinset f, 0 ≤ af u) (hbf : ∀ v ∈ zerosFinset f, 0 ≤ bf v)
    (hag : ∀ x ∈ onesFinset g, 0 ≤ ag x) (hbg : ∀ y ∈ zerosFinset g, 0 ≤ bg y)
    (hNaf : ∑ u ∈ onesFinset f, af u ^ 2 = 1) (hNbf : ∑ v ∈ zerosFinset f, bf v ^ 2 = 1)
    (hNag : ∑ x ∈ onesFinset g, ag x ^ 2 = 1) (hNbg : ∑ y ∈ zerosFinset g, bg y ^ 2 = 1)
    (hGf : ∑ u ∈ onesFinset f, ∑ v ∈ zerosFinset f, af u * Mf u v * bf v = Gf)
    (hGg : ∑ x ∈ onesFinset g, ∑ y ∈ zerosFinset g, ag x * Mg x y * bg y = Gg)
    (hGf0 : 0 ≤ Gf) (hGgPos : 0 < Gg) (hτf0 : 0 ≤ τf) (hτg0 : 0 ≤ τg)
    (hMgSpec : SpecBound (onesFinset g) (zerosFinset g) Mg Gg)
    (hcapF : ∀ U ⊆ onesFinset f, ∀ V ⊆ zerosFinset f,
      (∃ j : Fin m, ∀ u ∈ U, ∀ v ∈ V, u j ≠ v j) → SpecBound U V Mf τf)
    (hcapG : ∀ U ⊆ onesFinset g, ∀ V ⊆ zerosFinset g,
      (∃ i : Fin k, ∀ x ∈ U, ∀ y ∈ V, x i ≠ y i) → SpecBound U V Mg τg)
    (p : RelProtocol (BlockWord m k) (BlockWord m k) (Fin m × Fin k))
    (hp : SolvesRel (ComposedKW f g) p) :
    (Gf * Gg) ^ 2 ≤ (p.leaves : ℝ) * (τf * τg) ^ 2 := by
  let Af := onesFinset f
  let Bf := zerosFinset f
  let G := onesFinset g
  let H := zerosFinset g
  let Xdom : Finset (BlockWord m k) := Finset.univ.filter fun X => blockComposeFn f g X = true
  let Ydom : Finset (BlockWord m k) := Finset.univ.filter fun Y => blockComposeFn f g Y = false
  let Mcomp := compatLiftKernel f g Mf Mg Gg
  -- Step 1: Monochromatic leaf cap SpecBound U V Mcomp (τf * τg) for STANDARD ComposedKW f g!
  have hLeafCap : ∀ U ⊆ Xdom, ∀ V ⊆ Ydom,
      (∃ out : Fin m × Fin k, ∀ X ∈ U, ∀ Y ∈ V, (ComposedKW f g).valid X Y →
        (ComposedKW f g).accepts X Y out) →
      SpecBound U V Mcomp (τf * τg) := by
    intro U hU V hV ⟨⟨jStar, iStar⟩, hmono⟩
    -- Partition U by g (X jStar) and V by g (Y jStar).
    let U1 := U.filter fun X => g (X jStar) = true
    let U0 := U.filter fun X => g (X jStar) = false
    let V1 := V.filter fun Y => g (Y jStar) = true
    let V0 := V.filter fun Y => g (Y jStar) = false
    have hUsplit : U = U1 ∪ U0 := by ext X; cases h : g (X jStar) <;> simp [U1, U0, h]
    have hVsplit : V = V0 ∪ V1 := by ext Y; cases h : g (Y jStar) <;> simp [V0, V1, h]
    have hdU : Disjoint U1 U0 := Finset.disjoint_left.mpr fun X h1 h0 =>
      Bool.noConfusion ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h0).2)
    have hdV : Disjoint V0 V1 := Finset.disjoint_left.mpr fun Y h0 h1 =>
      Bool.noConfusion ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)
    -- Off-diagonal blocks (U1 × V1) and (U0 × V0) vanish identically because X jStar ≠ Y jStar!
    have hzero11 : ∀ X ∈ U1, ∀ Y ∈ V1, Mcomp X Y = 0 := by
      intro X hX Y hY
      obtain ⟨hXU, hgX⟩ := Finset.mem_filter.mp hX
      obtain ⟨hYV, hgY⟩ := Finset.mem_filter.mp hY
      have hval : (ComposedKW f g).valid X Y :=
        ⟨(Finset.mem_filter.mp (hU hXU)).2, (Finset.mem_filter.mp (hV hYV)).2⟩
      have hbit : X jStar iStar ≠ Y jStar iStar := hmono X hXU Y hYV hval
      have hne : X jStar ≠ Y jStar := fun h => hbit (congrFun h iStar)
      have hfac : compatBlockFactor g Mg Gg (evalBlocks g X jStar) (evalBlocks g Y jStar) (X jStar) (Y jStar) = 0 := by
        simp [compatBlockFactor, evalBlocks, hgX, hgY, hne]
      have hprod0 : (∏ j : Fin m, compatBlockFactor g Mg Gg (evalBlocks g X j) (evalBlocks g Y j) (X j) (Y j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ jStar) hfac
      simp [Mcomp, compatLiftKernel, hprod0]
    have hzero00 : ∀ X ∈ U0, ∀ Y ∈ V0, Mcomp X Y = 0 := by
      intro X hX Y hY
      obtain ⟨hXU, hgX⟩ := Finset.mem_filter.mp hX
      obtain ⟨hYV, hgY⟩ := Finset.mem_filter.mp hY
      have hval : (ComposedKW f g).valid X Y :=
        ⟨(Finset.mem_filter.mp (hU hXU)).2, (Finset.mem_filter.mp (hV hYV)).2⟩
      have hbit : X jStar iStar ≠ Y jStar iStar := hmono X hXU Y hYV hval
      have hne : X jStar ≠ Y jStar := fun h => hbit (congrFun h iStar)
      have hfac : compatBlockFactor g Mg Gg (evalBlocks g X jStar) (evalBlocks g Y jStar) (X jStar) (Y jStar) = 0 := by
        simp [compatBlockFactor, evalBlocks, hgX, hgY, hne]
      have hprod0 : (∏ j : Fin m, compatBlockFactor g Mg Gg (evalBlocks g X j) (evalBlocks g Y j) (X j) (Y j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ jStar) hfac
      simp [Mcomp, compatLiftKernel, hprod0]
    -- Helper to bound each diagonal block (U_b × V_{!b}) via Kronecker + Block-Norm + Submatrix!
    have hdiagBlock : ∀ (b : Bool) (Ub : Finset (BlockWord m k)) (Vb : Finset (BlockWord m k)),
        Ub ⊆ U → Vb ⊆ V →
        (∀ X ∈ Ub, g (X jStar) = b) → (∀ Y ∈ Vb, g (Y jStar) = !b) →
        SpecBound Ub Vb Mcomp (τf * τg) := by
      intro b Ub Vb hUbU hVbV hgbX hgbY
      -- Split Ub, Vb further by the inner bit X jStar iStar (or use mono rectangle of KW_g directly!).
      -- Since ∀ X ∈ Ub, ∀ Y ∈ Vb, X jStar iStar ≠ Y jStar iStar, the projections onto jStar are mono for KW_g!
      let Gproj : Finset (Word k) := Ub.image (fun X => X jStar)
      let Hproj : Finset (Word k) := Vb.image (fun Y => Y jStar)
      have hProjDiff : ∀ x ∈ Gproj, ∀ y ∈ Hproj, x iStar ≠ y iStar := by
        intro x hx y hy
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hy
        exact hmono X (hUbU hX) Y (hVbV hY)
          ⟨(Finset.mem_filter.mp (hU (hUbU hX))).2, (Finset.mem_filter.mp (hV (hVbV hY))).2⟩
      have hInnerSpec : SpecBound Gproj Hproj (symInnerKernel g Mg) τg := by
        cases b
        · have hGsub : Hproj ⊆ G := by
            intro y hy; obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hy
            simpa [G, onesFinset] using hgbY Y hY
          have hHsub : Gproj ⊆ H := by
            intro x hx; obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hx
            simpa [H, zerosFinset] using hgbX X hX
          have hcap1 := hcapG Hproj hGsub Gproj hHsub ⟨iStar, fun y hy x hx => (hProjDiff x hx y hy).symm⟩
          have htr := specBound_transpose Hproj Gproj Mg hcap1
          refine specBound_mono_entries _ _ _ (fun x y => Mg y x) ?_ htr
          intro x hx y hy
          have hgx : g x = false := (Finset.mem_filter.mp (hHsub hx)).2
          have hgy : g y = true := (Finset.mem_filter.mp (hGsub hy)).2
          simp [symInnerKernel, hgx, hgy]
        · have hGsub : Gproj ⊆ G := by
            intro x hx; obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hx
            simpa [G, onesFinset] using hgbX X hX
          have hHsub : Hproj ⊆ H := by
            intro y hy; obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hy
            simpa [H, zerosFinset] using hgbY Y hY
          have hcap1 := hcapG Gproj hGsub Hproj hHsub ⟨iStar, hProjDiff⟩
          refine specBound_mono_entries _ _ _ Mg ?_ hcap1
          intro x hx y hy
          have hgx : g x = true := (Finset.mem_filter.mp (hGsub hx)).2
          have hgy : g y = false := (Finset.mem_filter.mp (hHsub hy)).2
          simp [symInnerKernel, hgx, hgy]
      -- Outer monochromatic rectangle Af_b × Bf_{!b} has SpecBound τf!
      let Af_b : Finset (Word m) := Af.filter fun u => u jStar = b
      let Bf_b : Finset (Word m) := Bf.filter fun v => v jStar = !b
      have hOuterSpec : SpecBound Af_b Bf_b Mf τf :=
        hcapF Af_b (Finset.filter_subset ..) Bf_b (Finset.filter_subset ..)
          ⟨jStar, fun u hu v hv => by
            rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
            cases b <;> decide⟩
      -- Rest-of-blocks kernel on J' = Finset.univ.erase jStar has SpecBound τf by Block-Norm + Tensor!
      let J' : Finset (Fin m) := Finset.univ.erase jStar
      let restFiber (w : Word m) : Finset (BlockWord m k) :=
        Finset.univ.filter fun X => (∀ j ∈ J', g (X j) = w j) ∧ (∀ j ∉ J', X j = fun _ => false)
      let Krest (X Y : BlockWord m k) : ℝ :=
        Mf (fun j => if j = jStar then b else g (X j))
           (fun j => if j = jStar then !b else g (Y j)) *
        ∏ j ∈ J', compatBlockFactor g Mg Gg (g (X j)) (g (Y j)) (X j) (Y j)
      have hRestSpec : SpecBound (Af_b.biUnion restFiber) (Bf_b.biUnion restFiber) Krest τf := by
        have hbl := specBound_block_lift Af_b Bf_b Mf τf 1
          hOuterSpec zero_le_one restFiber restFiber
          (fun u1 hu1 u2 hu2 hne => Finset.disjoint_left.mpr fun X h1 h2 => hne (funext fun j => by
            by_cases hj : j = jStar
            · subst hj; exact ((Finset.mem_filter.mp hu1).2).trans ((Finset.mem_filter.mp hu2).2).symm
            · have hj' : j ∈ J' := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
              exact ((Finset.mem_filter.mp h1).2.1 j hj').symm.trans ((Finset.mem_filter.mp h2).2.1 j hj')))
          (fun v1 hv1 v2 hv2 hne => Finset.disjoint_left.mpr fun Y h1 h2 => hne (funext fun j => by
            by_cases hj : j = jStar
            · subst hj; exact ((Finset.mem_filter.mp hv1).2).trans ((Finset.mem_filter.mp hv2).2).symm
            · have hj' : j ∈ J' := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
              exact ((Finset.mem_filter.mp h1).2.1 j hj').symm.trans ((Finset.mem_filter.mp h2).2.1 j hj')))
          Krest (fun u hu v hv => by
            have hten := specBound_fiber_tensor g Mg hGgPos hMgNonneg hMgSpec u v J'
            have hsc := specBound_scale (restFiber u) (restFiber v)
              (fun X Y => ∏ j ∈ J', compatBlockFactor g Mg Gg (u j) (v j) (X j) (Y j))
              (hMfNonneg u ((Finset.filter_subset ..) hu) v ((Finset.filter_subset ..) hv)) hten
            refine specBound_mono_entries _ _ _ _ (fun X hX Y hY => ?_) hsc
            have hu' : (fun j => if j = jStar then b else g (X j)) = u := funext fun j => by
              by_cases hj : j = jStar
              · subst hj; simp [(Finset.mem_filter.mp hu).2]
              · simp [hj, (Finset.mem_filter.mp hX).2.1 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
            have hv' : (fun j => if j = jStar then !b else g (Y j)) = v := funext fun j => by
              by_cases hj : j = jStar
              · subst hj; simp [(Finset.mem_filter.mp hv).2]
              · simp [hj, (Finset.mem_filter.mp hY).2.1 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
            have hprod : ∏ j ∈ J', compatBlockFactor g Mg Gg (g (X j)) (g (Y j)) (X j) (Y j) =
                ∏ j ∈ J', compatBlockFactor g Mg Gg (u j) (v j) (X j) (Y j) :=
              Finset.prod_congr rfl fun j hj => by
                rw [(Finset.mem_filter.mp hX).2.1 j hj, (Finset.mem_filter.mp hY).2.1 j hj]
            simp only [Krest, hu', hv', hprod, le_rfl])
        simpa using hbl
      -- Combine Gproj × Hproj (τg) with restFiber (τf) via Kronecker product, then embed Ub, Vb!
      have hInnerNonneg : ∀ x ∈ Gproj, ∀ y ∈ Hproj, 0 ≤ symInnerKernel g Mg x y := by
        intro x hx y hy
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hy
        have hgx := hgbX X hX
        have hgy := hgbY Y hY
        cases b <;> simp only [symInnerKernel, hgx, hgy, Bool.false_eq_true, Bool.true_eq_false,
          false_and, ↓reduceIte]
        · exact hMgNonneg (Y jStar) (by simp [onesFinset, hgy]) (X jStar) (by simp [zerosFinset, hgx])
        · exact hMgNonneg (X jStar) (by simp [onesFinset, hgx]) (Y jStar) (by simp [zerosFinset, hgy])
      have hKron := specBound_product Gproj (Af_b.biUnion restFiber) Hproj (Bf_b.biUnion restFiber)
        (symInnerKernel g Mg) Krest hInnerNonneg hτf0 hInnerSpec hRestSpec
      -- Embed Ub ↪ Gproj × (Af_b.biUnion restFiber) via X ↦ (X jStar, updateBlock X jStar 0).
      let splitMap (Z : BlockWord m k) : Word k × BlockWord m k :=
        (Z jStar, updateBlock Z jStar (fun _ => false))
      have hsplitInj : Function.Injective splitMap := by
        intro Z1 Z2 heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        funext j
        by_cases hj : j = jStar
        · subst hj; exact h1
        · have := congrFun h2 j; simpa [splitMap, updateBlock, hj] using this
      have hUbImg : Ub.image splitMap ⊆ Gproj ×ˢ (Af_b.biUnion restFiber) := by
        intro p hp
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hp
        refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨X, hX, rfl⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨evalBlocks g X, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (hU (hUbU hX))).2⟩, hgbX X hX⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro j hj
            have hne : j ≠ jStar := (Finset.mem_erase.mp hj).1
            simp [splitMap, updateBlock, hne, evalBlocks]
          · intro j hj
            have heq : j = jStar := by
              by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
            subst heq; simp [splitMap, updateBlock]
      have hVbImg : Vb.image splitMap ⊆ Hproj ×ˢ (Bf_b.biUnion restFiber) := by
        intro q hq
        obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hq
        refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨Y, hY, rfl⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨evalBlocks g Y, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (hV (hVbV hY))).2⟩, hgbY Y hY⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro j hj
            have hne : j ≠ jStar := (Finset.mem_erase.mp hj).1
            simp [splitMap, updateBlock, hne, evalBlocks]
          · intro j hj
            have heq : j = jStar := by
              by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
            subst heq; simp [splitMap, updateBlock]
      have hSub := specBound_submatrix hUbImg hVbImg hKron
      refine ⟨fun uVec vVec huVec hvVec => ?_⟩
      let uImg : Word k × BlockWord m k → ℝ := fun p => uVec (updateBlock p.2 jStar p.1)
      let vImg : Word k × BlockWord m k → ℝ := fun q => vVec (updateBlock q.2 jStar q.1)
      have hrec : ∀ Z : BlockWord m k, updateBlock (splitMap Z).2 jStar (splitMap Z).1 = Z := by
        intro Z; funext j; by_cases hj : j = jStar <;> simp [splitMap, updateBlock, hj]
      have hMmatch : ∀ X ∈ Ub, ∀ Y ∈ Vb,
          Mcomp X Y = symInnerKernel g Mg (splitMap X).1 (splitMap Y).1 *
            Krest (splitMap X).2 (splitMap Y).2 := by
        intro X hX Y hY
        have hXdom : blockComposeFn f g X = true := (Finset.mem_filter.mp (hU (hUbU hX))).2
        have hYdom : blockComposeFn f g Y = false := (Finset.mem_filter.mp (hV (hVbV hY))).2
        have hgx := hgbX X hX
        have hgy := hgbY Y hY
        have hne : b ≠ !b := by cases b <;> decide
        have hprodSplit : (∏ j : Fin m, compatBlockFactor g Mg Gg (evalBlocks g X j) (evalBlocks g Y j) (X j) (Y j)) =
            compatBlockFactor g Mg Gg b (!b) (X jStar) (Y jStar) *
            ∏ j ∈ J', compatBlockFactor g Mg Gg (g (X j)) (g (Y j)) (X j) (Y j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jStar)]
          simp [evalBlocks, hgx, hgy, J']
        have hprodRest : (∏ j ∈ J', compatBlockFactor g Mg Gg
            (g ((splitMap X).2 j)) (g ((splitMap Y).2 j)) ((splitMap X).2 j) ((splitMap Y).2 j)) =
            ∏ j ∈ J', compatBlockFactor g Mg Gg (g (X j)) (g (Y j)) (X j) (Y j) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne' : j ≠ jStar := (Finset.mem_erase.mp hj).1
          simp [splitMap, updateBlock, hne']
        have hevalX : (fun j => if j = jStar then b else g ((splitMap X).2 j)) = evalBlocks g X := by
          funext j; by_cases hj : j = jStar
          · subst hj; simp [evalBlocks, hgx]
          · simp [splitMap, updateBlock, evalBlocks, hj]
        have hevalY : (fun j => if j = jStar then !b else g ((splitMap Y).2 j)) = evalBlocks g Y := by
          funext j; by_cases hj : j = jStar
          · subst hj; simp [evalBlocks, hgy]
          · simp [splitMap, updateBlock, evalBlocks, hj]
        simp only [Mcomp, compatLiftKernel, hXdom, hYdom, and_self, ↓reduceIte, Krest]
        rw [hprodSplit, hevalX, hevalY, hprodRest]
        have hfac : compatBlockFactor g Mg Gg b (!b) (X jStar) (Y jStar) =
            symInnerKernel g Mg (X jStar) (Y jStar) / Gg := by
          simp [compatBlockFactor, hne]
        rw [hfac]
        simp only [splitMap]
        field_simp [hGgPos.ne']
      have hsumEq : ∑ X ∈ Ub, ∑ Y ∈ Vb, uVec X * Mcomp X Y * vVec Y =
          ∑ p ∈ Ub.image splitMap, ∑ q ∈ Vb.image splitMap,
            uImg p * (symInnerKernel g Mg p.1 q.1 * Krest p.2 q.2) * vImg q := by
        rw [Finset.sum_image (fun x _ y _ h => hsplitInj h)]
        refine Finset.sum_congr rfl fun X hX => ?_
        rw [Finset.sum_image (fun x _ y _ h => hsplitInj h)]
        refine Finset.sum_congr rfl fun Y hY => ?_
        simp only [uImg, vImg, hrec, hMmatch X hX Y hY]
      have hnu : ∑ p ∈ Ub.image splitMap, uImg p ^ 2 = ∑ X ∈ Ub, uVec X ^ 2 := by
        rw [Finset.sum_image (fun x _ y _ h => hsplitInj h)]
        exact Finset.sum_congr rfl fun X _ => by simp [uImg, hrec]
      have hnv : ∑ q ∈ Vb.image splitMap, vImg q ^ 2 = ∑ Y ∈ Vb, vVec Y ^ 2 := by
        rw [Finset.sum_image (fun x _ y _ h => hsplitInj h)]
        exact Finset.sum_congr rfl fun Y _ => by simp [vImg, hrec]
      have hb := hSub.bound uImg vImg
        (fun p hp => by obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hp; simpa [uImg, hrec] using huVec X hX)
        (fun q hq => by obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hq; simpa [vImg, hrec] using hvVec Y hY)
      rw [hsumEq]
      rw [hnu, hnv] at hb
      linarith
    have hb10 := hdiagBlock true U1 V0 (Finset.filter_subset ..) (Finset.filter_subset ..)
      (fun X hX => (Finset.mem_filter.mp hX).2) (fun Y hY => (Finset.mem_filter.mp hY).2)
    have hb01 := hdiagBlock false U0 V1 (Finset.filter_subset ..) (Finset.filter_subset ..)
      (fun X hX => (Finset.mem_filter.mp hX).2) (fun Y hY => (Finset.mem_filter.mp hY).2)
    exact specBound_directSum hUsplit hdU hVsplit hdV (mul_nonneg hτf0 hτg0)
      hzero11 hzero00 hb10 hb01
  -- Step 2: Apply protocol induction to get SpecBound Xdom Ydom Mcomp (√(p.leaves) * (τf * τg)).
  have hRootSpec := specBound_protocol_leaves (Rel := ComposedKW f g) p Xdom Ydom Mcomp
    (mul_nonneg hτf0 hτg0) (fun X _ Y _ hv => hp X Y hv) hLeafCap
  -- Step 3: Evaluate on the product-fiber witness vectors aTilde, bTilde to get Gf * Gg!
  let cSide (b : Bool) : Word k → ℝ := if b then ag else bg
  let aTilde (X : BlockWord m k) : ℝ := af (evalBlocks g X) * ∏ j : Fin m, cSide (g (X j)) (X j)
  let bTilde (Y : BlockWord m k) : ℝ := bf (evalBlocks g Y) * ∏ j : Fin m, cSide (g (Y j)) (Y j)
  have hcNonneg : ∀ (b : Bool) (x : Word k), x ∈ sideFinset g b → 0 ≤ cSide b x := by
    intro b x hx
    cases b
    · exact hbg x (by simpa [sideFinset, zerosFinset] using hx)
    · exact hag x (by simpa [sideFinset, onesFinset] using hx)
  have hcNorm : ∀ b : Bool, ∑ x ∈ sideFinset g b, cSide b x ^ 2 = 1 := by
    intro b
    cases b
    · simpa [cSide, sideFinset, zerosFinset] using hNbg
    · simpa [cSide, sideFinset, onesFinset] using hNag
  have hFiberSq : ∀ w : Word m,
      ∑ X ∈ fiberFinset g w, (∏ j : Fin m, cSide (w j) (X j)) ^ 2 = 1 := by
    intro w
    have hbij : ∑ X ∈ fiberFinset g w, (∏ j : Fin m, cSide (w j) (X j)) ^ 2 =
        ∑ X ∈ Fintype.piFinset (fun j : Fin m => sideFinset g (w j)),
          ∏ j : Fin m, cSide (w j) (X j) ^ 2 := by
      have hset : fiberFinset g w = Fintype.piFinset (fun j : Fin m => sideFinset g (w j)) := by
        ext X; simp [fiberFinset, sideFinset, Fintype.mem_piFinset]
      rw [hset]
      exact Finset.sum_congr rfl fun X _ => by rw [Finset.prod_pow]
    rw [hbij, ← Finset.prod_univ_sum (t := fun j : Fin m => sideFinset g (w j))
      (f := fun j x => cSide (w j) x ^ 2)]
    simp [hcNorm]
  have hXpart : Xdom = Af.biUnion (fiberFinset g) := by
    ext X
    simp only [Xdom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Af, onesFinset, fiberFinset, blockComposeFn]
    exact ⟨fun h => ⟨evalBlocks g X, h, fun _ => rfl⟩, fun ⟨u, hu, heq⟩ => by
      have : evalBlocks g X = u := funext heq; rwa [this]⟩
  have hYpart : Ydom = Bf.biUnion (fiberFinset g) := by
    ext Y
    simp only [Ydom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Bf, zerosFinset, fiberFinset, blockComposeFn]
    exact ⟨fun h => ⟨evalBlocks g Y, h, fun _ => rfl⟩, fun ⟨v, hv, heq⟩ => by
      have : evalBlocks g Y = v := funext heq; rwa [this]⟩
  have hFiberDisj : ∀ u1 u2 : Word m, u1 ≠ u2 → Disjoint (fiberFinset g u1) (fiberFinset g u2) :=
    fun u1 u2 hne => Finset.disjoint_left.mpr fun X h1 h2 =>
      hne (funext fun j => ((Finset.mem_filter.mp h1).2 j).symm.trans ((Finset.mem_filter.mp h2).2 j))
  have hNormA : ∑ X ∈ Xdom, aTilde X ^ 2 = 1 := by
    rw [hXpart, Finset.sum_biUnion (fun u1 _ u2 _ hne => hFiberDisj u1 u2 hne)]
    have hterm : ∀ u ∈ Af, ∑ X ∈ fiberFinset g u, aTilde X ^ 2 = af u ^ 2 := by
      intro u _
      have hrew : ∑ X ∈ fiberFinset g u, aTilde X ^ 2 =
          af u ^ 2 * ∑ X ∈ fiberFinset g u, (∏ j : Fin m, cSide (u j) (X j)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun X hX => ?_
        have hev : evalBlocks g X = u := funext (Finset.mem_filter.mp hX).2
        have hpr : ∏ j : Fin m, cSide (g (X j)) (X j) = ∏ j : Fin m, cSide (u j) (X j) :=
          Finset.prod_congr rfl fun j _ => by rw [(Finset.mem_filter.mp hX).2 j]
        simp only [aTilde, hev, hpr, mul_pow]
      rw [hrew, hFiberSq u, mul_one]
    rw [Finset.sum_congr rfl hterm]
    exact hNaf
  have hNormB : ∑ Y ∈ Ydom, bTilde Y ^ 2 = 1 := by
    rw [hYpart, Finset.sum_biUnion (fun v1 _ v2 _ hne => hFiberDisj v1 v2 hne)]
    have hterm : ∀ v ∈ Bf, ∑ Y ∈ fiberFinset g v, bTilde Y ^ 2 = bf v ^ 2 := by
      intro v _
      have hrew : ∑ Y ∈ fiberFinset g v, bTilde Y ^ 2 =
          bf v ^ 2 * ∑ Y ∈ fiberFinset g v, (∏ j : Fin m, cSide (v j) (Y j)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y hY => ?_
        have hev : evalBlocks g Y = v := funext (Finset.mem_filter.mp hY).2
        have hpr : ∏ j : Fin m, cSide (g (Y j)) (Y j) = ∏ j : Fin m, cSide (v j) (Y j) :=
          Finset.prod_congr rfl fun j _ => by rw [(Finset.mem_filter.mp hY).2 j]
        simp only [bTilde, hev, hpr, mul_pow]
      rw [hrew, hFiberSq v, mul_one]
    rw [Finset.sum_congr rfl hterm]
    exact hNbf
  have hInnerVal : ∀ u v : Word m,
      ∑ X ∈ fiberFinset g u, ∑ Y ∈ fiberFinset g v,
        (∏ j : Fin m, cSide (u j) (X j)) *
        (∏ j : Fin m, compatBlockFactor g Mg Gg (u j) (v j) (X j) (Y j)) *
        (∏ j : Fin m, cSide (v j) (Y j)) = 1 := by
    intro u v
    have hset : ∀ w : Word m, fiberFinset g w = Fintype.piFinset (fun j : Fin m => sideFinset g (w j)) :=
      fun w => by ext X; simp [fiberFinset, sideFinset, Fintype.mem_piFinset]
    rw [hset u, hset v]
    have hcomb : ∀ (X Y : BlockWord m k),
        (∏ j : Fin m, cSide (u j) (X j)) *
        (∏ j : Fin m, compatBlockFactor g Mg Gg (u j) (v j) (X j) (Y j)) *
        (∏ j : Fin m, cSide (v j) (Y j)) =
        ∏ j : Fin m, (cSide (u j) (X j) * compatBlockFactor g Mg Gg (u j) (v j) (X j) (Y j) *
          cSide (v j) (Y j)) := by
      intro X Y
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hcomb]
    rw [← Finset.sum_product']
    have hpairPi : (Fintype.piFinset fun j : Fin m => sideFinset g (u j)) ×ˢ
        (Fintype.piFinset fun j : Fin m => sideFinset g (v j)) =
        (Fintype.piFinset fun j : Fin m => sideFinset g (u j) ×ˢ sideFinset g (v j)).image
          (fun Z => (fun j => (Z j).1, fun j => (Z j).2)) := by
      ext ⟨X, Y⟩
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_image]
      constructor
      · intro ⟨hX, hY⟩
        exact ⟨fun j => (X j, Y j), fun j => ⟨hX j, hY j⟩, rfl⟩
      · rintro ⟨Z, hZ, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨fun j => (hZ j).1, fun j => (hZ j).2⟩
    rw [hpairPi, Finset.sum_image]
    · dsimp only
      rw [← Finset.prod_univ_sum
        (t := fun j : Fin m => sideFinset g (u j) ×ˢ sideFinset g (v j))
        (f := fun j z => cSide (u j) z.1 * compatBlockFactor g Mg Gg (u j) (v j) z.1 z.2 * cSide (v j) z.2)]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [Finset.sum_product]
      cases hu : u j <;> cases hv : v j
      · have hdiag : ∑ x ∈ sideFinset g false, ∑ y ∈ sideFinset g false,
            cSide false x * (if x = y then (1 : ℝ) else 0) * cSide false y =
            ∑ x ∈ sideFinset g false, cSide false x ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hrew : ∀ y ∈ sideFinset g false,
              cSide false x * (if x = y then (1 : ℝ) else 0) * cSide false y =
              if y = x then cSide false x ^ 2 else 0 := by
            intro y _
            by_cases h : y = x
            · subst h; simp [sq]
            · have h' : x ≠ y := Ne.symm h; simp [h, h']
          rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' _ x, if_pos hx]
        simpa [compatBlockFactor] using hdiag.trans (hcNorm false)
      · have hrew : ∑ x ∈ sideFinset g false, ∑ y ∈ sideFinset g true,
            cSide false x * compatBlockFactor g Mg Gg false true x y * cSide true y =
            (∑ y ∈ G, ∑ x ∈ H, ag y * Mg y x * bg x) / Gg := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hgx : g x = false := (Finset.mem_filter.mp hx).2
          have hgy : g y = true := (Finset.mem_filter.mp hy).2
          simp only [compatBlockFactor, symInnerKernel, cSide, hgx, hgy,
            ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, Bool.true_eq_false, and_self]
          ring
        rw [hrew, hGg, div_self hGgPos.ne']
      · have hrew : ∑ x ∈ sideFinset g true, ∑ y ∈ sideFinset g false,
            cSide true x * compatBlockFactor g Mg Gg true false x y * cSide false y =
            (∑ x ∈ G, ∑ y ∈ H, ag x * Mg x y * bg y) / Gg := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hgx : g x = true := (Finset.mem_filter.mp hx).2
          have hgy : g y = false := (Finset.mem_filter.mp hy).2
          simp only [compatBlockFactor, symInnerKernel, cSide, hgx, hgy,
            ne_eq, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, and_self]
          ring
        rw [hrew, hGg, div_self hGgPos.ne']
      · have hdiag : ∑ x ∈ sideFinset g true, ∑ y ∈ sideFinset g true,
            cSide true x * (if x = y then (1 : ℝ) else 0) * cSide true y =
            ∑ x ∈ sideFinset g true, cSide true x ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hrew : ∀ y ∈ sideFinset g true,
              cSide true x * (if x = y then (1 : ℝ) else 0) * cSide true y =
              if y = x then cSide true x ^ 2 else 0 := by
            intro y _
            by_cases h : y = x
            · subst h; simp [sq]
            · have h' : x ≠ y := Ne.symm h; simp [h, h']
          rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' _ x, if_pos hx]
        simpa [compatBlockFactor] using hdiag.trans (hcNorm true)
    · intro Z1 _ Z2 _ hEq
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      funext j
      exact Prod.ext (congrFun h1 j) (congrFun h2 j)
  have hRootVal : ∑ X ∈ Xdom, ∑ Y ∈ Ydom, aTilde X * Mcomp X Y * bTilde Y = Gf * Gg := by
    rw [hXpart, Finset.sum_biUnion (fun u1 _ u2 _ hne => hFiberDisj u1 u2 hne)]
    have houter : ∀ u ∈ Af,
        ∑ X ∈ fiberFinset g u, ∑ Y ∈ Ydom, aTilde X * Mcomp X Y * bTilde Y =
        (∑ v ∈ Bf, af u * Mf u v * bf v) * Gg := by
      intro u hu
      have hY : ∀ X ∈ fiberFinset g u,
          ∑ Y ∈ Ydom, aTilde X * Mcomp X Y * bTilde Y =
          ∑ v ∈ Bf, ∑ Y ∈ fiberFinset g v, aTilde X * Mcomp X Y * bTilde Y := by
        intro X _
        rw [hYpart, Finset.sum_biUnion (fun v1 _ v2 _ hne => hFiberDisj v1 v2 hne)]
      rw [Finset.sum_congr rfl hY, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hrew : ∑ X ∈ fiberFinset g u, ∑ Y ∈ fiberFinset g v, aTilde X * Mcomp X Y * bTilde Y =
          (af u * Mf u v * bf v * Gg) *
          ∑ X ∈ fiberFinset g u, ∑ Y ∈ fiberFinset g v,
            (∏ j : Fin m, cSide (u j) (X j)) *
            (∏ j : Fin m, compatBlockFactor g Mg Gg (u j) (v j) (X j) (Y j)) *
            (∏ j : Fin m, cSide (v j) (Y j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun X hX => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y hY => ?_
        have hevX : evalBlocks g X = u := funext (Finset.mem_filter.mp hX).2
        have hevY : evalBlocks g Y = v := funext (Finset.mem_filter.mp hY).2
        have hXdom : blockComposeFn f g X = true := by
          simp [blockComposeFn, hevX, (Finset.mem_filter.mp hu).2]
        have hYdom : blockComposeFn f g Y = false := by
          simp [blockComposeFn, hevY, (Finset.mem_filter.mp hv).2]
        have hpX : ∏ j : Fin m, cSide (g (X j)) (X j) = ∏ j : Fin m, cSide (u j) (X j) :=
          Finset.prod_congr rfl fun j _ => by rw [(Finset.mem_filter.mp hX).2 j]
        have hpY : ∏ j : Fin m, cSide (g (Y j)) (Y j) = ∏ j : Fin m, cSide (v j) (Y j) :=
          Finset.prod_congr rfl fun j _ => by rw [(Finset.mem_filter.mp hY).2 j]
        simp only [aTilde, bTilde, Mcomp, compatLiftKernel, hXdom, hYdom, and_self, ↓reduceIte,
          hevX, hevY, hpX, hpY]
        ring
      rw [hrew, hInnerVal u v, mul_one]
    rw [Finset.sum_congr rfl houter, ← Finset.sum_mul, hGf]
  have haNonneg : ∀ X ∈ Xdom, 0 ≤ aTilde X := by
    intro X hX
    have hfa : evalBlocks g X ∈ Af :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hX).2⟩
    exact mul_nonneg (haf _ hfa) (Finset.prod_nonneg fun j _ => hcNonneg (g (X j)) (X j) (by simp [sideFinset]))
  have hbNonneg : ∀ Y ∈ Ydom, 0 ≤ bTilde Y := by
    intro Y hY
    have hfb : evalBlocks g Y ∈ Bf :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hY).2⟩
    exact mul_nonneg (hbf _ hfb) (Finset.prod_nonneg fun j _ => hcNonneg (g (Y j)) (Y j) (by simp [sideFinset]))
  have hfinal := hRootSpec.bound aTilde bTilde haNonneg hbNonneg
  rw [hRootVal, hNormA, hNormB, Real.sqrt_one, mul_one, mul_one] at hfinal
  have hsq := pow_le_pow_left₀ (mul_nonneg hGf0 hGgPos.le) hfinal 2
  rw [mul_pow (Real.sqrt (p.leaves : ℝ)), Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  exact hsq

/-! ### Reusable Hamming-1 Leaf Cap & Concrete Corollaries (`XOR_2 ⋄ AND_2`, `XOR_2 ⋄ MAJ_3`) -/

def hammingOneKernel {n : Nat} (x y : Word n) : ℝ :=
  if wordDist x y = 1 then 1 else 0

/-- Every monochromatic rectangle `U × V` satisfies `SpecBound U V hammingOneKernel 1`
because Hamming-1 pairs across `U × V` form a 1-to-1 matching `y = flipBit i x`. -/
theorem specBound_hammingOne_mono {n : Nat} (U V : Finset (Word n)) (i : Fin n)
    (hdiff : ∀ x ∈ U, ∀ y ∈ V, x i ≠ y i) :
    SpecBound U V hammingOneKernel 1 := ⟨by
  intro u v _ _
  have hrow : ∀ x ∈ U, ∑ y ∈ V, u x * hammingOneKernel x y * v y =
      if flipBit i x ∈ V then u x * v (flipBit i x) else 0 := by
    intro x hx
    have hrew : ∀ y ∈ V, u x * hammingOneKernel x y * v y =
        if y = flipBit i x then u x * v (flipBit i x) else 0 := by
      intro y hy
      by_cases hyf : y = flipBit i x
      · subst hyf
        have hd : wordDist x (flipBit i x) = 1 := (wordDist_one_iff x (flipBit i x)).mpr
          ⟨i, ⟨by simp [flipBit], fun j hj => by simp [flipBit, hj]⟩⟩
        simp [hammingOneKernel, hd]
      · have hnd : wordDist x y ≠ 1 := by
          intro h1
          obtain ⟨j, hj⟩ := (wordDist_one_iff x y).mp h1
          have hij : i = j := unique_coord_of_hammingOne hj (hdiff x hx y hy)
          subst hij
          exact hyf (eq_flipBit_of_hammingOne hj)
        simp [hammingOneKernel, hnd, hyf]
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' V (flipBit i x)]
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter]
  let S := U.filter fun x => flipBit i x ∈ V
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S u (fun x => v (flipBit i x))
  have hs1 : ∑ x ∈ S, u x ^ 2 ≤ ∑ x ∈ U, u x ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => sq_nonneg _)
  have hs2 : ∑ x ∈ S, v (flipBit i x) ^ 2 ≤ ∑ y ∈ V, v y ^ 2 := by
    have himg : ∑ x ∈ S, v (flipBit i x) ^ 2 = ∑ y ∈ S.image (flipBit i), v y ^ 2 :=
      (Finset.sum_image (f := fun y => v y ^ 2) (fun x _ y _ h => flipBit_injective i h)).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hx).2
  have hle : (∑ x ∈ S, u x * v (flipBit i x)) ^ 2 ≤ (∑ x ∈ U, u x ^ 2) * (∑ y ∈ V, v y ^ 2) :=
    hcs.trans (mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [one_mul, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le hle⟩

/-- **Corollary P1-A (`xor2_and2_exact_eight_leaves`):**
Every deterministic protocol solving **STANDARD** `ComposedKW (parity 2) andTwo` requires
at least **`8` leaves** and **`depth ≥ 3`** (exact optimum, completely dissolving CB4's
`unbalanced_xor_and_khrap_gap`!). -/
theorem xor2_and2_exact_eight_leaves
    (p : RelProtocol (BlockWord 2 2) (BlockWord 2 2) (Fin 2 × Fin 2))
    (hp : SolvesRel (ComposedKW (parity 2) andTwo) p) :
    8 ≤ p.leaves ∧ 3 ≤ p.depth := by
  let af : Word 2 → ℝ := fun _ => 1 / Real.sqrt 2
  let bf : Word 2 → ℝ := fun _ => 1 / Real.sqrt 2
  let ag : Word 2 → ℝ := fun _ => 1
  let bg : Word 2 → ℝ := fun y => if wordDist (fun _ => true) y = 1 then 1 / Real.sqrt 2 else 0
  have hAfCard : (onesFinset (parity 2)).card = 2 := by decide
  have hBfCard : (zerosFinset (parity 2)).card = 2 := by decide
  have hGeq : onesFinset andTwo = {fun _ => true} := by decide
  have hH1 : (zerosFinset andTwo).filter (fun y => wordDist (fun _ => true) y = 1) =
      {fun i => i.val == 0, fun i => i.val == 1} := by decide
  have hNaf : ∑ u ∈ onesFinset (parity 2), af u ^ 2 = 1 := by
    dsimp only [af]
    rw [Finset.sum_const, nsmul_eq_mul, hAfCard, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hNbf : ∑ v ∈ zerosFinset (parity 2), bf v ^ 2 = 1 := by
    dsimp only [bf]
    rw [Finset.sum_const, nsmul_eq_mul, hBfCard, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hNag : ∑ x ∈ onesFinset andTwo, ag x ^ 2 = 1 := by
    simp [ag, hGeq]
  have hNbg : ∑ y ∈ zerosFinset andTwo, bg y ^ 2 = 1 := by
    have hsplit : ∑ y ∈ zerosFinset andTwo, bg y ^ 2 =
        ∑ y ∈ (zerosFinset andTwo).filter (fun y => wordDist (fun _ => true) y = 1),
          (1 / Real.sqrt 2) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => by dsimp [bg]; split_ifs <;> simp
    rw [hsplit, hH1]
    have hne : (fun i : Fin 2 => i.val == 0) ≠ (fun i : Fin 2 => i.val == 1) := by decide
    rw [Finset.sum_pair hne, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hGf : ∑ u ∈ onesFinset (parity 2), ∑ v ∈ zerosFinset (parity 2),
      af u * hammingOneKernel u v * bf v = 2 := by
    have hsum1 : ∑ u ∈ onesFinset (parity 2), ∑ v ∈ zerosFinset (parity 2), hammingOneKernel u v = 4 := by
      have hcard : (hammingOnePairs (onesFinset (parity 2)) (zerosFinset (parity 2))).card = 4 := by decide
      have hconv : (∑ u ∈ onesFinset (parity 2), ∑ v ∈ zerosFinset (parity 2), hammingOneKernel u v) =
          ((hammingOnePairs (onesFinset (parity 2)) (zerosFinset (parity 2))).card : ℝ) := by
        rw [← Finset.sum_product', Finset.card_eq_sum_ones, Nat.cast_sum, hammingOnePairs, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => by simp [hammingOneKernel]
      rw [hconv, hcard]; norm_num
    have hfact : ∑ u ∈ onesFinset (parity 2), ∑ v ∈ zerosFinset (parity 2),
        af u * hammingOneKernel u v * bf v =
        (1 / 2 : ℝ) * ∑ u ∈ onesFinset (parity 2), ∑ v ∈ zerosFinset (parity 2), hammingOneKernel u v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      dsimp [af, bf]
      rw [mul_right_comm, h2]
    rw [hfact, hsum1]; norm_num
  have hGg : ∑ x ∈ onesFinset andTwo, ∑ y ∈ zerosFinset andTwo,
      ag x * hammingOneKernel x y * bg y = Real.sqrt 2 := by
    rw [hGeq, Finset.sum_singleton]
    have hsplit : ∑ y ∈ zerosFinset andTwo, ag (fun _ => true) * hammingOneKernel (fun _ => true) y * bg y =
        ∑ y ∈ (zerosFinset andTwo).filter (fun y => wordDist (fun _ => true) y = 1),
          1 / Real.sqrt 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => by
        dsimp [ag, bg, hammingOneKernel]; split_ifs <;> simp
    rw [hsplit, hH1]
    have hne : (fun i : Fin 2 => i.val == 0) ≠ (fun i : Fin 2 => i.val == 1) := by decide
    rw [Finset.sum_pair hne]
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs]
    norm_num
  have hMgSpec : SpecBound (onesFinset andTwo) (zerosFinset andTwo) hammingOneKernel (Real.sqrt 2) := ⟨by
    intro u v hu _
    rw [hGeq, Finset.sum_singleton, Finset.sum_singleton]
    have hsplit : ∑ y ∈ zerosFinset andTwo, u (fun _ => true) * hammingOneKernel (fun _ => true) y * v y =
        u (fun _ => true) * ∑ y ∈ (zerosFinset andTwo).filter (fun y => wordDist (fun _ => true) y = 1), v y := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => by
        dsimp [hammingOneKernel]; split_ifs <;> ring
    rw [hsplit, hH1]
    have hne : (fun i : Fin 2 => i.val == 0) ≠ (fun i : Fin 2 => i.val == 1) := by decide
    rw [Finset.sum_pair hne]
    let y0 : Word 2 := fun i => i.val == 0
    let y1 : Word 2 := fun i => i.val == 1
    have hy0 : y0 ∈ zerosFinset andTwo := by decide
    have hy1 : y1 ∈ zerosFinset andTwo := by decide
    have hsub : {y0, y1} ⊆ zerosFinset andTwo := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hy0
      · rw [Finset.mem_singleton.mp hy']; exact hy1
    have hcs : v y0 + v y1 ≤ Real.sqrt 2 * Real.sqrt (v y0 ^ 2 + v y1 ^ 2) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (v y0 - v y1)])
    have hleSum : v y0 ^ 2 + v y1 ^ 2 ≤ ∑ y ∈ zerosFinset andTwo, v y ^ 2 := by
      have hpair : ∑ y ∈ ({y0, y1} : Finset (Word 2)), v y ^ 2 = v y0 ^ 2 + v y1 ^ 2 :=
        Finset.sum_pair hne
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    have hsqrtLe := Real.sqrt_le_sqrt hleSum
    have hu0 : 0 ≤ u (fun _ => true) := hu _ (by simp [hGeq])
    rw [Real.sqrt_sq hu0]
    calc
      u (fun _ => true) * (v y0 + v y1)
        ≤ u (fun _ => true) * (Real.sqrt 2 * Real.sqrt (v y0 ^ 2 + v y1 ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hu0
      _ ≤ u (fun _ => true) * (Real.sqrt 2 * Real.sqrt (∑ y ∈ zerosFinset andTwo, v y ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrtLe (Real.sqrt_nonneg 2)) hu0
      _ = Real.sqrt 2 * u (fun _ => true) * Real.sqrt (∑ y ∈ zerosFinset andTwo, v y ^ 2) := by ring⟩
  have hbound := compat_bilinear_compose_leaves_bound (parity 2) andTwo
    hammingOneKernel hammingOneKernel af bf ag bg
    (fun _ _ _ _ => by dsimp [hammingOneKernel]; split_ifs <;> norm_num)
    (fun _ _ _ _ => by dsimp [hammingOneKernel]; split_ifs <;> norm_num)
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun _ _ => by norm_num) (fun _ _ => by dsimp [bg]; split_ifs <;> positivity)
    hNaf hNbf hNag hNbg hGf hGg (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    zero_le_one zero_le_one hMgSpec
    (fun U _ V _ ⟨j, hj⟩ => specBound_hammingOne_mono U V j hj)
    (fun U _ V _ ⟨i, hi⟩ => specBound_hammingOne_mono U V i hi) p hp
  have h8 : (8 : ℝ) ≤ (p.leaves : ℝ) := by
    have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have hleaves : 8 ≤ p.leaves := by exact_mod_cast h8
  have hdepth : 3 ≤ p.depth := by
    by_contra hlt
    have h2 : p.depth ≤ 2 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have hpow := Nat.le_trans p.leaves_le_pow_depth (Nat.pow_le_pow_right (by decide : 0 < 2) h2)
    omega
  exact ⟨hleaves, hdepth⟩

def maj3 (x : Word 3) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

/-- Every vertex in the `MAJ_3` Hamming-1 bipartite graph has degree `≤ 2`, giving exact
`SpecBound (onesFinset maj3) (zerosFinset maj3) hammingOneKernel 2`. -/
theorem specBound_maj3_hammingOne :
    SpecBound (onesFinset maj3) (zerosFinset maj3) hammingOneKernel 2 := ⟨by
  have hdegX : ∀ x ∈ onesFinset maj3,
      ((zerosFinset maj3).filter fun y => wordDist x y = 1).card ≤ 2 := by decide
  have hdegY : ∀ y ∈ zerosFinset maj3,
      ((onesFinset maj3).filter fun x => wordDist x y = 1).card ≤ 2 := by decide
  intro u v _ _
  let sU := Real.sqrt (∑ x ∈ onesFinset maj3, u x ^ 2)
  let sV := Real.sqrt (∑ y ∈ zerosFinset maj3, v y ^ 2)
  by_cases hsU : sU = 0
  · have hzero : ∀ x ∈ onesFinset maj3, u x = 0 := by
      intro x hx
      have hsum0 : ∑ z ∈ onesFinset maj3, u z ^ 2 = 0 := by
        have hsq := Real.sq_sqrt (Finset.sum_nonneg (s := onesFinset maj3) fun z _ => sq_nonneg (u z))
        change sU ^ 2 = _ at hsq
        rw [hsU] at hsq; linarith
      have hsq0 : u x ^ 2 = 0 := le_antisymm
        ((Finset.single_le_sum (fun z _ => sq_nonneg (u z)) hx).trans_eq hsum0) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have h0 : ∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3, u x * hammingOneKernel x y * v y = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by simp [hzero x hx]
    rw [h0]
    positivity
  · by_cases hsV : sV = 0
    · have hzero : ∀ y ∈ zerosFinset maj3, v y = 0 := by
        intro y hy
        have hsum0 : ∑ z ∈ zerosFinset maj3, v z ^ 2 = 0 := by
          have hsq := Real.sq_sqrt (Finset.sum_nonneg (s := zerosFinset maj3) fun z _ => sq_nonneg (v z))
          change sV ^ 2 = _ at hsq
          rw [hsV] at hsq; linarith
        have hsq0 : v y ^ 2 = 0 := le_antisymm
          ((Finset.single_le_sum (fun z _ => sq_nonneg (v z)) hy).trans_eq hsum0) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      have h0 : ∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3, u x * hammingOneKernel x y * v y = 0 :=
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y hy => by simp [hzero y hy]
      rw [h0]
      positivity
    · have hsUpos : 0 < sU := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsU)
      have hsVpos : 0 < sV := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsV)
      have hpt : ∀ x ∈ onesFinset maj3, ∀ y ∈ zerosFinset maj3,
          u x * hammingOneKernel x y * v y ≤
            hammingOneKernel x y * ((sV / sU) * u x ^ 2 + (sU / sV) * v y ^ 2) / 2 := by
        intro x _ y _
        have hK0 : 0 ≤ hammingOneKernel x y := by dsimp [hammingOneKernel]; split_ifs <;> norm_num
        have hamgm : u x * v y ≤ ((sV / sU) * u x ^ 2 + (sU / sV) * v y ^ 2) / 2 := by
          have hsq : 0 ≤ (Real.sqrt (sV / sU) * u x - Real.sqrt (sU / sV) * v y) ^ 2 := sq_nonneg _
          have hr1 : Real.sqrt (sV / sU) ^ 2 = sV / sU := Real.sq_sqrt (div_nonneg hsVpos.le hsUpos.le)
          have hr2 : Real.sqrt (sU / sV) ^ 2 = sU / sV := Real.sq_sqrt (div_nonneg hsUpos.le hsVpos.le)
          have hrp : Real.sqrt (sV / sU) * Real.sqrt (sU / sV) = 1 := by
            rw [← Real.sqrt_mul (div_nonneg hsVpos.le hsUpos.le)]
            have h1 : (sV / sU) * (sU / sV) = 1 := by field_simp [hsUpos.ne', hsVpos.ne']
            rw [h1, Real.sqrt_one]
          have hexp : (Real.sqrt (sV / sU) * u x - Real.sqrt (sU / sV) * v y) ^ 2 =
              (sV / sU) * u x ^ 2 + (sU / sV) * v y ^ 2 - 2 * (u x * v y) := by
            linear_combination u x ^ 2 * hr1 + v y ^ 2 * hr2 - 2 * u x * v y * hrp
          linarith
        have hm := mul_le_mul_of_nonneg_left hamgm hK0
        linarith
      have hsumLe := Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpt x hx y hy
      have hsplit : ∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3,
          hammingOneKernel x y * ((sV / sU) * u x ^ 2 + (sU / sV) * v y ^ 2) / 2 =
          ((sV / sU) * ∑ x ∈ onesFinset maj3, u x ^ 2 *
            (((zerosFinset maj3).filter fun y => wordDist x y = 1).card : ℝ) +
           (sU / sV) * ∑ y ∈ zerosFinset maj3, v y ^ 2 *
            (((onesFinset maj3).filter fun x => wordDist x y = 1).card : ℝ)) / 2 := by
        have hA : ∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3,
            hammingOneKernel x y * ((sV / sU) * u x ^ 2) =
            (sV / sU) * ∑ x ∈ onesFinset maj3, u x ^ 2 *
              (((zerosFinset maj3).filter fun y => wordDist x y = 1).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_mul, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          have hK : ∑ y ∈ zerosFinset maj3, hammingOneKernel x y =
              ∑ y ∈ zerosFinset maj3, if wordDist x y = 1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun y _ => by simp [hammingOneKernel]
          rw [hK]; ring
        have hB : ∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3,
            hammingOneKernel x y * ((sU / sV) * v y ^ 2) =
            (sU / sV) * ∑ y ∈ zerosFinset maj3, v y ^ 2 *
              (((onesFinset maj3).filter fun x => wordDist x y = 1).card : ℝ) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          have hK : ∑ x ∈ onesFinset maj3, hammingOneKernel x y =
              ∑ x ∈ onesFinset maj3, if wordDist x y = 1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun x _ => by simp [hammingOneKernel]
          rw [hK]; ring
        have hdist : ∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3,
            hammingOneKernel x y * ((sV / sU) * u x ^ 2 + (sU / sV) * v y ^ 2) / 2 =
            (∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3,
              hammingOneKernel x y * ((sV / sU) * u x ^ 2) +
             ∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3,
              hammingOneKernel x y * ((sU / sV) * v y ^ 2)) / 2 := by
          simp_rw [← Finset.sum_div]
          rw [← Finset.sum_add_distrib]
          refine congrArg (· / 2) (Finset.sum_congr rfl fun x _ => ?_)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hdist, hA, hB]
      have hbA : ∑ x ∈ onesFinset maj3, u x ^ 2 *
          (((zerosFinset maj3).filter fun y => wordDist x y = 1).card : ℝ) ≤
          2 * ∑ x ∈ onesFinset maj3, u x ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        have hd : (((zerosFinset maj3).filter fun y => wordDist x y = 1).card : ℝ) ≤ 2 := by
          exact_mod_cast hdegX x hx
        nlinarith [sq_nonneg (u x)]
      have hbB : ∑ y ∈ zerosFinset maj3, v y ^ 2 *
          (((onesFinset maj3).filter fun x => wordDist x y = 1).card : ℝ) ≤
          2 * ∑ y ∈ zerosFinset maj3, v y ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y hy => ?_
        have hd : (((onesFinset maj3).filter fun x => wordDist x y = 1).card : ℝ) ≤ 2 := by
          exact_mod_cast hdegY y hy
        nlinarith [sq_nonneg (v y)]
      have hsUsq : ∑ x ∈ onesFinset maj3, u x ^ 2 = sU ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg (u x))).symm
      have hsVsq : ∑ y ∈ zerosFinset maj3, v y ^ 2 = sV ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg (v y))).symm
      have hnum : ((sV / sU) * (2 * sU ^ 2) + (sU / sV) * (2 * sV ^ 2)) / 2 = 2 * sU * sV := by
        field_simp [hsUpos.ne', hsVpos.ne']
        ring
      have hstep1 := mul_le_mul_of_nonneg_left hbA (div_nonneg hsVpos.le hsUpos.le)
      have hstep2 := mul_le_mul_of_nonneg_left hbB (div_nonneg hsUpos.le hsVpos.le)
      rw [hsUsq] at hstep1
      rw [hsVsq] at hstep2
      calc
        ∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3, u x * hammingOneKernel x y * v y
          ≤ ((sV / sU) * ∑ x ∈ onesFinset maj3, u x ^ 2 *
              (((zerosFinset maj3).filter fun y => wordDist x y = 1).card : ℝ) +
             (sU / sV) * ∑ y ∈ zerosFinset maj3, v y ^ 2 *
              (((onesFinset maj3).filter fun x => wordDist x y = 1).card : ℝ)) / 2 :=
            hsumLe.trans_eq hsplit
        _ ≤ ((sV / sU) * (2 * sU ^ 2) + (sU / sV) * (2 * sV ^ 2)) / 2 :=
            div_le_div_of_nonneg_right (add_le_add hstep1 hstep2) (by norm_num)
        _ = 2 * sU * sV := hnum⟩

/-- **Corollary P1-B (`xor2_maj3_sixteen_leaves`):**
Every deterministic protocol solving **STANDARD** `ComposedKW (parity 2) maj3` requires
at least **`16` leaves** and **`depth ≥ 4`** — dissolving CB4's `krw_cross_block_correlation_wall`
and strictly beating Theorem O1's `log₂(12) ≈ 3.585` static-DV ceiling! -/
theorem xor2_maj3_sixteen_leaves
    (p : RelProtocol (BlockWord 2 3) (BlockWord 2 3) (Fin 2 × Fin 3))
    (hp : SolvesRel (ComposedKW (parity 2) maj3) p) :
    16 ≤ p.leaves ∧ 4 ≤ p.depth := by
  let af : Word 2 → ℝ := fun _ => 1 / Real.sqrt 2
  let bf : Word 2 → ℝ := fun _ => 1 / Real.sqrt 2
  let Gcore : Finset (Word 3) := (onesFinset maj3).filter fun x => ∃ y ∈ zerosFinset maj3, wordDist x y = 1
  let Hcore : Finset (Word 3) := (zerosFinset maj3).filter fun y => ∃ x ∈ onesFinset maj3, wordDist x y = 1
  let ag : Word 3 → ℝ := fun x => if x ∈ Gcore then 1 / Real.sqrt 3 else 0
  let bg : Word 3 → ℝ := fun y => if y ∈ Hcore then 1 / Real.sqrt 3 else 0
  have hAfCard : (onesFinset (parity 2)).card = 2 := by decide
  have hBfCard : (zerosFinset (parity 2)).card = 2 := by decide
  have hGcoreCard : Gcore.card = 3 := by decide
  have hHcoreCard : Hcore.card = 3 := by decide
  have hGcoreSub : Gcore ⊆ onesFinset maj3 := Finset.filter_subset ..
  have hHcoreSub : Hcore ⊆ zerosFinset maj3 := Finset.filter_subset ..
  have hNaf : ∑ u ∈ onesFinset (parity 2), af u ^ 2 = 1 := by
    dsimp only [af]
    rw [Finset.sum_const, nsmul_eq_mul, hAfCard, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hNbf : ∑ v ∈ zerosFinset (parity 2), bf v ^ 2 = 1 := by
    dsimp only [bf]
    rw [Finset.sum_const, nsmul_eq_mul, hBfCard, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hNag : ∑ x ∈ onesFinset maj3, ag x ^ 2 = 1 := by
    have hrew : ∑ x ∈ onesFinset maj3, ag x ^ 2 = ∑ x ∈ Gcore, (1 / Real.sqrt 3) ^ 2 := by
      rw [← Finset.sum_subset hGcoreSub]
      · refine Finset.sum_congr rfl fun x hx => by simp [ag, hx]
      · intro x _ hx; simp [ag, hx]
    rw [hrew, Finset.sum_const, nsmul_eq_mul, hGcoreCard]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hNbg : ∑ y ∈ zerosFinset maj3, bg y ^ 2 = 1 := by
    have hrew : ∑ y ∈ zerosFinset maj3, bg y ^ 2 = ∑ y ∈ Hcore, (1 / Real.sqrt 3) ^ 2 := by
      rw [← Finset.sum_subset hHcoreSub]
      · refine Finset.sum_congr rfl fun y hy => by simp [bg, hy]
      · intro y _ hy; simp [bg, hy]
    rw [hrew, Finset.sum_const, nsmul_eq_mul, hHcoreCard]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hGf : ∑ u ∈ onesFinset (parity 2), ∑ v ∈ zerosFinset (parity 2),
      af u * hammingOneKernel u v * bf v = 2 := by
    have hsum1 : ∑ u ∈ onesFinset (parity 2), ∑ v ∈ zerosFinset (parity 2), hammingOneKernel u v = 4 := by
      have hcard : (hammingOnePairs (onesFinset (parity 2)) (zerosFinset (parity 2))).card = 4 := by decide
      have hconv : (∑ u ∈ onesFinset (parity 2), ∑ v ∈ zerosFinset (parity 2), hammingOneKernel u v) =
          ((hammingOnePairs (onesFinset (parity 2)) (zerosFinset (parity 2))).card : ℝ) := by
        rw [← Finset.sum_product', Finset.card_eq_sum_ones, Nat.cast_sum, hammingOnePairs, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => by simp [hammingOneKernel]
      rw [hconv, hcard]; norm_num
    have hfact : ∑ u ∈ onesFinset (parity 2), ∑ v ∈ zerosFinset (parity 2),
        af u * hammingOneKernel u v * bf v =
        (1 / 2 : ℝ) * ∑ u ∈ onesFinset (parity 2), ∑ v ∈ zerosFinset (parity 2), hammingOneKernel u v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      dsimp [af, bf]
      rw [mul_right_comm, h2]
    rw [hfact, hsum1]; norm_num
  have hGg : ∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3,
      ag x * hammingOneKernel x y * bg y = 2 := by
    have hcard : (hammingOnePairs (onesFinset maj3) (zerosFinset maj3)).card = 6 := by decide
    have hsum1 : ∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3, hammingOneKernel x y = 6 := by
      have hconv : (∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3, hammingOneKernel x y) =
          ((hammingOnePairs (onesFinset maj3) (zerosFinset maj3)).card : ℝ) := by
        rw [← Finset.sum_product', Finset.card_eq_sum_ones, Nat.cast_sum, hammingOnePairs, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => by simp [hammingOneKernel]
      rw [hconv, hcard]; norm_num
    have hfact : ∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3,
        ag x * hammingOneKernel x y * bg y =
        (1 / 3 : ℝ) * ∑ x ∈ onesFinset maj3, ∑ y ∈ zerosFinset maj3, hammingOneKernel x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      by_cases hd : wordDist x y = 1
      · have hxC : x ∈ Gcore := Finset.mem_filter.mpr ⟨hx, ⟨y, hy, hd⟩⟩
        have hyC : y ∈ Hcore := Finset.mem_filter.mpr ⟨hy, ⟨x, hx, hd⟩⟩
        have h3 : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / 3 : ℝ) := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
        simp only [ag, bg, hammingOneKernel, hxC, hyC, hd, ↓reduceIte]
        rw [mul_one, mul_one, h3]
      · simp [hammingOneKernel, hd]
    rw [hfact, hsum1]; norm_num
  have hbound := compat_bilinear_compose_leaves_bound (parity 2) maj3
    hammingOneKernel hammingOneKernel af bf ag bg
    (fun _ _ _ _ => by dsimp [hammingOneKernel]; split_ifs <;> norm_num)
    (fun _ _ _ _ => by dsimp [hammingOneKernel]; split_ifs <;> norm_num)
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun _ _ => by dsimp [ag]; split_ifs <;> positivity)
    (fun _ _ => by dsimp [bg]; split_ifs <;> positivity)
    hNaf hNbf hNag hNbg hGf hGg (by norm_num) (by norm_num)
    zero_le_one zero_le_one specBound_maj3_hammingOne
    (fun U _ V _ ⟨j, hj⟩ => specBound_hammingOne_mono U V j hj)
    (fun U _ V _ ⟨i, hi⟩ => specBound_hammingOne_mono U V i hi) p hp
  have h16 : (16 : ℝ) ≤ (p.leaves : ℝ) := by nlinarith
  have hleaves : 16 ≤ p.leaves := by exact_mod_cast h16
  have hdepth : 4 ≤ p.depth := by
    by_contra hlt
    have h3 : p.depth ≤ 3 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have hpow := Nat.le_trans p.leaves_le_pow_depth (Nat.pow_le_pow_right (by decide : 0 < 2) h3)
    omega
  exact ⟨hleaves, hdepth⟩

/-! ## 4. Theorem SC5: Relaxed Strong Composition `KW_f ⊛_B^{MI} KW_g` (KL-DPI / DV Decay) -/

/-- Donsker–Varadhan KL support density lower bound: if a simplex distribution `q` on `Z`
is supported inside `E ⊆ Z` and satisfies `klDiv Z q (uniform Z) ≤ B`, then
`Real.exp (-B) ≤ (E.card : ℝ) / (Z.card : ℝ)`. -/
theorem kl_support_density_lower_bound {U : Type*} [DecidableEq U]
    (Z E : Finset U) (q : U → ℝ) {B : ℝ}
    (hEZ : E ⊆ Z) (hZ : Z.Nonempty) (hq : IsSimplexDist Z q)
    (hsupp : ∀ u ∈ Z, u ∉ E → q u = 0)
    (hkl : ProbabilityCore.klDiv Z q (fun _ => (1 : ℝ) / (Z.card : ℝ)) ≤ B) :
    Real.exp (-B) ≤ (E.card : ℝ) / (Z.card : ℝ) := by
  have hZpos : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast hZ.card_pos
  have hEne : E.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ u ∈ Z, q u = 0 := Finset.sum_eq_zero fun u hu => hsupp u hu (by simp [hemp])
    linarith [hq.2]
  have hEpos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hEne.card_pos
  have hqE : ∑ u ∈ E, q u = 1 := by
    rw [← hq.2]
    exact Finset.sum_subset hEZ fun u hu hnot => hsupp u hu hnot
  have hklE : ProbabilityCore.klDiv E q (fun _ => (1 : ℝ) / (E.card : ℝ)) =
      ProbabilityCore.klDiv Z q (fun _ => (1 : ℝ) / (Z.card : ℝ)) +
      Real.log ((E.card : ℝ) / (Z.card : ℝ)) := by
    have hZeq : ProbabilityCore.klDiv Z q (fun _ => (1 : ℝ) / (Z.card : ℝ)) =
        ∑ u ∈ E, q u * (Real.log (q u) - Real.log (1 / (Z.card : ℝ))) := by
      unfold ProbabilityCore.klDiv
      exact (Finset.sum_subset hEZ fun u hu hnot => by simp [hsupp u hu hnot]).symm
    rw [hZeq]
    unfold ProbabilityCore.klDiv
    have hdiff : ∀ u ∈ E,
        q u * (Real.log (q u) - Real.log (1 / (E.card : ℝ))) =
        q u * (Real.log (q u) - Real.log (1 / (Z.card : ℝ))) +
        q u * Real.log ((E.card : ℝ) / (Z.card : ℝ)) := by
      intro u _
      rw [Real.log_div hEpos.ne' hZpos.ne', one_div, one_div, Real.log_inv, Real.log_inv]
      ring
    rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, ← Finset.sum_mul, hqE, one_mul]
  have hklNonneg : 0 ≤ ProbabilityCore.klDiv E q (fun _ => (1 : ℝ) / (E.card : ℝ)) :=
    ProbabilityCore.klDiv_nonneg E q (fun _ => (1 : ℝ) / (E.card : ℝ))
      (fun u hu => hq.1 u (hEZ hu)) hqE
      (fun _ _ => div_nonneg zero_le_one hEpos.le)
      (by simp; exact mul_inv_cancel₀ hEpos.ne')
      (fun _ _ h0 => absurd h0 (div_pos zero_lt_one hEpos).ne')
  have hlogBound : -B ≤ Real.log ((E.card : ℝ) / (Z.card : ℝ)) := by linarith
  have hexp := Real.exp_le_exp.mpr hlogBound
  rwa [Real.exp_log (div_pos hEpos hZpos)] at hexp

/-- **Theorem SC5 (Sharpened `e^{-B}` Relaxed Strong Composition Decay):**
If `p` solves `ComposedKW f g` AND for every outer Hamming-1 edge `(a, b)` differing at `j`
there is a subset `E ⊆ offFiber g a j ×ˢ offFiber g b j` of product density `≥ Real.exp (-B)`
on which `p` outputs block `j`, AND every protocol solving `kwRel g` has `κ ≤ kappaHalf g q`, then:
`Real.exp (-B) * |E_1(f)|^2 * κ^2 ≤ p.leaves * |f⁻¹(1)| * |f⁻¹(0)|`
(costing at most `1` depth bit per bit of side-block MI `B`, sharpening `e^{-2B}` to `e^{-B}`!). -/
theorem relaxed_strong_compose_mi_decay {m k : Nat}
    (f : Word m → Bool) (g : Word k → Bool)
    (hg1 : (onesFinset g).Nonempty) (hg0 : (zerosFinset g).Nonempty)
    {κ B : ℝ} (hκnonneg : 0 ≤ κ)
    (hκ : ∀ q : RelProtocol (Word k) (Word k) (Fin k), SolvesRel (kwRel g) q → κ ≤ kappaHalf g q)
    (p : RelProtocol (BlockWord m k) (BlockWord m k) (Fin m × Fin k))
    (hp : SolvesRel (ComposedKW f g) p)
    (hrelax : ∀ a ∈ onesFinset f, ∀ b ∈ zerosFinset f, ∀ j : Fin m, HammingOne a b j →
      ∃ E ⊆ offFiber g a j ×ˢ offFiber g b j,
        Real.exp (-B) * ((offFiber g a j ×ˢ offFiber g b j).card : ℝ) ≤ (E.card : ℝ) ∧
        ∀ w ∈ E, ∀ u ∈ sideFinset g (a j), ∀ v ∈ sideFinset g (b j),
          (p.run (updateBlock w.1 j u) (updateBlock w.2 j v)).1 = j) :
    Real.exp (-B) * ((hammingOnePairs (onesFinset f) (zerosFinset f)).card : ℝ) ^ 2 * κ ^ 2 ≤
      (p.leaves : ℝ) * ((onesFinset f).card : ℝ) * ((zerosFinset f).card : ℝ) := by
  let Af := onesFinset f
  let Bf := zerosFinset f
  let G := onesFinset g
  let H := zerosFinset g
  let Xdom : Finset (BlockWord m k) := Finset.univ.filter fun X => blockComposeFn f g X = true
  let Ydom : Finset (BlockWord m k) := Finset.univ.filter fun Y => blockComposeFn f g Y = false
  let L := relLeafPairs p Xdom Ydom
  have hGpos : (0 : ℝ) < (G.card : ℝ) := by exact_mod_cast hg1.card_pos
  have hHpos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast hg0.card_pos
  have hGHpos : (0 : ℝ) < (G.card : ℝ) * (H.card : ℝ) := mul_pos hGpos hHpos
  let α : (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)) → Word m → ℝ :=
    fun ℓ a => ((ℓ.1 ∩ fiberFinset g a).card : ℝ) / ((fiberFinset g a).card : ℝ)
  let β : (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)) → Word m → ℝ :=
    fun ℓ b => ((ℓ.2.1 ∩ fiberFinset g b).card : ℝ) / ((fiberFinset g b).card : ℝ)
  -- For every outer Hamming-1 edge (a, b) differing at j, restrict sum to leaves with b = flipBit ℓ.2.2.1 a!
  have hedge : ∀ z ∈ hammingOnePairs Af Bf,
      Real.sqrt (Real.exp (-B)) * κ ≤
        (L.map fun ℓ => if z.2 = flipBit ℓ.2.2.1 z.1
          then Real.sqrt (α ℓ z.1 * β ℓ z.2) else 0).sum := by
    intro ⟨a, b⟩ hz
    obtain ⟨haAf, hbBf, ⟨j, hj⟩⟩ := mem_hammingOnePairs.mp hz
    have hflip_iff : ∀ jℓ : Fin m, (b = flipBit jℓ a) ↔ jℓ = j := by
      intro jℓ
      constructor
      · intro hbf
        have hne : a jℓ ≠ b jℓ := by
          rw [hbf]; simp only [flipBit, ↓reduceIte]; cases a jℓ <;> decide
        exact unique_coord_of_hammingOne hj hne
      · intro heq; subst heq; exact eq_flipBit_of_hammingOne hj
    have hfa : f a = true := (Finset.mem_filter.mp haAf).2
    have hfb : f b = false := (Finset.mem_filter.mp hbBf).2
    obtain ⟨E, hEsub, hEdens, hEgood⟩ := hrelax a haAf b hbBf j hj
    let ZA := offFiber g a j
    let ZB := offFiber g b j
    have hFapos : 0 < (fiberFinset g a).card := fiberFinset_card_nonempty g a hg1 hg0
    have hFbpos : 0 < (fiberFinset g b).card := fiberFinset_card_nonempty g b hg1 hg0
    have hZApos : (0 : ℝ) < (ZA.card : ℝ) := by
      have hm := offFiber_card_mul_side g a j
      have : 0 < ZA.card := by
        by_contra h0
        have h0' : ZA.card = 0 := Nat.eq_zero_of_not_pos h0
        rw [h0', zero_mul] at hm; omega
      exact_mod_cast this
    have hZBpos : (0 : ℝ) < (ZB.card : ℝ) := by
      have hm := offFiber_card_mul_side g b j
      have : 0 < ZB.card := by
        by_contra h0
        have h0' : ZB.card = 0 := Nat.eq_zero_of_not_pos h0
        rw [h0', zero_mul] at hm; omega
      exact_mod_cast this
    have hZprodPos : (0 : ℝ) < ((ZA ×ˢ ZB).card : ℝ) := by
      rw [Finset.card_product, Nat.cast_mul]; exact mul_pos hZApos hZBpos
    have hEpos : (0 : ℝ) < (E.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZprodPos) hEdens
    have hSideProd : ((sideFinset g (a j)).card : ℝ) * ((sideFinset g (b j)).card : ℝ) =
        (G.card : ℝ) * (H.card : ℝ) := by
      cases haj : a j <;> cases hbj : b j
      · exact absurd (haj.trans hbj.symm) hj.1
      · simp [sideFinset, G, H, onesFinset, zerosFinset, mul_comm]
      · simp [sideFinset, G, H, onesFinset, zerosFinset]
      · exact absurd (haj.trans hbj.symm) hj.1
    have hslice : ∀ w ∈ E,
        κ ≤ (L.map fun ℓ =>
          if ℓ.2.2.1 = j then
            Real.sqrt ((((sideFinset g (a j)).filter fun u => updateBlock w.1 j u ∈ ℓ.1).card : ℝ) *
                       (((sideFinset g (b j)).filter fun v => updateBlock w.2 j v ∈ ℓ.2.1).card : ℝ) /
                       ((G.card : ℝ) * (H.card : ℝ)))
          else 0).sum := by
      intro ⟨zA, zB⟩ hw
      obtain ⟨hzA, hzB⟩ := Finset.mem_product.mp (hEsub hw)
      obtain ⟨hzAoff, _⟩ := (Finset.mem_filter.mp hzA).2
      obtain ⟨hzBoff, _⟩ := (Finset.mem_filter.mp hzB).2
      let qRaw : RelProtocol (Word k) (Word k) (Fin k) :=
        (p.mapInput (updateBlock zA j) (updateBlock zB j)).mapOutput Prod.snd
      have hEvalA : ∀ u ∈ sideFinset g (a j), evalBlocks g (updateBlock zA j u) = a := by
        intro u hu; funext r
        by_cases hr : r = j
        · subst hr; simp [evalBlocks, updateBlock, (Finset.mem_filter.mp hu).2]
        · simp [evalBlocks, updateBlock, hr, hzAoff r hr]
      have hEvalB : ∀ v ∈ sideFinset g (b j), evalBlocks g (updateBlock zB j v) = b := by
        intro v hv; funext r
        by_cases hr : r = j
        · subst hr; simp [evalBlocks, updateBlock, (Finset.mem_filter.mp hv).2]
        · simp [evalBlocks, updateBlock, hr, hzBoff r hr]
      have hMemX : ∀ u ∈ sideFinset g (a j), updateBlock zA j u ∈ Xdom := fun u hu => by
        simp [Xdom, blockComposeFn, hEvalA u hu, hfa]
      have hMemY : ∀ v ∈ sideFinset g (b j), updateBlock zB j v ∈ Ydom := fun v hv => by
        simp [Ydom, blockComposeFn, hEvalB v hv, hfb]
      have hOutDiff : ∀ u ∈ sideFinset g (a j), ∀ v ∈ sideFinset g (b j),
          u (qRaw.run u v) ≠ v (qRaw.run u v) := by
        intro u hu v hv
        have hval : (ComposedKW f g).valid (updateBlock zA j u) (updateBlock zB j v) :=
          ⟨by change f (evalBlocks g (updateBlock zA j u)) = true; rw [hEvalA u hu, hfa],
           by change f (evalBlocks g (updateBlock zB j v)) = false; rw [hEvalB v hv, hfb]⟩
        have hbit := hp (updateBlock zA j u) (updateBlock zB j v) hval
        have hout1 := hEgood (zA, zB) hw u hu v hv
        have hrun : qRaw.run u v = (p.run (updateBlock zA j u) (updateBlock zB j v)).2 := by
          simp [qRaw, RelProtocol.run_mapOutput, RelProtocol.run_mapInput]
        rw [hrun]
        change updateBlock zA j u _ _ ≠ updateBlock zB j v _ _ at hbit
        simpa [hout1, updateBlock] using hbit
      -- Leaves with ℓ.2.2.1 ≠ j have zero intersection on w = (zA, zB) ∈ E!
      have hleavesEq :
          ((relLeafPairs qRaw (sideFinset g (a j)) (sideFinset g (b j))).map fun ℓ =>
            Real.sqrt (((ℓ.1.card : ℝ) * (ℓ.2.1.card : ℝ)) / ((G.card : ℝ) * (H.card : ℝ)))).sum =
          (L.map fun ℓ =>
            if ℓ.2.2.1 = j then
              Real.sqrt ((((sideFinset g (a j)).filter fun u => updateBlock zA j u ∈ ℓ.1).card : ℝ) *
                         (((sideFinset g (b j)).filter fun v => updateBlock zB j v ∈ ℓ.2.1).card : ℝ) /
                         ((G.card : ℝ) * (H.card : ℝ)))
            else 0).sum := by
        simp only [qRaw, relLeafPairs_mapOutput_map,
          relLeafPairs_mapInput_map (updateBlock zA j) (updateBlock zB j) p
            (sideFinset g (a j)) (sideFinset g (b j)) Xdom Ydom hMemX hMemY,
          List.map_map]
        congr 1
        refine List.map_congr_left fun ℓ hℓ => ?_
        dsimp [Function.comp]
        by_cases hjℓ : ℓ.2.2.1 = j
        · simp [hjℓ]
        · rw [if_neg hjℓ]
          have h0 : ((sideFinset g (a j)).filter fun u => updateBlock zA j u ∈ ℓ.1).card = 0 ∨
                    ((sideFinset g (b j)).filter fun v => updateBlock zB j v ∈ ℓ.2.1).card = 0 := by
            by_contra hboth
            have hneA : ((sideFinset g (a j)).filter fun u => updateBlock zA j u ∈ ℓ.1).Nonempty :=
              Finset.card_pos.mp (Nat.pos_of_ne_zero fun h => hboth (Or.inl h))
            have hneB : ((sideFinset g (b j)).filter fun v => updateBlock zB j v ∈ ℓ.2.1).Nonempty :=
              Finset.card_pos.mp (Nat.pos_of_ne_zero fun h => hboth (Or.inr h))
            obtain ⟨u, hu⟩ := hneA
            obtain ⟨v, hv⟩ := hneB
            obtain ⟨huS, huℓ⟩ := Finset.mem_filter.mp hu
            obtain ⟨hvS, hvℓ⟩ := Finset.mem_filter.mp hv
            have hrun := (relLeafPairs_spec p Xdom Ydom hℓ).2.2 _ huℓ _ hvℓ
            have hg := hEgood (zA, zB) hw u huS v hvS
            rw [hrun] at hg
            exact hjℓ hg
          rcases h0 with hA0 | hB0
          · simp [hA0]
          · simp [hB0]
      rw [← hleavesEq]
      cases haj : a j <;> cases hbj : b j
      · exact absurd (haj.trans hbj.symm) hj.1
      · have hsol : SolvesRel (kwRel g) qRaw.swapSides := by
          intro x y ⟨hx, hy⟩
          rw [RelProtocol.run_swapSides]
          exact fun heq => hOutDiff y (by simp [sideFinset, haj, hy]) x (by simp [sideFinset, hbj, hx]) heq.symm
        have hbound := hκ qRaw.swapSides hsol
        rw [kappaHalf_eq_swap] at hbound
        simpa [sideFinset, onesFinset, zerosFinset, haj, hbj] using hbound
      · have hsol : SolvesRel (kwRel g) qRaw := fun x y ⟨hx, hy⟩ =>
          hOutDiff x (by simp [sideFinset, haj, hx]) y (by simp [sideFinset, hbj, hy])
        simpa [kappaHalf, sideFinset, onesFinset, zerosFinset, haj, hbj] using hκ qRaw hsol
      · exact absurd (haj.trans hbj.symm) hj.1
    -- Sum hslice over E, swap sums, apply Cauchy-Schwarz on E (|E| terms!) and enlarge sum from E to ZA × ZB!
    have hsumE : (E.card : ℝ) * κ ≤
        (L.map fun ℓ => if ℓ.2.2.1 = j then
          ∑ w ∈ E, Real.sqrt ((((sideFinset g (a j)).filter fun u => updateBlock w.1 j u ∈ ℓ.1).card : ℝ) *
                              (((sideFinset g (b j)).filter fun v => updateBlock w.2 j v ∈ ℓ.2.1).card : ℝ) /
                              ((G.card : ℝ) * (H.card : ℝ)))
          else 0).sum := by
      have h1 : (E.card : ℝ) * κ ≤
          ∑ w ∈ E, (L.map fun ℓ => if ℓ.2.2.1 = j then
            Real.sqrt ((((sideFinset g (a j)).filter fun u => updateBlock w.1 j u ∈ ℓ.1).card : ℝ) *
                       (((sideFinset g (b j)).filter fun v => updateBlock w.2 j v ∈ ℓ.2.1).card : ℝ) /
                       ((G.card : ℝ) * (H.card : ℝ)))
            else 0).sum := by
        calc (E.card : ℝ) * κ = ∑ _w ∈ E, κ := by simp
          _ ≤ _ := Finset.sum_le_sum hslice
      have hswap : ∀ (ls : List (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)))
          (gfn : _ → (BlockWord m k × BlockWord m k) → ℝ),
          (∑ w ∈ E, (ls.map fun ℓ => gfn ℓ w).sum) = (ls.map fun ℓ => ∑ w ∈ E, gfn ℓ w).sum := by
        intro ls gfn
        induction ls with
        | nil => simp
        | cons hd tl ih => simp [Finset.sum_add_distrib, ih]
      rw [hswap] at h1
      refine h1.trans_eq (congrArg List.sum (List.map_congr_left fun ℓ _ => ?_))
      by_cases hjℓ : ℓ.2.2.1 = j <;> simp [hjℓ]
    have hterm : ∀ ℓ ∈ L,
        (if ℓ.2.2.1 = j then
          ∑ w ∈ E, Real.sqrt ((((sideFinset g (a j)).filter fun u => updateBlock w.1 j u ∈ ℓ.1).card : ℝ) *
                              (((sideFinset g (b j)).filter fun v => updateBlock w.2 j v ∈ ℓ.2.1).card : ℝ) /
                              ((G.card : ℝ) * (H.card : ℝ)))
          else 0) ≤
        Real.sqrt ((E.card : ℝ) * ((ZA ×ˢ ZB).card : ℝ)) *
          (if ℓ.2.2.1 = j then Real.sqrt (α ℓ a * β ℓ b) else 0) := by
      intro ℓ _
      by_cases hjℓ : ℓ.2.2.1 = j
      · simp only [hjℓ, ↓reduceIte]
        have hcs := finset_sum_sqrt_le E
          (fun w => ((((sideFinset g (a j)).filter fun u => updateBlock w.1 j u ∈ ℓ.1).card : ℝ) *
                     (((sideFinset g (b j)).filter fun v => updateBlock w.2 j v ∈ ℓ.2.1).card : ℝ)) /
                    ((G.card : ℝ) * (H.card : ℝ)))
          (fun _ _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hGHpos.le)
        have hsubSum : (∑ w ∈ E,
            ((((sideFinset g (a j)).filter fun u => updateBlock w.1 j u ∈ ℓ.1).card : ℝ) *
             (((sideFinset g (b j)).filter fun v => updateBlock w.2 j v ∈ ℓ.2.1).card : ℝ)) /
            ((G.card : ℝ) * (H.card : ℝ))) ≤
            ((ZA ×ˢ ZB).card : ℝ) * (α ℓ a * β ℓ b) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hEsub fun _ _ _ =>
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hGHpos.le).trans_eq ?_
          rw [← Finset.sum_div, Finset.sum_product]
          have hfact : (∑ x ∈ ZA, ∑ y ∈ ZB,
              (((sideFinset g (a j)).filter fun u => updateBlock (x, y).1 j u ∈ ℓ.1).card : ℝ) *
              (((sideFinset g (b j)).filter fun v => updateBlock (x, y).2 j v ∈ ℓ.2.1).card : ℝ)) =
              (∑ x ∈ ZA, (((sideFinset g (a j)).filter fun u => updateBlock x j u ∈ ℓ.1).card : ℝ)) *
              (∑ y ∈ ZB, (((sideFinset g (b j)).filter fun v => updateBlock y j v ∈ ℓ.2.1).card : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [Finset.mul_sum]
          rw [hfact]
          have hsumA : (∑ zA ∈ ZA, (((sideFinset g (a j)).filter fun u => updateBlock zA j u ∈ ℓ.1).card : ℝ)) =
              ((ℓ.1 ∩ fiberFinset g a).card : ℝ) := by
            exact_mod_cast (card_inter_fiber_sum_offFiber g a j ℓ.1).symm
          have hsumB : (∑ zB ∈ ZB, (((sideFinset g (b j)).filter fun v => updateBlock zB j v ∈ ℓ.2.1).card : ℝ)) =
              ((ℓ.2.1 ∩ fiberFinset g b).card : ℝ) := by
            exact_mod_cast (card_inter_fiber_sum_offFiber g b j ℓ.2.1).symm
          rw [hsumA, hsumB]
          have hFa : ((fiberFinset g a).card : ℝ) = (ZA.card : ℝ) * ((sideFinset g (a j)).card : ℝ) := by
            exact_mod_cast offFiber_card_mul_side g a j
          have hFb : ((fiberFinset g b).card : ℝ) = (ZB.card : ℝ) * ((sideFinset g (b j)).card : ℝ) := by
            exact_mod_cast offFiber_card_mul_side g b j
          have hFa0 : ((fiberFinset g a).card : ℝ) ≠ 0 := by exact_mod_cast hFapos.ne'
          have hFb0 : ((fiberFinset g b).card : ℝ) ≠ 0 := by exact_mod_cast hFbpos.ne'
          simp only [α, β, Finset.card_product, Nat.cast_mul]
          rw [← hSideProd]
          have hSpos : ((sideFinset g (a j)).card : ℝ) * ((sideFinset g (b j)).card : ℝ) ≠ 0 := by
            rw [hSideProd]; exact hGHpos.ne'
          field_simp [hFa0, hFb0, hSpos]
          rw [div_eq_iff hSpos, hFa, hFb]
          ring
        refine hcs.trans ?_
        calc
          Real.sqrt ((E.card : ℝ) * _)
            ≤ Real.sqrt ((E.card : ℝ) * (((ZA ×ˢ ZB).card : ℝ) * (α ℓ a * β ℓ b))) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsubSum (Nat.cast_nonneg _))
          _ = Real.sqrt ((E.card : ℝ) * ((ZA ×ˢ ZB).card : ℝ)) * Real.sqrt (α ℓ a * β ℓ b) := by
              rw [← mul_assoc, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      · simp [hjℓ]
    have hfactor : ∀ (ls : List (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)))
        (c : ℝ) (fn : _ → ℝ), (ls.map fun ℓ => c * fn ℓ).sum = c * (ls.map fn).sum := by
      intro ls c fn
      induction ls with
      | nil => simp
      | cons hd tl ih => simp [ih, mul_add]
    have htot := hsumE.trans (List.sum_le_sum hterm)
    rw [hfactor] at htot
    have hEZpos : 0 < Real.sqrt ((E.card : ℝ) * ((ZA ×ˢ ZB).card : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos hEpos hZprodPos)
    have hratio : Real.sqrt (Real.exp (-B)) * Real.sqrt ((E.card : ℝ) * ((ZA ×ˢ ZB).card : ℝ)) ≤
        (E.card : ℝ) := by
      rw [← Real.sqrt_mul (Real.exp_pos _).le]
      apply Real.sqrt_le_iff.mpr
      exact ⟨Nat.cast_nonneg _, by nlinarith⟩
    have hmul : Real.sqrt ((E.card : ℝ) * ((ZA ×ˢ ZB).card : ℝ)) * (Real.sqrt (Real.exp (-B)) * κ) ≤
        Real.sqrt ((E.card : ℝ) * ((ZA ×ˢ ZB).card : ℝ)) *
          (L.map fun ℓ => if ℓ.2.2.1 = j then Real.sqrt (α ℓ a * β ℓ b) else 0).sum := by
      calc
        _ = (Real.sqrt (Real.exp (-B)) * Real.sqrt ((E.card : ℝ) * ((ZA ×ˢ ZB).card : ℝ))) * κ := by ring
        _ ≤ (E.card : ℝ) * κ := mul_le_mul_of_nonneg_right hratio hκnonneg
        _ ≤ _ := htot
    have hres := le_of_mul_le_mul_left hmul hEZpos
    refine hres.trans_eq (congrArg List.sum (List.map_congr_left fun ℓ _ => ?_))
    dsimp only
    by_cases h : ℓ.2.2.1 = j
    · simp [h, (hflip_iff ℓ.2.2.1).mpr h]
    · have hnf : ¬ b = flipBit ℓ.2.2.1 a := fun hf => h ((hflip_iff ℓ.2.2.1).mp hf)
      simp [h, hnf]
  -- Sum over all outer Hamming-1 edges, apply leaf matching + fiber conservation + Cauchy-Schwarz!
  let Atilde : (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)) → ℝ :=
    fun ℓ => ∑ a ∈ Af, α ℓ a
  let Btilde : (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)) → ℝ :=
    fun ℓ => ∑ b ∈ Bf, β ℓ b
  have hStep3 : ((hammingOnePairs Af Bf).card : ℝ) * (Real.sqrt (Real.exp (-B)) * κ) ≤
      (L.map fun ℓ => Real.sqrt (Atilde ℓ * Btilde ℓ)).sum := by
    have h1 : ((hammingOnePairs Af Bf).card : ℝ) * (Real.sqrt (Real.exp (-B)) * κ) ≤
        ∑ z ∈ hammingOnePairs Af Bf,
          (L.map fun ℓ => if z.2 = flipBit ℓ.2.2.1 z.1
            then Real.sqrt (α ℓ z.1 * β ℓ z.2) else 0).sum := by
      calc _ = ∑ _z ∈ hammingOnePairs Af Bf, (Real.sqrt (Real.exp (-B)) * κ) := by simp
        _ ≤ _ := Finset.sum_le_sum hedge
    have hswap : ∀ (ls : List (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k))),
        (∑ z ∈ hammingOnePairs Af Bf,
          (ls.map fun ℓ => if z.2 = flipBit ℓ.2.2.1 z.1
            then Real.sqrt (α ℓ z.1 * β ℓ z.2) else 0).sum) =
        (ls.map fun ℓ => ∑ z ∈ hammingOnePairs Af Bf,
          if z.2 = flipBit ℓ.2.2.1 z.1
            then Real.sqrt (α ℓ z.1 * β ℓ z.2) else 0).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons hd tl ih => simp [Finset.sum_add_distrib, ih]
    rw [hswap] at h1
    refine h1.trans (List.sum_le_sum fun ℓ _ => ?_)
    let jℓ := ℓ.2.2.1
    let activeA : Finset (Word m) := Af.filter fun a => flipBit jℓ a ∈ Bf
    let S := (hammingOnePairs Af Bf).filter fun z => z.2 = flipBit jℓ z.1
    have hleS : (∑ z ∈ hammingOnePairs Af Bf,
        if z.2 = flipBit jℓ z.1
          then Real.sqrt (α ℓ z.1 * β ℓ z.2) else 0) =
        ∑ z ∈ S, Real.sqrt (α ℓ z.1 * β ℓ z.2) :=
      (Finset.sum_filter (s := hammingOnePairs Af Bf) (p := fun z => z.2 = flipBit jℓ z.1)
        (f := fun z => Real.sqrt (α ℓ z.1 * β ℓ z.2))).symm
    have hbij : (∑ z ∈ S, Real.sqrt (α ℓ z.1 * β ℓ z.2)) =
        ∑ a ∈ activeA, Real.sqrt (α ℓ a) * Real.sqrt (β ℓ (flipBit jℓ a)) := by
      refine Finset.sum_nbij Prod.fst ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hz
        obtain ⟨hH, hbf⟩ := Finset.mem_filter.mp hz
        obtain ⟨ha, hb, _⟩ := mem_hammingOnePairs.mp hH
        exact Finset.mem_filter.mpr ⟨ha, hbf ▸ hb⟩
      · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        dsimp at heq
        exact Prod.ext heq (by rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2, heq])
      · intro a ha
        obtain ⟨haAf, hflipB⟩ := Finset.mem_filter.mp ha
        refine ⟨(a, flipBit jℓ a), Finset.mem_filter.mpr
          ⟨mem_hammingOnePairs.mpr ⟨haAf, hflipB, ?_⟩, rfl⟩, rfl⟩
        refine ⟨jℓ, ?_, fun r hr => by simp [flipBit, hr]⟩
        simp only [flipBit, ↓reduceIte]; cases a jℓ <;> decide
      · intro ⟨a, b⟩ hz
        have hbf : b = flipBit jℓ a := (Finset.mem_filter.mp hz).2
        dsimp
        rw [hbf, Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    refine (hleS.trans hbij).le.trans ?_
    apply Real.le_sqrt_of_sq_le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq activeA
      (fun a => Real.sqrt (α ℓ a)) (fun a => Real.sqrt (β ℓ (flipBit jℓ a)))
    have hsqA : ∑ a ∈ activeA, Real.sqrt (α ℓ a) ^ 2 ≤ Atilde ℓ := by
      have hrew : ∑ a ∈ activeA, Real.sqrt (α ℓ a) ^ 2 = ∑ a ∈ activeA, α ℓ a :=
        Finset.sum_congr rfl fun a _ => Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun a _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hsqB : ∑ a ∈ activeA, Real.sqrt (β ℓ (flipBit jℓ a)) ^ 2 ≤ Btilde ℓ := by
      have hrew : ∑ a ∈ activeA, Real.sqrt (β ℓ (flipBit jℓ a)) ^ 2 = ∑ a ∈ activeA, β ℓ (flipBit jℓ a) :=
        Finset.sum_congr rfl fun a _ => Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [hrew, (Finset.sum_image (fun x _ y _ h => flipBit_injective jℓ h)).symm]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun b _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      intro b hb; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb; exact (Finset.mem_filter.mp ha).2
    exact hcs.trans (mul_le_mul hsqA hsqB
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hStep5 : (L.map fun ℓ => Atilde ℓ * Btilde ℓ).sum = (Af.card : ℝ) * (Bf.card : ℝ) := by
    have hpair : ∀ a ∈ Af, ∀ b ∈ Bf, (L.map fun ℓ => α ℓ a * β ℓ b).sum = 1 := by
      intro a ha b hb
      have hFaSub : fiberFinset g a ⊆ Xdom := fun X hX => by
        have hev : evalBlocks g X = a := funext (Finset.mem_filter.mp hX).2
        simp [Xdom, blockComposeFn, hev, (Finset.mem_filter.mp ha).2]
      have hFbSub : fiberFinset g b ⊆ Ydom := fun Y hY => by
        have hev : evalBlocks g Y = b := funext (Finset.mem_filter.mp hY).2
        simp [Ydom, blockComposeFn, hev, (Finset.mem_filter.mp hb).2]
      have hcons := relLeafPairs_rect_conservation p Xdom Ydom
        (fiberFinset g a) (fiberFinset g b) hFaSub hFbSub
      have hFa0 : ((fiberFinset g a).card : ℝ) ≠ 0 := by
        exact_mod_cast (fiberFinset_card_nonempty g a hg1 hg0).ne'
      have hFb0 : ((fiberFinset g b).card : ℝ) ≠ 0 := by
        exact_mod_cast (fiberFinset_card_nonempty g b hg1 hg0).ne'
      have hmap : ∀ ℓ ∈ L, α ℓ a * β ℓ b =
          (((ℓ.1 ∩ fiberFinset g a).card : ℝ) * ((ℓ.2.1 ∩ fiberFinset g b).card : ℝ)) /
          (((fiberFinset g a).card : ℝ) * ((fiberFinset g b).card : ℝ)) := fun ℓ _ => by
        simp only [α, β]; ring
      rw [List.map_congr_left hmap]
      have hdivList : ∀ (ls : List (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)))
          (fn : _ → ℝ) (d : ℝ), (ls.map fun ℓ => fn ℓ / d).sum = (ls.map fn).sum / d := by
        intro ls fn d; induction ls with | nil => simp | cons hd tl ih => simp [ih, add_div]
      rw [hdivList, hcons]
      exact div_self (mul_ne_zero hFa0 hFb0)
    have hexpand : ∀ ℓ ∈ L, Atilde ℓ * Btilde ℓ = ∑ z ∈ Af ×ˢ Bf, α ℓ z.1 * β ℓ z.2 := fun ℓ _ => by
      simp only [Atilde, Btilde, Finset.sum_mul_sum, Finset.sum_product]
    rw [List.map_congr_left hexpand]
    have hswap : ∀ (ls : List (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k))),
        (ls.map fun ℓ => ∑ z ∈ Af ×ˢ Bf, α ℓ z.1 * β ℓ z.2).sum =
          ∑ z ∈ Af ×ˢ Bf, (ls.map fun ℓ => α ℓ z.1 * β ℓ z.2).sum := by
      intro ls; induction ls with | nil => simp | cons hd tl ih => simp [Finset.sum_add_distrib, ih]
    rw [hswap]
    have hones : ∑ z ∈ Af ×ˢ Bf, (L.map fun ℓ => α ℓ z.1 * β ℓ z.2).sum = ∑ _z ∈ Af ×ˢ Bf, (1 : ℝ) :=
      Finset.sum_congr rfl fun z hz => hpair z.1 (Finset.mem_product.mp hz).1 z.2 (Finset.mem_product.mp hz).2
    rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product, Nat.cast_mul]
  have hLnonneg : ∀ x ∈ L.map (fun ℓ => Atilde ℓ * Btilde ℓ), 0 ≤ x := by
    intro x hx; obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg
      (Finset.sum_nonneg fun a _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun b _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hcsL := list_sum_sqrt_le (L.map fun ℓ => Atilde ℓ * Btilde ℓ) hLnonneg
  rw [List.map_map, List.length_map, relLeafPairs_length, hStep5] at hcsL
  have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hκnonneg))
    hStep3 2
  have hfinal := hsq.trans (by simpa [Function.comp] using hcsL)
  have hLHS : (((hammingOnePairs Af Bf).card : ℝ) * (Real.sqrt (Real.exp (-B)) * κ)) ^ 2 =
      Real.exp (-B) * ((hammingOnePairs Af Bf).card : ℝ) ^ 2 * κ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos _).le]; ring
  linarith

end

end KRWComposition
