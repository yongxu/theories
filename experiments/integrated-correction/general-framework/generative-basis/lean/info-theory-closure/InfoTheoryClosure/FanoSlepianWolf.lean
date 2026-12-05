import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import FreeEnergyReals
import ProbabilityCore.FiniteProbKrylov
import InterfaceBits
import InfoTheoryClosure.ContextSideInfo

/-!
# Finite-Support Fano Inequality & Minimal Slepian–Wolf Boundary (`InfoTheoryClosure.FanoSlepianWolf`)

5 December 2026 (Row `FPC1`). Mathlib L2 module (standard axioms `[propext, Classical.choice, Quot.sound]`,
`0` `sorry`, `0` warnings, `0` `private`/`lemma`/`class`/unnamed `instance`, `0` market words) closing
the finite-support probabilistic information-theory layer and joining `InfoTheoryClosure.ContextSideInfo`,
`Becoming.InterfaceBits`, `FiniteProbKrylov`, and `Becoming.FreeEnergy.divergence` (definitionally
identical to `LR1`'s `ProbabilityCore.klDiv`):

1. **Bridge to `Becoming.InterfaceBits` (`Conf`, `IsIndepSet`, `IsColoring`, `chi`):**
   - `contextConfGraph`, `fiberIndep_iff_isColoring`, `fiberIndep_iff_fibers_isIndepSet`, and
     `sideInfoDecodable_implies_chi_le`.
2. **Finite-Support Shannon Entropy, Conditional Entropy, & Mutual Information (in nats, aligned with
   `FiniteProb.FinDist` and `Becoming.FreeEnergy.divergence`):**
   - `shannonEntropy`, `binaryEntropy`, `margFst`, `margSnd`, `condEntropy`, `mutualInfo`,
     `shannonEntropy_nonneg`, `shannonEntropy_le_log_card`, `mutualInfo_eq_sub_condEntropy`,
     `mutualInfo_nonneg`, `condEntropy_le_entropy`, `condEntropy_nonneg`, `entropy_subadditive`,
     `shannonEntropy_pushforward_le`, and `shannonEntropy_pushforward_eq_of_inj`.
3. **Finite-Support Fano Inequality (`fano_inequality`, `fano_inequality_bits`):**
   - Proved in one shot via `Becoming.FreeEnergy.divergence_nonneg` against the explicit joint
     reference law `fanoRefLaw`, handling all boundary regimes (`P_e = 0`, `P_e = 1`, zero-mass `y`).
4. **Minimal Slepian–Wolf Side-Information Compression Boundary:**
   - `slepian_wolf_chain_bound`, `slepian_wolf_converse_fano`, and
     `slepian_wolf_zero_error_rate_lower_bound`.
5. **Chinese Polysemic Character Witness & Rule-2 Context-Decoupling Wall:**
   - `chinese_polysemy_slepian_wolf_witness`: 4 meanings across 2 contexts coded in 2 polysemic
     symbols hits `log 2 = H(M | C) < H(M) = 2 * log 2` with `P_e = 0`.
   - `chinese_polysemy_sub_boundary_error_pos`: every 1-symbol code suffers strictly positive error.
   - `rule2_context_decoupling_breaks_polysemy_wall`: when context decouples (`M ⊥ C`), every
     2-symbol polysemic code suffers strictly positive error (`Rule 2` empirical-correspondence wall).
-/

namespace InfoTheoryClosure.FanoSlepianWolf

open scoped BigOperators
open Classical
open FiniteProb
open InfoTheoryClosure.ContextSideInfo

/-! ## 1. Bridge to `Becoming.InterfaceBits` (`Conf`, `IsIndepSet`, `IsColoring`, `chi`) -/

/-- Reflexive symmetric confusability graph induced by context compatibility `compat`, directly
inhabiting `Becoming.InterfaceBits.Conf M`. -/
def contextConfGraph {M C : Type*} (compat : M → C → Prop) : Becoming.InterfaceBits.Conf M :=
  Becoming.InterfaceBits.confOfRaw (ContextConfusable compat) (fun h => contextConfusable_symm h)

/-- `FiberIndep compat q` coincides identically with `Becoming.InterfaceBits.IsColoring` on
`contextConfGraph compat`. -/
theorem fiberIndep_iff_isColoring {M C : Type*} {k : ℕ} (compat : M → C → Prop) (q : M → Fin k) :
    FiberIndep compat q ↔ Becoming.InterfaceBits.IsColoring (contextConfGraph compat) q := by
  constructor
  · intro hInd m₁ m₂ hq hR
    cases hR with
    | inl hEq => exact hEq
    | inr hConf => exact hInd m₁ m₂ hq hConf
  · intro hCol m₁ m₂ hq hConf
    exact hCol m₁ m₂ hq (Or.inr hConf)

/-- `FiberIndep compat q` holds iff every symbol fiber `{m | q m = s}` is an independent set
(`Becoming.InterfaceBits.IsIndepSet`) in `contextConfGraph compat`. -/
theorem fiberIndep_iff_fibers_isIndepSet {M C Sym : Type*} [Fintype M]
    (compat : M → C → Prop) (q : M → Sym) :
    FiberIndep compat q ↔
      ∀ s : Sym, Becoming.InterfaceBits.IsIndepSet (contextConfGraph compat)
        (Finset.univ.filter fun m => q m = s) := by
  constructor
  · intro hInd s m₁ hm₁ m₂ hm₂ hR
    have hq : q m₁ = q m₂ := (Finset.mem_filter.mp hm₁).2.trans (Finset.mem_filter.mp hm₂).2.symm
    cases hR with
    | inl hEq => exact hEq
    | inr hConf => exact hInd m₁ m₂ hq hConf
  · intro hFib m₁ m₂ hq hConf
    exact hFib (q m₁) m₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ m₁, rfl⟩)
      m₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ m₂, hq.symm⟩) (Or.inr hConf)

/-- Any lossless context-assisted encoder `q : M → Fin k` upper-bounds the confusability chromatic
number `Becoming.InterfaceBits.chi (contextConfGraph compat) ≤ k`. -/
theorem sideInfoDecodable_implies_chi_le {M C : Type*} [Fintype M] {k : ℕ}
    (compat : M → C → Prop) (q : M → Fin k)
    (hDec : ∃ D : Fin k → C → M, ∀ m c, compat m c → D (q m) c = m) :
    Becoming.InterfaceBits.chi (contextConfGraph compat) ≤ k := by
  have hInd : FiberIndep compat q := sideInfoDecodableFn_implies_fiberIndep compat q hDec
  exact Nat.sInf_le ⟨q, (fiberIndep_iff_isColoring compat q).mp hInd⟩

/-! ## 2. Finite-Support Entropy, Conditional Entropy, & Mutual Information (Nats) -/

/-- Shannon entropy in nats over a finite support `S` (`0 * log 0 = 0` by Mathlib convention). -/
noncomputable def shannonEntropy {U : Type*} (S : Finset U) (p : U → ℝ) : ℝ :=
  - ∑ u ∈ S, p u * Real.log (p u)

/-- Binary Shannon entropy in nats: `h₂(e) = -(e log e + (1 - e) log (1 - e))`. -/
noncomputable def binaryEntropy (e : ℝ) : ℝ :=
  -(e * Real.log e + (1 - e) * Real.log (1 - e))

theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

/-- First marginal of a joint finite distribution `P : FinDist (M × Y)`. -/
noncomputable def margFst {M Y : Type*} [Fintype M] [Fintype Y] (P : FinDist (M × Y)) : FinDist M where
  w m := ∑ y : Y, P.w (m, y)
  nonneg m := Finset.sum_nonneg fun y _ => P.nonneg (m, y)
  sum_eq_one := by
    rw [← Fintype.sum_prod_type']
    exact P.sum_eq_one

/-- Second marginal of a joint finite distribution `P : FinDist (M × Y)`. -/
noncomputable def margSnd {M Y : Type*} [Fintype M] [Fintype Y] (P : FinDist (M × Y)) : FinDist Y where
  w y := ∑ m : M, P.w (m, y)
  nonneg y := Finset.sum_nonneg fun m _ => P.nonneg (m, y)
  sum_eq_one := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact P.sum_eq_one

/-- Conditional entropy `H(M | Y) := H(M, Y) - H(Y)` in nats. -/
noncomputable def condEntropy {M Y : Type*} [Fintype M] [Fintype Y] (P : FinDist (M × Y)) : ℝ :=
  shannonEntropy Finset.univ P.w - shannonEntropy Finset.univ (margSnd P).w

/-- Mutual information `I(M ; Y) := D_KL(P ‖ P_M ⊗ P_Y)` in nats, built directly on
`Becoming.FreeEnergy.divergence` (definitionally identical to `ProbabilityCore.klDiv`). -/
noncomputable def mutualInfo {M Y : Type*} [Fintype M] [Fintype Y] (P : FinDist (M × Y)) : ℝ :=
  Becoming.FreeEnergy.divergence Finset.univ P.w (fun p => (margFst P).w p.1 * (margSnd P).w p.2)

theorem shannonEntropy_nonneg {U : Type*} (S : Finset U) (p : U → ℝ)
    (hp : ∀ u ∈ S, 0 ≤ p u) (hsum : ∑ u ∈ S, p u = 1) :
    0 ≤ shannonEntropy S p := by
  unfold shannonEntropy
  have hLe : ∑ u ∈ S, p u * Real.log (p u) ≤ 0 := by
    refine Finset.sum_nonpos fun u hu => ?_
    rcases (hp u hu).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have hle1 : p u ≤ 1 := by
        calc p u ≤ ∑ v ∈ S, p v := Finset.single_le_sum hp hu
          _ = 1 := hsum
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hle1)
  linarith

theorem shannonEntropy_le_log_card {U : Type*} (S : Finset U) (p : U → ℝ)
    (hp : ∀ u ∈ S, 0 ≤ p u) (hsum : ∑ u ∈ S, p u = 1) :
    shannonEntropy S p ≤ Real.log (S.card : ℝ) := by
  have hNe : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, Finset.sum_empty] at hsum
    norm_num at hsum
  have hCardPos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hNe.card_pos
  let unif : U → ℝ := fun _ => 1 / (S.card : ℝ)
  have hUnifPos : ∀ u ∈ S, 0 < unif u := fun _ _ => one_div_pos.mpr hCardPos
  have hUnifSum : ∑ u ∈ S, unif u = 1 := by
    simp [unif, hCardPos.ne']
  have hDivNonneg : 0 ≤ Becoming.FreeEnergy.divergence S p unif :=
    Becoming.FreeEnergy.divergence_nonneg S p unif hp hsum
      (fun u hu => (hUnifPos u hu).le) hUnifSum
      (fun u hu h0 => absurd h0 (hUnifPos u hu).ne')
  have hDivEq : Becoming.FreeEnergy.divergence S p unif =
      -shannonEntropy S p + Real.log (S.card : ℝ) := by
    unfold Becoming.FreeEnergy.divergence ProbabilityCore.klDiv shannonEntropy
    have hTerm : ∀ u ∈ S, p u * (Real.log (p u) - Real.log (unif u)) =
        p u * Real.log (p u) + p u * Real.log (S.card : ℝ) := by
      intro u _
      simp only [unif, one_div, Real.log_inv]
      ring
    rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
    ring
  linarith

theorem weight_le_margFst {M Y : Type*} [Fintype M] [Fintype Y]
    (P : FinDist (M × Y)) (m : M) (y : Y) :
    P.w (m, y) ≤ (margFst P).w m :=
  Finset.single_le_sum (f := fun y' => P.w (m, y')) (fun y' _ => P.nonneg (m, y')) (Finset.mem_univ y)

theorem weight_le_margSnd {M Y : Type*} [Fintype M] [Fintype Y]
    (P : FinDist (M × Y)) (m : M) (y : Y) :
    P.w (m, y) ≤ (margSnd P).w y :=
  Finset.single_le_sum (f := fun m' => P.w (m', y)) (fun m' _ => P.nonneg (m', y)) (Finset.mem_univ m)

theorem condEntropy_nonneg {M Y : Type*} [Fintype M] [Fintype Y] (P : FinDist (M × Y)) :
    0 ≤ condEntropy P := by
  unfold condEntropy shannonEntropy
  have hSndSum : ∑ y : Y, (margSnd P).w y * Real.log ((margSnd P).w y) =
      ∑ p : M × Y, P.w p * Real.log ((margSnd P).w p.2) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
    rfl
  rw [hSndSum]
  have hLe : ∑ p : M × Y, P.w p * Real.log (P.w p) ≤
      ∑ p : M × Y, P.w p * Real.log ((margSnd P).w p.2) := by
    refine Finset.sum_le_sum fun p _ => ?_
    rcases (P.nonneg p).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hpos (weight_le_margSnd P p.1 p.2)) hpos.le
  linarith

/-- Exact identity `I(M ; Y) = H(M) - H(M | Y)`. -/
theorem mutualInfo_eq_sub_condEntropy {M Y : Type*} [Fintype M] [Fintype Y] (P : FinDist (M × Y)) :
    mutualInfo P = shannonEntropy Finset.univ (margFst P).w - condEntropy P := by
  unfold mutualInfo Becoming.FreeEnergy.divergence ProbabilityCore.klDiv condEntropy shannonEntropy
  have hTerm : ∀ p : M × Y,
      P.w p * (Real.log (P.w p) - Real.log ((margFst P).w p.1 * (margSnd P).w p.2)) =
        P.w p * Real.log (P.w p) - P.w p * Real.log ((margFst P).w p.1) -
          P.w p * Real.log ((margSnd P).w p.2) := by
    intro p
    rcases (P.nonneg p).eq_or_lt with h0 | hpos
    · rw [← h0]; ring
    · have h1 : 0 < (margFst P).w p.1 := lt_of_lt_of_le hpos (weight_le_margFst P p.1 p.2)
      have h2 : 0 < (margSnd P).w p.2 := lt_of_lt_of_le hpos (weight_le_margSnd P p.1 p.2)
      rw [Real.log_mul h1.ne' h2.ne']
      ring
  rw [Finset.sum_congr rfl (fun p _ => hTerm p), Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hFst : ∑ p : M × Y, P.w p * Real.log ((margFst P).w p.1) =
      ∑ m : M, (margFst P).w m * Real.log ((margFst P).w m) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
    rfl
  have hSnd : ∑ p : M × Y, P.w p * Real.log ((margSnd P).w p.2) =
      ∑ y : Y, (margSnd P).w y * Real.log ((margSnd P).w y) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
    rfl
  rw [hFst, hSnd]
  ring

/-- Nonnegativity of mutual information (`0 ≤ I(M ; Y)`), directly from `divergence_nonneg`. -/
theorem mutualInfo_nonneg {M Y : Type*} [Fintype M] [Fintype Y] (P : FinDist (M × Y)) :
    0 ≤ mutualInfo P := by
  unfold mutualInfo
  refine Becoming.FreeEnergy.divergence_nonneg Finset.univ P.w
    (fun p => (margFst P).w p.1 * (margSnd P).w p.2)
    (fun p _ => P.nonneg p) P.sum_eq_one
    (fun p _ => mul_nonneg ((margFst P).nonneg p.1) ((margSnd P).nonneg p.2)) ?_ ?_
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (margSnd P).sum_eq_one, mul_one]
    exact (margFst P).sum_eq_one
  · intro p _ hZero
    rcases mul_eq_zero.mp hZero with h1 | h2
    · exact le_antisymm (h1 ▸ weight_le_margFst P p.1 p.2) (P.nonneg p)
    · exact le_antisymm (h2 ▸ weight_le_margSnd P p.1 p.2) (P.nonneg p)

/-- Conditioning reduces entropy: `H(M | Y) ≤ H(M)`. -/
theorem condEntropy_le_entropy {M Y : Type*} [Fintype M] [Fintype Y] (P : FinDist (M × Y)) :
    condEntropy P ≤ shannonEntropy Finset.univ (margFst P).w := by
  have hI := mutualInfo_nonneg P
  rw [mutualInfo_eq_sub_condEntropy] at hI
  linarith

/-- Subadditivity of joint Shannon entropy: `H(M, Y) ≤ H(M) + H(Y)`. -/
theorem entropy_subadditive {M Y : Type*} [Fintype M] [Fintype Y] (P : FinDist (M × Y)) :
    shannonEntropy Finset.univ P.w ≤
      shannonEntropy Finset.univ (margFst P).w + shannonEntropy Finset.univ (margSnd P).w := by
  have h := condEntropy_le_entropy P
  unfold condEntropy at h
  linarith

/-- Deterministic functions do not increase Shannon entropy: `H(f(U)) ≤ H(U)`. -/
theorem shannonEntropy_pushforward_le {U Y : Type*} [Fintype U] [Fintype Y]
    (f : U → Y) (P : FinDist U) :
    shannonEntropy Finset.univ (pushforward f P).w ≤ shannonEntropy Finset.univ P.w := by
  unfold shannonEntropy
  have hPushSum : ∑ y : Y, (pushforward f P).w y * Real.log ((pushforward f P).w y) =
      ∑ u : U, P.w u * Real.log ((pushforward f P).w (f u)) := by
    have hFiber : ∀ y : Y, (pushforward f P).w y * Real.log ((pushforward f P).w y) =
        ∑ u : U, (if f u = y then P.w u * Real.log ((pushforward f P).w y) else 0) := by
      intro y
      show (∑ u : U, if f u = y then P.w u else 0) * Real.log ((pushforward f P).w y) = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun y _ => hFiber y), Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => by simp
  rw [hPushSum]
  have hLe : ∑ u : U, P.w u * Real.log (P.w u) ≤
      ∑ u : U, P.w u * Real.log ((pushforward f P).w (f u)) := by
    refine Finset.sum_le_sum fun u _ => ?_
    rcases (P.nonneg u).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hLePush : P.w u ≤ (pushforward f P).w (f u) := by
        show P.w u ≤ ∑ u' : U, if f u' = f u then P.w u' else 0
        have hSingle := Finset.single_le_sum
          (f := fun u' => if f u' = f u then P.w u' else 0)
          (fun u' _ => by dsimp only; split_ifs; exact P.nonneg u'; exact le_rfl)
          (Finset.mem_univ u)
        simpa using hSingle
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hLePush) hpos.le
  linarith

/-- Injective deterministic maps preserve Shannon entropy identically: `H(f(U)) = H(U)`. -/
theorem shannonEntropy_pushforward_eq_of_inj {U Y : Type*} [Fintype U] [Fintype Y]
    (f : U → Y) (hInj : Function.Injective f) (P : FinDist U) :
    shannonEntropy Finset.univ (pushforward f P).w = shannonEntropy Finset.univ P.w := by
  unfold shannonEntropy
  congr 1
  have hPushVal : ∀ u : U, (pushforward f P).w (f u) = P.w u := by
    intro u
    show (∑ u' : U, if f u' = f u then P.w u' else 0) = P.w u
    have hCong : ∀ u' : U, (if f u' = f u then P.w u' else 0) = (if u' = u then P.w u' else 0) :=
      fun u' => by
        by_cases h : u' = u
        · simp [h]
        · have hne : f u' ≠ f u := fun hf => h (hInj hf)
          simp [h, hne]
    simp_rw [hCong]
    simp
  have hPushSum : ∑ y : Y, (pushforward f P).w y * Real.log ((pushforward f P).w y) =
      ∑ u : U, P.w u * Real.log ((pushforward f P).w (f u)) := by
    have hFiber : ∀ y : Y, (pushforward f P).w y * Real.log ((pushforward f P).w y) =
        ∑ u : U, (if f u = y then P.w u * Real.log ((pushforward f P).w y) else 0) := by
      intro y
      show (∑ u : U, if f u = y then P.w u else 0) * Real.log ((pushforward f P).w y) = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun y _ => hFiber y), Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => by simp
  rw [hPushSum]
  refine Finset.sum_congr rfl fun u _ => by rw [hPushVal u]

/-! ## 3. Finite-Support Fano Inequality -/

/-- Decoding error probability `P_e = P(M ≠ dec(Y))` of a deterministic decoder `dec : Y → M`. -/
noncomputable def decodeErrorProb {M Y : Type*} [Fintype M] [Fintype Y]
    (P : FinDist (M × Y)) (dec : Y → M) : ℝ :=
  ∑ p : M × Y, if p.1 ≠ dec p.2 then P.w p else 0

theorem decodeCorrectProb_eq {M Y : Type*} [Fintype M] [Fintype Y]
    (P : FinDist (M × Y)) (dec : Y → M) :
    (∑ p : M × Y, if p.1 = dec p.2 then P.w p else 0) = 1 - decodeErrorProb P dec := by
  have hSplit : (∑ p : M × Y, if p.1 = dec p.2 then P.w p else 0) + decodeErrorProb P dec =
      ∑ p : M × Y, P.w p := by
    unfold decodeErrorProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by
      by_cases h : p.1 = dec p.2 <;> simp [h]
  rw [P.sum_eq_one] at hSplit
  linarith

theorem decodeErrorProb_bounds {M Y : Type*} [Fintype M] [Fintype Y]
    (P : FinDist (M × Y)) (dec : Y → M) :
    0 ≤ decodeErrorProb P dec ∧ decodeErrorProb P dec ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun p _ => by split_ifs; exact P.nonneg p; exact le_rfl
  · have hCorr : 0 ≤ ∑ p : M × Y, if p.1 = dec p.2 then P.w p else 0 :=
      Finset.sum_nonneg fun p _ => by split_ifs; exact P.nonneg p; exact le_rfl
    rw [decodeCorrectProb_eq] at hCorr
    linarith

/-- Reference joint distribution on `M × Y` realizing the Fano upper envelope: puts mass
`(1 - P_e) · P_Y(y)` on `(dec y, y)` and `(P_e / (|M| - 1)) · P_Y(y)` on each `(m ≠ dec y, y)`. -/
noncomputable def fanoRefLaw {M Y : Type*} [Fintype M] [Fintype Y]
    (P : FinDist (M × Y)) (dec : Y → M) (p : M × Y) : ℝ :=
  let pe := decodeErrorProb P dec
  if p.1 = dec p.2 then
    (1 - pe) * (margSnd P).w p.2
  else
    (pe / ((Fintype.card M : ℝ) - 1)) * (margSnd P).w p.2

/-- **Finite-Support Fano Inequality (`fano_inequality`):**
For any finite message space `M` with `2 ≤ |M|`, finite observation space `Y`, joint distribution
`P : FinDist (M × Y)`, and deterministic decoder `dec : Y → M`:
`H(M | Y) ≤ h₂(P_e) + P_e · log (|M| - 1)` (in nats). -/
theorem fano_inequality {M Y : Type*} [Fintype M] [Fintype Y]
    (hCard : 2 ≤ Fintype.card M) (P : FinDist (M × Y)) (dec : Y → M) :
    condEntropy P ≤
      binaryEntropy (decodeErrorProb P dec) +
        decodeErrorProb P dec * Real.log ((Fintype.card M : ℝ) - 1) := by
  set pe := decodeErrorProb P dec
  set Q := fanoRefLaw P dec
  have hPeB := decodeErrorProb_bounds P dec
  have hPe0 : 0 ≤ pe := hPeB.1
  have hPe1 : pe ≤ 1 := hPeB.2
  have hM1Pos : (0 : ℝ) < (Fintype.card M : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast hCard
    linarith
  have hQNonneg : ∀ p ∈ (Finset.univ : Finset (M × Y)), 0 ≤ Q p := by
    intro p _
    dsimp only [Q, fanoRefLaw]
    split_ifs
    · exact mul_nonneg (by linarith) ((margSnd P).nonneg p.2)
    · exact mul_nonneg (div_nonneg hPe0 hM1Pos.le) ((margSnd P).nonneg p.2)
  have hQSum : ∑ p : M × Y, Q p = 1 := by
    rw [Fintype.sum_prod_type_right]
    have hInner : ∀ y : Y, ∑ m : M, Q (m, y) = (margSnd P).w y := by
      intro y
      have hCardNe : ((Finset.univ.erase (dec y) : Finset M).card : ℝ) = (Fintype.card M : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ (dec y)), Finset.card_univ]
        have h1 : 1 ≤ Fintype.card M := by omega
        rw [Nat.cast_sub h1, Nat.cast_one]
      rw [← Finset.add_sum_erase Finset.univ (fun m => Q (m, y)) (Finset.mem_univ (dec y))]
      have hHit : Q (dec y, y) = (1 - pe) * (margSnd P).w y := by
        simp [Q, fanoRefLaw, pe]
      have hMiss : ∑ m ∈ Finset.univ.erase (dec y), Q (m, y) = pe * (margSnd P).w y := by
        have hConst : ∀ m ∈ Finset.univ.erase (dec y),
            Q (m, y) = (pe / ((Fintype.card M : ℝ) - 1)) * (margSnd P).w y := by
          intro m hm
          have hne : m ≠ dec y := (Finset.mem_erase.mp hm).1
          simp [Q, fanoRefLaw, pe, hne]
        rw [Finset.sum_congr rfl hConst, Finset.sum_const, nsmul_eq_mul, hCardNe]
        field_simp [hM1Pos.ne']
      rw [hHit, hMiss]
      ring
    rw [Finset.sum_congr rfl (fun y _ => hInner y)]
    exact (margSnd P).sum_eq_one
  have hSupp : ∀ p ∈ (Finset.univ : Finset (M × Y)), Q p = 0 → P.w p = 0 := by
    intro p _ hQ0
    dsimp only [Q, fanoRefLaw] at hQ0
    split_ifs at hQ0 with hEq
    · rcases mul_eq_zero.mp hQ0 with h1m | hpy
      · have hCorr0 : (∑ q : M × Y, if q.1 = dec q.2 then P.w q else 0) = 0 := by
          rw [decodeCorrectProb_eq]; exact h1m
        have hTerm0 : (if p.1 = dec p.2 then P.w p else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => by
            split_ifs; exact P.nonneg q; exact le_rfl)).mp hCorr0 p (Finset.mem_univ p)
        simpa [hEq] using hTerm0
      · exact le_antisymm (hpy ▸ weight_le_margSnd P p.1 p.2) (P.nonneg p)
    · rcases mul_eq_zero.mp hQ0 with hDiv | hpy
      · have hPeZero : pe = 0 := (div_eq_zero_iff.mp hDiv).resolve_right hM1Pos.ne'
        have hTerm0 : (if p.1 ≠ dec p.2 then P.w p else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => by
            split_ifs; exact P.nonneg q; exact le_rfl)).mp hPeZero p (Finset.mem_univ p)
        simpa [hEq] using hTerm0
      · exact le_antisymm (hpy ▸ weight_le_margSnd P p.1 p.2) (P.nonneg p)
  have hDivNonneg : 0 ≤ Becoming.FreeEnergy.divergence Finset.univ P.w Q :=
    Becoming.FreeEnergy.divergence_nonneg Finset.univ P.w Q
      (fun p _ => P.nonneg p) P.sum_eq_one hQNonneg hQSum hSupp
  have hLogQSum : ∑ p : M × Y, P.w p * Real.log (Q p) =
      -binaryEntropy pe - pe * Real.log ((Fintype.card M : ℝ) - 1) -
        shannonEntropy Finset.univ (margSnd P).w := by
    have hTerm : ∀ p : M × Y, P.w p * Real.log (Q p) =
        (if p.1 = dec p.2 then P.w p * Real.log (1 - pe) else P.w p * (Real.log pe - Real.log ((Fintype.card M : ℝ) - 1))) +
          P.w p * Real.log ((margSnd P).w p.2) := by
      intro p
      rcases (P.nonneg p).eq_or_lt with h0 | hpos
      · rw [← h0]; split_ifs <;> ring
      · have hQpos : 0 < Q p := lt_of_le_of_ne (hQNonneg p (Finset.mem_univ p))
          (fun h0 => absurd (hSupp p (Finset.mem_univ p) h0.symm) hpos.ne')
        have hPyPos : 0 < (margSnd P).w p.2 := lt_of_lt_of_le hpos (weight_le_margSnd P p.1 p.2)
        dsimp only [Q, fanoRefLaw] at hQpos ⊢
        split_ifs at hQpos ⊢ with hEq
        · have h1mPos : 0 < 1 - pe := by
            by_contra hNotPos
            have hLe : 1 - pe ≤ 0 := not_lt.mp hNotPos
            have hNonpos : (1 - pe) * (margSnd P).w p.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hLe hPyPos.le
            linarith
          rw [Real.log_mul h1mPos.ne' hPyPos.ne']
          ring
        · have hPePos : 0 < pe := by
            by_contra hNotPos
            have hLe : pe ≤ 0 := not_lt.mp hNotPos
            have hZero : pe = 0 := le_antisymm hLe hPe0
            change 0 < pe / ((Fintype.card M : ℝ) - 1) * (margSnd P).w p.2 at hQpos
            rw [hZero, zero_div, zero_mul] at hQpos
            exact lt_irrefl 0 hQpos
          rw [Real.log_mul (div_pos hPePos hM1Pos).ne' hPyPos.ne', Real.log_div hPePos.ne' hM1Pos.ne']
          ring
    rw [Finset.sum_congr rfl (fun p _ => hTerm p), Finset.sum_add_distrib]
    have hSplit1 : ∑ p : M × Y,
        (if p.1 = dec p.2 then P.w p * Real.log (1 - pe)
          else P.w p * (Real.log pe - Real.log ((Fintype.card M : ℝ) - 1))) =
        (1 - pe) * Real.log (1 - pe) + pe * (Real.log pe - Real.log ((Fintype.card M : ℝ) - 1)) := by
      have hDecomp : ∀ p : M × Y,
          (if p.1 = dec p.2 then P.w p * Real.log (1 - pe)
            else P.w p * (Real.log pe - Real.log ((Fintype.card M : ℝ) - 1))) =
          (if p.1 = dec p.2 then P.w p else 0) * Real.log (1 - pe) +
          (if p.1 ≠ dec p.2 then P.w p else 0) * (Real.log pe - Real.log ((Fintype.card M : ℝ) - 1)) := by
        intro p; by_cases h : p.1 = dec p.2 <;> simp [h]
      rw [Finset.sum_congr rfl (fun p _ => hDecomp p), Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, decodeCorrectProb_eq]
      rfl
    have hSnd : ∑ p : M × Y, P.w p * Real.log ((margSnd P).w p.2) =
        -shannonEntropy Finset.univ (margSnd P).w := by
      unfold shannonEntropy
      rw [Fintype.sum_prod_type_right]
      have hEq : ∑ y : Y, ∑ m : M, P.w (m, y) * Real.log ((margSnd P).w y) =
          ∑ y : Y, (margSnd P).w y * Real.log ((margSnd P).w y) :=
        Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul]; rfl
      rw [hEq, neg_neg]
    rw [hSplit1, hSnd]
    unfold binaryEntropy
    ring
  have hDivEq : Becoming.FreeEnergy.divergence Finset.univ P.w Q =
      -condEntropy P + binaryEntropy pe + pe * Real.log ((Fintype.card M : ℝ) - 1) := by
    unfold Becoming.FreeEnergy.divergence ProbabilityCore.klDiv
    have hSub : ∑ p : M × Y, P.w p * (Real.log (P.w p) - Real.log (Q p)) =
        (∑ p : M × Y, P.w p * Real.log (P.w p)) - ∑ p : M × Y, P.w p * Real.log (Q p) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hSub, hLogQSum]
    unfold condEntropy shannonEntropy
    ring
  linarith

/-- Bit-unit Fano inequality (dividing `fano_inequality` by `Real.log 2 > 0`). -/
theorem fano_inequality_bits {M Y : Type*} [Fintype M] [Fintype Y]
    (hCard : 2 ≤ Fintype.card M) (P : FinDist (M × Y)) (dec : Y → M) :
    condEntropy P / Real.log 2 ≤
      binaryEntropy (decodeErrorProb P dec) / Real.log 2 +
        decodeErrorProb P dec * Becoming.InterfaceBits.log2 ((Fintype.card M : ℝ) - 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := div_le_div_of_nonneg_right (fano_inequality hCard P dec) hl2.le
  rw [add_div, mul_div_assoc] at h
  exact h

/-- Zero decoding error forces zero conditional entropy `H(M | Y) = 0`. -/
theorem fano_zero_error_forces_condEntropy_zero {M Y : Type*} [Fintype M] [Fintype Y]
    (hCard : 2 ≤ Fintype.card M) (P : FinDist (M × Y)) (dec : Y → M)
    (hZero : decodeErrorProb P dec = 0) :
    condEntropy P = 0 := by
  have hUp := fano_inequality hCard P dec
  rw [hZero, binaryEntropy_zero, zero_mul, add_zero] at hUp
  exact le_antisymm hUp (condEntropy_nonneg P)

/-! ## 4. Minimal Slepian–Wolf Side-Information Compression Boundary -/

/-- Joint distribution of `(M, (q M, C))` produced by encoding `M` via `q : M → Sym` alongside
unmodified side information `C`. -/
noncomputable def encodeWithSideInfo {M C Sym : Type*} [Fintype M] [Fintype C] [Fintype Sym]
    (q : M → Sym) (P : FinDist (M × C)) : FinDist (M × (Sym × C)) :=
  pushforward (fun p : M × C => (p.1, (q p.1, p.2))) P

/-- **Slepian–Wolf Chain-Rule Entropy Bound (`slepian_wolf_chain_bound`):**
`H(M | C) ≤ H(M | q(M), C) + H(q(M))`. -/
theorem slepian_wolf_chain_bound {M C Sym : Type*} [Fintype M] [Fintype C] [Fintype Sym]
    (q : M → Sym) (P : FinDist (M × C)) :
    condEntropy P ≤
      condEntropy (encodeWithSideInfo q P) +
        shannonEntropy Finset.univ (pushforward (fun p : M × C => q p.1) P).w := by
  have hInj : Function.Injective (fun p : M × C => (p.1, (q p.1, p.2))) := fun p₁ p₂ h =>
    Prod.ext (congrArg (fun t : M × (Sym × C) => t.1) h) (congrArg (fun t : M × (Sym × C) => t.2.2) h)
  have hJointEq : shannonEntropy Finset.univ (encodeWithSideInfo q P).w =
      shannonEntropy Finset.univ P.w :=
    shannonEntropy_pushforward_eq_of_inj _ hInj P
  have hMargSndFst : margFst (margSnd (encodeWithSideInfo q P)) = pushforward (fun p : M × C => q p.1) P := by
    apply FinDist.ext
    intro s
    dsimp only [margFst, margSnd, encodeWithSideInfo, pushforward]
    rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    trans (∑ c : C, if q p.1 = s ∧ p.2 = c then P.w p else 0)
    · refine Finset.sum_congr rfl fun c _ => ?_
      trans (∑ m : M, if m = p.1 then (if q p.1 = s ∧ p.2 = c then P.w p else 0) else 0)
      · refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m = p.1
        · subst hm
          by_cases hsc : q p.1 = s ∧ p.2 = c
          · simp [hsc.1, hsc.2]
          · have hne : (p.1, (q p.1, p.2)) ≠ (p.1, (s, c)) := by
              intro heq
              exact hsc ⟨congrArg (fun t => t.2.1) heq, congrArg (fun t => t.2.2) heq⟩
            simp [hsc, hne]
        · have hne : (p.1, (q p.1, p.2)) ≠ (m, (s, c)) := fun heq => hm (congrArg Prod.fst heq).symm
          simp [hm, hne]
      · simp
    · by_cases hqs : q p.1 = s <;> simp [hqs]
  have hMargSndSnd : margSnd (margSnd (encodeWithSideInfo q P)) = margSnd P := by
    apply FinDist.ext
    intro c
    dsimp only [margSnd, encodeWithSideInfo, pushforward]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    trans (∑ p : M × C, if p = (m, c) then P.w p else 0)
    · refine Finset.sum_congr rfl fun p _ => ?_
      trans (∑ s : Sym, if s = q p.1 then (if p = (m, c) then P.w p else 0) else 0)
      · refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : s = q p.1
        · subst hs
          by_cases hp : p = (m, c)
          · subst hp; simp
          · have hne : (p.1, (q p.1, p.2)) ≠ (m, (q p.1, c)) := by
              intro heq
              exact hp (Prod.ext (congrArg (fun t : M × (Sym × C) => t.1) heq)
                (congrArg (fun t : M × (Sym × C) => t.2.2) heq))
            simp [hp, hne]
        · have hne : (p.1, (q p.1, p.2)) ≠ (m, (s, c)) := fun heq => hs (congrArg (fun t => t.2.1) heq).symm
          simp [hs, hne]
      · simp
    · simp
  have hSub := entropy_subadditive (margSnd (encodeWithSideInfo q P))
  rw [hMargSndFst, hMargSndSnd] at hSub
  unfold condEntropy
  rw [hJointEq]
  linarith

/-- **Minimal Slepian–Wolf Side-Information Compression Converse (`slepian_wolf_converse_fano`):**
Any finite-alphabet encoder `q : M → Sym` and side-info decoder `dec : Sym × C → M` satisfy
`H(M | C) ≤ log |Sym| + h₂(P_e) + P_e · log (|M| - 1)`. -/
theorem slepian_wolf_converse_fano {M C Sym : Type*} [Fintype M] [Fintype C] [Fintype Sym]
    (hCard : 2 ≤ Fintype.card M) (q : M → Sym) (P : FinDist (M × C)) (dec : Sym × C → M) :
    condEntropy P ≤
      Real.log (Fintype.card Sym : ℝ) +
        binaryEntropy (decodeErrorProb (encodeWithSideInfo q P) dec) +
        decodeErrorProb (encodeWithSideInfo q P) dec * Real.log ((Fintype.card M : ℝ) - 1) := by
  have hChain := slepian_wolf_chain_bound q P
  have hFano := fano_inequality hCard (encodeWithSideInfo q P) dec
  have hSymCard : shannonEntropy Finset.univ (pushforward (fun p : M × C => q p.1) P).w ≤
      Real.log (Fintype.card Sym : ℝ) := by
    simpa [Finset.card_univ] using shannonEntropy_le_log_card Finset.univ
      (pushforward (fun p : M × C => q p.1) P).w
      (fun s _ => (pushforward (fun p : M × C => q p.1) P).nonneg s)
      (pushforward (fun p : M × C => q p.1) P).sum_eq_one
  linarith

/-- **Zero-Error Slepian–Wolf Rate Floor (`slepian_wolf_zero_error_rate_lower_bound`):**
Whenever `q` and `dec` achieve zero error `P_e = 0`, the encoded symbol entropy satisfies
`H(M | C) ≤ H(q(M)) ≤ log |Sym|`. -/
theorem slepian_wolf_zero_error_rate_lower_bound {M C Sym : Type*}
    [Fintype M] [Fintype C] [Fintype Sym]
    (hCard : 2 ≤ Fintype.card M) (q : M → Sym) (P : FinDist (M × C)) (dec : Sym × C → M)
    (hZero : decodeErrorProb (encodeWithSideInfo q P) dec = 0) :
    condEntropy P ≤ shannonEntropy Finset.univ (pushforward (fun p : M × C => q p.1) P).w ∧
      shannonEntropy Finset.univ (pushforward (fun p : M × C => q p.1) P).w ≤
        Real.log (Fintype.card Sym : ℝ) := by
  have hChain := slepian_wolf_chain_bound q P
  have hCondZero := fano_zero_error_forces_condEntropy_zero hCard (encodeWithSideInfo q P) dec hZero
  have hSymCard : shannonEntropy Finset.univ (pushforward (fun p : M × C => q p.1) P).w ≤
      Real.log (Fintype.card Sym : ℝ) := by
    simpa [Finset.card_univ] using shannonEntropy_le_log_card Finset.univ
      (pushforward (fun p : M × C => q p.1) P).w
      (fun s _ => (pushforward (fun p : M × C => q p.1) P).nonneg s)
      (pushforward (fun p : M × C => q p.1) P).sum_eq_one
  exact ⟨by linarith, hSymCard⟩

/-! ## 5. Concrete Chinese Polysemic Character Witness & Rule-2 Context-Decoupling Wall -/

/-- Joint distribution modeling 4 meanings across 2 contexts (`(0,0), (1,0), (2,1), (3,1)` each with
probability `1/4`): 2 meanings per context, allowing 2 polysemic symbols to carry all 4 meanings. -/
noncomputable def polysemyDist : FinDist (Fin 4 × Fin 2) where
  w p := if p.1.val / 2 = p.2.val then (1 / 4 : ℝ) else 0
  nonneg p := by split_ifs <;> norm_num
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_four, Fin.sum_univ_two]
    norm_num

/-- Polysemic 2-symbol encoder merging meanings `{0, 2} ↦ 0` and `{1, 3} ↦ 1`. -/
def polysemyEncode (m : Fin 4) : Fin 2 :=
  ⟨m.val % 2, Nat.mod_lt m.val (by decide)⟩

/-- Context-assisted decoder recovering all 4 meanings from `(symbol, context)`. -/
def polysemyDecode (sc : Fin 2 × Fin 2) : Fin 4 :=
  ⟨sc.1.val + 2 * sc.2.val, by omega⟩

/-- **Chinese Polysemic Character Slepian–Wolf Witness (`chinese_polysemy_slepian_wolf_witness`):**
The 2-symbol polysemic code achieves exact `P_e = 0` at rate `log 2 = H(M | C)`, strictly below
the context-blind Shannon entropy `H(M) = 2 · log 2` (saving `I(M ; C) = log 2`, 1 exact bit). -/
theorem chinese_polysemy_slepian_wolf_witness :
    shannonEntropy Finset.univ (margFst polysemyDist).w = 2 * Real.log 2 ∧
    condEntropy polysemyDist = Real.log 2 ∧
    mutualInfo polysemyDist = Real.log 2 ∧
    decodeErrorProb (encodeWithSideInfo polysemyEncode polysemyDist) polysemyDecode = 0 ∧
    Real.log (Fintype.card (Fin 2) : ℝ) = condEntropy polysemyDist ∧
    condEntropy polysemyDist < shannonEntropy Finset.univ (margFst polysemyDist).w := by
  have hLog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hMargFst : ∀ m : Fin 4, (margFst polysemyDist).w m = (1 / 4 : ℝ) := by
    intro m
    fin_cases m <;> simp [margFst, polysemyDist, Fin.sum_univ_two]
  have hMargSnd : ∀ c : Fin 2, (margSnd polysemyDist).w c = (1 / 2 : ℝ) := by
    intro c
    fin_cases c <;> simp [margSnd, polysemyDist, Fin.sum_univ_four] <;> norm_num
  have hHM : shannonEntropy Finset.univ (margFst polysemyDist).w = 2 * Real.log 2 := by
    unfold shannonEntropy
    simp [hMargFst, hLog4]
  have hHC : shannonEntropy Finset.univ (margSnd polysemyDist).w = Real.log 2 := by
    unfold shannonEntropy
    simp [hMargSnd]
  have hHMC : shannonEntropy Finset.univ polysemyDist.w = 2 * Real.log 2 := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_four, Fin.sum_univ_two, polysemyDist, hLog4]
    ring
  have hCond : condEntropy polysemyDist = Real.log 2 := by
    unfold condEntropy
    rw [hHMC, hHC]
    ring
  have hMI : mutualInfo polysemyDist = Real.log 2 := by
    rw [mutualInfo_eq_sub_condEntropy, hHM, hCond]
    ring
  have hErr : decodeErrorProb (encodeWithSideInfo polysemyEncode polysemyDist) polysemyDecode = 0 := by
    unfold decodeErrorProb encodeWithSideInfo pushforward
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with hNe
    · dsimp only
      refine Finset.sum_eq_zero fun p _ => ?_
      split_ifs with hEq
      · by_cases hCompat : p.1.val / 2 = p.2.val
        · exfalso
          have hM : p.1 = t.1 := congrArg Prod.fst hEq
          have h2 : t.2 = (polysemyEncode p.1, p.2) := (congrArg Prod.snd hEq).symm
          apply hNe
          rw [← hM, h2]
          apply Fin.ext
          dsimp only [polysemyDecode, polysemyEncode]
          omega
        · simp [polysemyDist, hCompat]
      · rfl
    · rfl
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hHM, hCond, hMI, hErr, ?_, ?_⟩
  · simp [Fintype.card_fin, hCond]
  · linarith

/-- **Sub-Boundary Impossibility Wall (`chinese_polysemy_sub_boundary_error_pos`):**
Compressing `polysemyDist` below the Slepian–Wolf floor (`|Sym| = 1`, `log 1 = 0 < log 2 = H(M | C)`)
forces strictly positive decoding error `0 < P_e` for EVERY encoder `q` and decoder `dec`. -/
theorem chinese_polysemy_sub_boundary_error_pos
    (q : Fin 4 → Fin 1) (dec : Fin 1 × Fin 2 → Fin 4) :
    0 < decodeErrorProb (encodeWithSideInfo q polysemyDist) dec := by
  have hB := decodeErrorProb_bounds (encodeWithSideInfo q polysemyDist) dec
  rcases hB.1.eq_or_lt with hZero | hPos
  · exfalso
    have hConv := slepian_wolf_converse_fano (by decide : 2 ≤ Fintype.card (Fin 4)) q polysemyDist dec
    rw [← hZero, binaryEntropy_zero, zero_mul, add_zero, add_zero] at hConv
    have hCond := chinese_polysemy_slepian_wolf_witness.2.1
    rw [hCond, Fintype.card_fin] at hConv
    simp only [Nat.cast_one, Real.log_one] at hConv
    have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  · exact hPos

/-- Decoupled uniform distribution on `Fin 4 × Fin 2` (`1/8` on every pair): models context
mismatch / empirical decoupling where `C` carries zero information about `M`. -/
noncomputable def decoupledDist : FinDist (Fin 4 × Fin 2) where
  w _ := (1 / 8 : ℝ)
  nonneg _ := by norm_num
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp
    norm_num

/-- **Rule-2 Empirical-Correspondence Wall (`rule2_context_decoupling_breaks_polysemy_wall`):**
When side-information context decouples from messages (`decoupledDist`, `H(M | C) = 2 · log 2`),
EVERY 2-symbol polysemic code `q : Fin 4 → Fin 2` and decoder `dec : Fin 2 × Fin 2 → Fin 4` suffers
strictly positive decoding error `0 < P_e`. -/
theorem rule2_context_decoupling_breaks_polysemy_wall
    (q : Fin 4 → Fin 2) (dec : Fin 2 × Fin 2 → Fin 4) :
    0 < decodeErrorProb (encodeWithSideInfo q decoupledDist) dec := by
  have hLog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hMargSnd : ∀ c : Fin 2, (margSnd decoupledDist).w c = (1 / 2 : ℝ) := by
    intro c
    simp [margSnd, decoupledDist]
    norm_num
  have hCond : condEntropy decoupledDist = 2 * Real.log 2 := by
    unfold condEntropy shannonEntropy
    have hJoint : -∑ p : Fin 4 × Fin 2, decoupledDist.w p * Real.log (decoupledDist.w p) =
        3 * Real.log 2 := by
      rw [Fintype.sum_prod_type]
      simp [decoupledDist, hLog8]
      ring
    have hC : -∑ c : Fin 2, (margSnd decoupledDist).w c * Real.log ((margSnd decoupledDist).w c) =
        Real.log 2 := by
      simp [hMargSnd]
    linarith
  have hB := decodeErrorProb_bounds (encodeWithSideInfo q decoupledDist) dec
  rcases hB.1.eq_or_lt with hZero | hPos
  · exfalso
    have hConv := slepian_wolf_converse_fano (by decide : 2 ≤ Fintype.card (Fin 4)) q decoupledDist dec
    rw [← hZero, binaryEntropy_zero, zero_mul, add_zero, add_zero, hCond, Fintype.card_fin] at hConv
    simp only [Nat.cast_ofNat] at hConv
    have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  · exact hPos

end InfoTheoryClosure.FanoSlepianWolf
