import ObservationalChannels.ObservationalFidelity
import ConstructiveSynthesis.APSSelfGeneration
import ConstructiveSynthesis.WaldChernoffDetection
import CryptoClosure.ZeroKnowledgeAndThreshold
import CryptoClosure.ComputationalIndistinguishability
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-!
# Cryptography Closure Module 4 — General `(t, n)` Shamir Threshold, ZK `TV = 0`, `APS` & `WaldChernoff` Bridges (`CryptoClosure.ThresholdAndAPSBridge`)

`FPC3` Layer `L2` (Mathlib Std 3 axioms only: `Classical.choice`, `Quot.sound`, `propext`;
zero `UniversalKernel` imports).

Closes the quantitative bridges for Stratum 2 guardian-free alignment:
1. **Bijection-to-Zero-TV Transport (`pushforward_unifDist_eq_of_bij`):**
   Lifts any exact randomness bijection to exact `pushforward` equality and `tvDist = 0`, immediately
   giving `zk_bijective_sim_tv_zero` (exact distributional Zero-Knowledge `TV = 0` for any
   `ZKBijectiveSim` system, instantiated on `paritySigmaZK`).
2. **General `(t, n)`-Threshold Shamir Secret Sharing over ANY Finite Field `F`:**
   - `shamirPoly`, `shamirShare`;
   - `shamir_lagrange_reconstruct`: ANY `Q : Finset (Fin n)` with `t ≤ Q.card` reconstructs `s`
     exactly via `Lagrange.interpolate` evaluated at `0`;
   - `shamir_lt_t_privacy_tv_zero`: ANY coalition `C : Finset (Fin n)` with `C.card < t` sees
     identically distributed shares across all secrets `s₁, s₂` (`tvDist = 0` via the vanishing
     polynomial shift `Δ(X) = (s₂ - s₁) * ∏ i ∈ C, (1 - (α i)⁻¹ * X)`).
3. **Guardian-Free `APS` Bridge & Collusion Collapse Wall:**
   - `threshold_witness_preserves_aps_self_generation`: on `ConstructiveSynthesis.APS.GuardedCommons3Spec`
     with `(2, 3)` threshold verification, no single guardian (`C.card = 1 < 2`) learns anything
     about the verification secret (`tvDist = 0`), any `2` of `3` witnesses reconstruct it, and
     cooperation `(1, 1, 1)` persists in `SelfGenSet (gc3Game P) 2` with an extracted 2-coalition PPE;
   - `threshold_collusion_destroys_aps_cooperation`: conversely, once a `≥ t` coalition reconstructs
     the secret and degrades monitoring so `δ * (1 - γ) < (1 - δ) * g` (or forges a constant public
     signal `γ = 1`), full cooperation becomes impossible across every PPE (`v 0 + v 1 < 2`).
4. **`WaldChernoff` Bounded-Observer Steganographic Blindness Bridge:**
   - `budget_blind_projection_wald_chernoff_wall`: any `< n`-coordinate bounded observation map `q`
     on `parityDist n hn` collapses the pushforward distributions identically (`tvDist = 0`,
     `maxActionKL = 0`), forcing `α_T + β_T = 1` for EVERY sequential test at EVERY horizon `T` via
     `ConstructiveSynthesis.WaldChernoff.zero_maxActionKL_forces_blindness` despite underlying `tvDist = 1`.
-/

namespace CryptoClosure

open scoped BigOperators
open Classical
open ObservationalFidelity
open Polynomial

/-! ## Section 1: Uniform Bijection Transport & Exact `TV = 0` Zero-Knowledge -/

/-- If `f` and `g` agree up to an explicit bijection `(fwd, inv)` on a nonempty finite randomness
space `R`, their pushforwards under `unifDist R` coincide identically (`tvDist = 0`). -/
theorem pushforward_unifDist_eq_of_bij {R Y : Type*} [Fintype R] [Nonempty R] [Fintype Y]
    (f g : R → Y) (fwd inv : R → R)
    (hInvL : ∀ r, inv (fwd r) = r) (hInvR : ∀ r, fwd (inv r) = r)
    (hEq : ∀ r, f r = g (fwd r)) :
    pushforward f (unifDist R) = pushforward g (unifDist R) ∧
    tvDist (pushforward f (unifDist R)) (pushforward g (unifDist R)) = 0 := by
  have hDist : pushforward f (unifDist R) = pushforward g (unifDist R) := by
    apply FinDist.ext
    intro y
    unfold pushforward FiniteProb.pushforward unifDist
    dsimp only
    refine Finset.sum_bij (fun r _ => fwd r) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ hF
      have := congrArg inv hF
      rwa [hInvL, hInvL] at this
    · intro z _; exact ⟨inv z, Finset.mem_univ _, hInvR z⟩
    · intro r _
      rw [hEq r]
  exact ⟨hDist, by rw [hDist, tvDist_self]⟩

/-- **Exact Distributional Zero-Knowledge (`zk_bijective_sim_tv_zero`):**
Every `ZKBijectiveSim` protocol over finite nonempty `Rand` induces exact `tvDist = 0` between
honest transcripts and witness-free simulated transcripts (and hence `CompIndist Set.univ 0`). -/
theorem zk_bijective_sim_tv_zero {Stmt Wit Rand Chal Comm Resp : Type}
    [Fintype Rand] [Nonempty Rand] [Fintype Comm] [Fintype Resp]
    {Z : SigmaZK Stmt Wit Rand Chal Comm Resp} (hZK : ZKBijectiveSim Z)
    {x : Stmt} {w : Wit} (c : Chal) (hRel : Z.Rel x w) :
    pushforward (fun r => Z.honestTrans x w r c) (unifDist Rand) =
      pushforward (fun z => Z.sim x c z) (unifDist Rand) ∧
    tvDist (pushforward (fun r => Z.honestTrans x w r c) (unifDist Rand))
           (pushforward (fun z => Z.sim x c z) (unifDist Rand)) = 0 ∧
    CompIndist Set.univ 0
      (pushforward (fun r => Z.honestTrans x w r c) (unifDist Rand))
      (pushforward (fun z => Z.sim x c z) (unifDist Rand)) := by
  obtain ⟨fwd, inv, hL, hR, hEq⟩ := hZK x w c hRel
  have ⟨hDist, hTV⟩ := pushforward_unifDist_eq_of_bij
    (fun r => Z.honestTrans x w r c) (fun z => Z.sim x c z) fwd inv hL hR hEq
  exact ⟨hDist, hTV, (unbounded_compIndist_iff_tvDist_le 0 _ _).mpr (le_of_eq hTV)⟩

/-- Concrete `TV = 0` instantiation on `paritySigmaZK`: both valid witnesses `(false, false)` and
`(true, true)` for `(false, false)` produce transcript distributions with exact `tvDist = 0`
against the witness-free simulator and against each other. -/
theorem paritySigmaZK_tv_zero_witness (c : Bool) :
    tvDist (pushforward (fun r => paritySigmaZK.honestTrans (false, false) (false, false) r c)
              (unifDist (Bool × Bool)))
           (pushforward (fun z => paritySigmaZK.sim (false, false) c z)
              (unifDist (Bool × Bool))) = 0 ∧
    tvDist (pushforward (fun r => paritySigmaZK.honestTrans (false, false) (false, false) r c)
              (unifDist (Bool × Bool)))
           (pushforward (fun r => paritySigmaZK.honestTrans (false, false) (true, true) r c)
              (unifDist (Bool × Bool))) = 0 := by
  have h1 := zk_bijective_sim_tv_zero paritySigmaZK_bijective_sim (x := (false, false))
    (w := (false, false)) c rfl
  have h2 := zk_bijective_sim_tv_zero paritySigmaZK_bijective_sim (x := (false, false))
    (w := (true, true)) c rfl
  refine ⟨h1.2.1, ?_⟩
  rw [h1.1, h2.1, tvDist_self]

/-! ## Section 2: General `(t, n)`-Threshold Shamir Secret Sharing over Any Finite Field `F` -/

/-- Shamir secret-sharing polynomial `P(X) = s + ∑_{k=0}^{t-2} coeffs(k) * X^{k+1}` of degree `< t`. -/
noncomputable def shamirPoly {F : Type*} [Field F] {t : ℕ}
    (s : F) (coeffs : Fin (t - 1) → F) : Polynomial F :=
  C s + ∑ k : Fin (t - 1), C (coeffs k) * X ^ (k.val + 1)

/-- Shamir share delivered to witness `i : Fin n` at evaluation point `α i`. -/
noncomputable def shamirShare {F : Type*} [Field F] {n t : ℕ}
    (α : Fin n → F) (s : F) (coeffs : Fin (t - 1) → F) (i : Fin n) : F :=
  (shamirPoly s coeffs).eval (α i)

theorem shamirPoly_eval_zero {F : Type*} [Field F] {t : ℕ}
    (s : F) (coeffs : Fin (t - 1) → F) :
    (shamirPoly s coeffs).eval 0 = s := by
  unfold shamirPoly
  simp [eval_finsetSum]

theorem shamirPoly_coeff_zero {F : Type*} [Field F] {t : ℕ}
    (s : F) (coeffs : Fin (t - 1) → F) :
    (shamirPoly s coeffs).coeff 0 = s := by
  rw [coeff_zero_eq_eval_zero]
  exact shamirPoly_eval_zero s coeffs

theorem shamirPoly_coeff_succ {F : Type*} [Field F] {t : ℕ}
    (s : F) (coeffs : Fin (t - 1) → F) (m : ℕ) :
    (shamirPoly s coeffs).coeff (m + 1) =
      if h : m < t - 1 then coeffs ⟨m, h⟩ else 0 := by
  unfold shamirPoly
  rw [coeff_add, coeff_C, if_neg (Nat.succ_ne_zero m), zero_add, finsetSum_coeff]
  have hTerm : ∀ k : Fin (t - 1),
      (C (coeffs k) * X ^ (k.val + 1)).coeff (m + 1) =
      if k.val = m then coeffs k else 0 := by
    intro k
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hkm : k.val = m
    · rw [if_pos (congrArg Nat.succ hkm.symm), if_pos hkm, mul_one]
    · have hne : m + 1 ≠ k.val + 1 := fun h => hkm (Nat.succ.inj h).symm
      rw [if_neg hne, if_neg hkm, mul_zero]
  simp_rw [hTerm]
  by_cases hm : m < t - 1
  · rw [dif_pos hm]
    let target : Fin (t - 1) := ⟨m, hm⟩
    have hEq : (∑ k : Fin (t - 1), if k.val = m then coeffs k else 0) =
        ∑ k : Fin (t - 1), if k = target then coeffs k else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = target
      · subst hk; simp [target]
      · have hval : k.val ≠ m := fun h => hk (Fin.ext h)
        simp [hk, hval]
    rw [hEq, Finset.sum_ite_eq' Finset.univ target]
    simp [target]
  · rw [dif_neg hm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : k.val ≠ m := fun h => hm (h ▸ k.isLt)
    simp [hne]

theorem shamirPoly_degree_lt {F : Type*} [Field F] {t : ℕ} (ht : 1 ≤ t)
    (s : F) (coeffs : Fin (t - 1) → F) :
    (shamirPoly s coeffs).degree < t := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  cases m with
  | zero => omega
  | succ k =>
    rw [shamirPoly_coeff_succ]
    have hNotLt : ¬ k < t - 1 := by omega
    rw [dif_neg hNotLt]

/-- **General `(t, n)` Shamir Lagrange Reconstruction (`shamir_lagrange_reconstruct`):**
Over ANY field `F`, for ANY injective evaluation points `α : Fin n → F` and ANY qualified
witness subset `Q : Finset (Fin n)` with `t ≤ Q.card` (`1 ≤ t`), there exists a `t`-subset
`Q' ⊆ Q` whose Lagrange interpolation recovers `s` identically at `0`. -/
theorem shamir_lagrange_reconstruct {F : Type*} [Field F] {n t : ℕ} (ht : 1 ≤ t)
    (α : Fin n → F) (hInj : Function.Injective α)
    (Q : Finset (Fin n)) (hGe : t ≤ Q.card) :
    ∃ Q' : Finset (Fin n), Q' ⊆ Q ∧ Q'.card = t ∧
      ∀ (s : F) (coeffs : Fin (t - 1) → F),
        (Lagrange.interpolate Q' α (shamirShare α s coeffs)).eval 0 = s := by
  obtain ⟨Q', hSub, hCard⟩ := Finset.exists_subset_card_eq hGe
  refine ⟨Q', hSub, hCard, fun s coeffs => ?_⟩
  have hDeg : (shamirPoly s coeffs).degree < Q'.card := by
    rw [hCard]
    exact shamirPoly_degree_lt ht s coeffs
  have hInterp : Lagrange.interpolate Q' α (shamirShare α s coeffs) = shamirPoly s coeffs :=
    (Lagrange.eq_interpolate (hInj.injOn) hDeg).symm
  rw [hInterp, shamirPoly_eval_zero]

/-- Vanishing shift polynomial `Δ(X) = (s₂ - s₁) * ∏ i ∈ coal, (1 - (α i)⁻¹ * X)`. -/
noncomputable def shamirShiftPoly {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (coal : Finset (Fin n)) (s₁ s₂ : F) : Polynomial F :=
  Polynomial.C (s₂ - s₁) * ∏ i ∈ coal, (1 - Polynomial.C (α i)⁻¹ * X)

theorem shamirShiftPoly_eval_zero {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (coal : Finset (Fin n)) (s₁ s₂ : F) :
    (shamirShiftPoly α coal s₁ s₂).eval 0 = s₂ - s₁ := by
  unfold shamirShiftPoly
  simp [eval_prod]

theorem shamirShiftPoly_eval_mem {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (hNz : ∀ i, α i ≠ 0) (coal : Finset (Fin n)) (s₁ s₂ : F)
    {i : Fin n} (hi : i ∈ coal) :
    (shamirShiftPoly α coal s₁ s₂).eval (α i) = 0 := by
  unfold shamirShiftPoly
  rw [eval_mul, eval_prod]
  have hFac : (1 - Polynomial.C (α i)⁻¹ * X).eval (α i) = 0 := by
    simp [inv_mul_cancel₀ (hNz i)]
  rw [Finset.prod_eq_zero hi hFac, mul_zero]

theorem shamirShiftPoly_natDegree_le {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (coal : Finset (Fin n)) (s₁ s₂ : F) :
    (shamirShiftPoly α coal s₁ s₂).natDegree ≤ coal.card := by
  unfold shamirShiftPoly
  calc (Polynomial.C (s₂ - s₁) * ∏ i ∈ coal, (1 - Polynomial.C (α i)⁻¹ * X)).natDegree
      ≤ (Polynomial.C (s₂ - s₁)).natDegree + (∏ i ∈ coal, (1 - Polynomial.C (α i)⁻¹ * X)).natDegree :=
        natDegree_mul_le
    _ = (∏ i ∈ coal, (1 - Polynomial.C (α i)⁻¹ * X)).natDegree := by simp
    _ ≤ ∑ i ∈ coal, (1 - Polynomial.C (α i)⁻¹ * X).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ coal, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc (1 - Polynomial.C (α i)⁻¹ * X).natDegree
            ≤ max (1 : Polynomial F).natDegree (Polynomial.C (α i)⁻¹ * X).natDegree :=
              natDegree_sub_le _ _
          _ ≤ max 0 ((Polynomial.C (α i)⁻¹).natDegree + (X : Polynomial F).natDegree) :=
              max_le_max (by simp) natDegree_mul_le
          _ ≤ 1 := by simp
    _ = coal.card := by simp

theorem shamirPoly_add_shift {F : Type*} [Field F] {n t : ℕ}
    (α : Fin n → F) (C : Finset (Fin n)) (hLt : C.card < t)
    (s₁ s₂ : F) (coeffs : Fin (t - 1) → F) :
    shamirPoly s₂ (fun k => coeffs k + (shamirShiftPoly α C s₁ s₂).coeff (k.val + 1)) =
      shamirPoly s₁ coeffs + shamirShiftPoly α C s₁ s₂ := by
  ext m
  cases m with
  | zero =>
    rw [coeff_add, shamirPoly_coeff_zero, shamirPoly_coeff_zero, coeff_zero_eq_eval_zero,
      shamirShiftPoly_eval_zero]
    ring
  | succ k =>
    rw [coeff_add, shamirPoly_coeff_succ, shamirPoly_coeff_succ]
    by_cases hk : k < t - 1
    · rw [dif_pos hk, dif_pos hk]
    · rw [dif_neg hk, dif_neg hk, zero_add]
      have hGt : (shamirShiftPoly α C s₁ s₂).natDegree < k + 1 := by
        have hLe := shamirShiftPoly_natDegree_le α C s₁ s₂
        omega
      exact (coeff_eq_zero_of_natDegree_lt hGt).symm

/-- Share vector distribution seen by coalition `C : Finset (Fin n)` under uniform Shamir
randomness `coeffs ∼ unifDist (Fin (t - 1) → F)`. -/
noncomputable def coalitionShareDist {F : Type*} [Field F] [Fintype F] {n t : ℕ}
    (α : Fin n → F) (C : Finset (Fin n)) (s : F) : FinDist (C → F) :=
  pushforward (fun coeffs : Fin (t - 1) → F => fun i : C => shamirShare α s coeffs i.1)
    (unifDist (Fin (t - 1) → F))

/-- **General `(t, n)` Shamir Perfect `< t`-Privacy (`shamir_lt_t_privacy_tv_zero`):**
Over ANY finite field `F`, for ANY nonzero evaluation points `α : Fin n → F`, ANY coalition
`C : Finset (Fin n)` of size `C.card < t`, and ANY two secrets `s₁, s₂ : F`, the coalition's
joint share distributions are IDENTICAL (`tvDist = 0`, `CompIndist Set.univ 0`). -/
theorem shamir_lt_t_privacy_tv_zero {F : Type*} [Field F] [Fintype F] {n t : ℕ}
    (α : Fin n → F) (hNz : ∀ i, α i ≠ 0)
    (C : Finset (Fin n)) (hLt : C.card < t) (s₁ s₂ : F) :
    coalitionShareDist (t := t) α C s₁ = coalitionShareDist (t := t) α C s₂ ∧
    tvDist (coalitionShareDist (t := t) α C s₁) (coalitionShareDist (t := t) α C s₂) = 0 ∧
    CompIndist Set.univ 0
      (coalitionShareDist (t := t) α C s₁) (coalitionShareDist (t := t) α C s₂) := by
  let Δ := shamirShiftPoly α C s₁ s₂
  let fwd : (Fin (t - 1) → F) → (Fin (t - 1) → F) :=
    fun coeffs k => coeffs k + Δ.coeff (k.val + 1)
  let inv : (Fin (t - 1) → F) → (Fin (t - 1) → F) :=
    fun coeffs k => coeffs k - Δ.coeff (k.val + 1)
  have hL : ∀ c, inv (fwd c) = c := fun c => by funext k; simp [fwd, inv]
  have hR : ∀ c, fwd (inv c) = c := fun c => by funext k; simp [fwd, inv]
  have hEq : ∀ coeffs : Fin (t - 1) → F,
      (fun i : C => shamirShare α s₁ coeffs i.1) =
      (fun i : C => shamirShare α s₂ (fwd coeffs) i.1) := by
    intro coeffs
    funext ⟨i, hi⟩
    unfold shamirShare
    rw [shamirPoly_add_shift α C hLt s₁ s₂ coeffs, eval_add,
      shamirShiftPoly_eval_mem α hNz C s₁ s₂ hi, add_zero]
  have ⟨hDist, hTV⟩ := pushforward_unifDist_eq_of_bij
    (fun coeffs : Fin (t - 1) → F => fun i : C => shamirShare α s₁ coeffs i.1)
    (fun coeffs : Fin (t - 1) → F => fun i : C => shamirShare α s₂ coeffs i.1)
    fwd inv hL hR hEq
  exact ⟨hDist, hTV, (unbounded_compIndist_iff_tvDist_le 0 _ _).mpr (le_of_eq hTV)⟩

/-! ## Section 3: Guardian-Free `APS` Bridge & Collusion Collapse Wall -/

/-- **Guardian-Free Threshold Verification × `APS` Bridge
(`threshold_witness_preserves_aps_self_generation`):**
Combines general `(2, 3)` Shamir threshold verification over any finite field `F` (with nonzero
distinct evaluation points `α : Fin 3 → F`) with `ConstructiveSynthesis.APS.gc3_coalition2_coexistence`:
1. Every single party `{i}` has `tvDist = 0` across all verification secrets (no single guardian);
2. Every pair of witnesses (`Q.card ≥ 2`) reconstructs the verification secret exactly;
3. Above the APS patience-monitoring threshold `(1 - P.δ) * P.g ≤ P.δ * (1 - P.γ)`, wide
   cooperation `gc3CoopVec P` lies in `SelfGenSet (gc3Game P) 2` and extracts a genuine
   2-coalition-strong Public Perfect Equilibrium. -/
theorem threshold_witness_preserves_aps_self_generation {F : Type*} [Field F] [Fintype F]
    (α : Fin 3 → F) (hInj : Function.Injective α) (hNz : ∀ i, α i ≠ 0)
    (P : ConstructiveSynthesis.APS.GuardedCommons3Spec)
    (hth : (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ)) :
    (∀ (i : Fin 3) (s₁ s₂ : F),
      tvDist (coalitionShareDist (t := 2) α {i} s₁)
             (coalitionShareDist (t := 2) α {i} s₂) = 0) ∧
    (∀ Q : Finset (Fin 3), 2 ≤ Q.card →
      ∃ Q' ⊆ Q, Q'.card = 2 ∧
        ∀ (s : F) (coeffs : Fin 1 → F),
          (Lagrange.interpolate Q' α (shamirShare (t := 2) α s coeffs)).eval 0 = s) ∧
    (ConstructiveSynthesis.APS.gc3CoopVec P ∈
        ConstructiveSynthesis.APS.SelfGenSet (ConstructiveSynthesis.APS.gc3Game P) 2 ∧
      ∃ σ V, V [] = ConstructiveSynthesis.APS.gc3CoopVec P ∧
        ConstructiveSynthesis.APS.IsOnePeriodCoalitionPPE
          (ConstructiveSynthesis.APS.gc3Game P) 2 σ V) := by
  refine ⟨fun i s₁ s₂ => ?_, fun Q hGe => shamir_lagrange_reconstruct (by decide) α hInj Q hGe, ?_⟩
  · exact (shamir_lt_t_privacy_tv_zero (t := 2) α hNz {i} (by simp) s₁ s₂).2.1
  · have h3 := ConstructiveSynthesis.APS.gc3_coalition2_coexistence P hth
    exact ⟨h3.1, h3.2.2⟩

/-- **Threshold Collusion Collapse Wall (`threshold_collusion_destroys_aps_cooperation`):**
Once a colluding coalition reaches size `≥ t` (`Q.card ≥ t`), it reconstructs the verification
secret via `shamir_lagrange_reconstruct`; if this degrades public monitoring so that
`P.δ * (1 - P.γ) < (1 - P.δ) * P.g` (for instance `γ` pushed toward `1`), then by
`ConstructiveSynthesis.APS.coop_impossible_below_threshold` NO PPE in `SelfGenSet (gc2Game P) 1`
attains full efficiency (`v 0 + v 1 < 2`) and `gc2CoopVec P ∉ SelfGenSet (gc2Game P) 1`. -/
theorem threshold_collusion_destroys_aps_cooperation {F : Type*} [Field F] [Fintype F]
    {n t : ℕ} (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    (Q : Finset (Fin n)) (hCollude : t ≤ Q.card)
    (P : ConstructiveSynthesis.APS.GuardedCommons2Spec)
    (hDegraded : P.δ * (1 - P.γ) < (1 - P.δ) * P.g) :
    (∃ Q' ⊆ Q, Q'.card = t ∧
      ∀ (s : F) (coeffs : Fin (t - 1) → F),
        (Lagrange.interpolate Q' α (shamirShare α s coeffs)).eval 0 = s) ∧
    (∀ v ∈ ConstructiveSynthesis.APS.SelfGenSet (ConstructiveSynthesis.APS.gc2Game P) 1,
      v.1 0 + v.1 1 < 2) ∧
    ConstructiveSynthesis.APS.gc2CoopVec P ∉
      ConstructiveSynthesis.APS.SelfGenSet (ConstructiveSynthesis.APS.gc2Game P) 1 := by
  have hRec := shamir_lagrange_reconstruct ht α hInj Q hCollude
  have hImp := ConstructiveSynthesis.APS.coop_impossible_below_threshold P hDegraded
  exact ⟨hRec, hImp.1, hImp.2⟩

/-! ## Section 4: `WaldChernoff` Bounded-Observer Steganographic Blindness Wall -/

/-- Any `< n`-coordinate bounded observation map `q : (Fin n → Bool) → Obs` (`DependsOn` on a
subset `S` of size `≤ n - 1`) maps `parityDist n hn false` and `parityDist n hn true` to the
EXACT same pushforward distribution. -/
theorem pushforward_parityDist_eq_of_bounded_obs {n : ℕ} (hn : 1 ≤ n)
    {Obs : Type*} [Fintype Obs]
    (q : (Fin n → Bool) → Obs) (S : Finset (Fin n)) (hCard : S.card ≤ n - 1)
    (hDep : ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → q x = q y) :
    pushforward q (parityDist n hn false) = pushforward q (parityDist n hn true) := by
  have hLt : S.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hSub : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ S, fun hEq => by rw [hEq] at hLt; exact lt_irrefl _ hLt⟩
  obtain ⟨j, _, hjNot⟩ := Finset.exists_of_ssubset hSub
  have hqFlip : ∀ x, q (flipBit j x) = q x := fun x =>
    hDep (flipBit j x) x fun i hi => flipBit_other (fun hEq => by subst hEq; exact hjNot hi) x
  apply FinDist.ext
  intro o
  unfold pushforward FiniteProb.pushforward
  dsimp only
  refine Finset.sum_bij (fun x _ => flipBit j x) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ _ x₂ _ hEq
    have := congrArg (flipBit j) hEq
    rwa [flipBit_involutive, flipBit_involutive] at this
  · intro y _; exact ⟨flipBit j y, Finset.mem_univ _, flipBit_involutive j y⟩
  · intro x _
    rw [hqFlip x]
    unfold parityDist
    dsimp only
    rw [bitParity_flipBit]
    cases bitParity x <;> simp

/-- **Bounded-Observer Steganographic Blindness in Sequential Detection (`budget_blind_projection_wald_chernoff_wall`):**
When the underlying honest vs. deceptive-facade state distributions are `parityDist n hn false`
and `parityDist n hn true` (`tvDist = 1`), ANY sequential auditor whose observation map `q` reads
at most `n - 1` coordinates induces `maxActionKL = 0`, forcing exact sequential blindness
`α_T + β_T = 1` for EVERY adaptive test `test` at EVERY finite horizon `T` via
`ConstructiveSynthesis.WaldChernoff.zero_maxActionKL_forces_blindness`. -/
theorem budget_blind_projection_wald_chernoff_wall {n : ℕ} (hn : 1 ≤ n)
    {Obs : Type} [Fintype Obs]
    (q : (Fin n → Bool) → Obs) (S : Finset (Fin n)) (hCard : S.card ≤ n - 1)
    (hDep : ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → q x = q y) :
    tvDist (parityDist n hn false) (parityDist n hn true) = 1 ∧
    let P₀ : Unit → FinDist Obs := fun _ => pushforward q (parityDist n hn false)
    let P₁ : Unit → FinDist Obs := fun _ => pushforward q (parityDist n hn true)
    ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ = 0 ∧
    ∀ (test : ConstructiveSynthesis.WaldChernoff.SeqTest Unit Obs) (T : ℕ),
      ConstructiveSynthesis.WaldChernoff.alarmProb P₀ test [] T +
        (1 - ConstructiveSynthesis.WaldChernoff.alarmProb P₁ test [] T) = 1 := by
  have hEq := pushforward_parityDist_eq_of_bounded_obs hn q S hCard hDep
  refine ⟨tvDist_parityDist_eq_one hn, ?_⟩
  intro P₀ P₁
  have hAC : ConstructiveSynthesis.WaldChernoff.ActionAbsCont P₁ P₀ := fun _ o h => by
    show (pushforward q (parityDist n hn true)).w o = 0
    rw [← hEq]; exact h
  have hMax : ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ = 0 :=
    (ConstructiveSynthesis.WaldChernoff.maxActionKL_eq_zero_iff P₁ P₀ hAC).mpr fun _ => hEq.symm
  refine ⟨hMax, fun test T => ?_⟩
  exact (ConstructiveSynthesis.WaldChernoff.zero_maxActionKL_forces_blindness P₁ P₀ hAC hMax test T).2

end CryptoClosure
