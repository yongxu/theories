import Becoming.Commuting
import Becoming.Viability
import OperationalSpace.Base
import OperationalSpace.RealScale
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace CausalFlowPhysics

open Finset hiding Ioc Ioo Icc Iic
open Filter Set
open scoped Topology

noncomputable section

def cwMag (N k : ℕ) : ℝ := (2 * k - N) / N

def cwWeight (N : ℕ) (β J h : ℝ) (k : ℕ) : ℝ :=
  (N.choose k : ℝ) * Real.exp (β * (J / (2 * N) * (2 * (k : ℝ) - N) ^ 2 + h * (2 * k - N)))

def cwPartition (N : ℕ) (β J h : ℝ) : ℝ := ∑ k ∈ range (N + 1), cwWeight N β J h k

def cwProb (N : ℕ) (β J h : ℝ) (k : ℕ) : ℝ := cwWeight N β J h k / cwPartition N β J h

def cwExpectedMag (N : ℕ) (β J h : ℝ) : ℝ := ∑ k ∈ range (N + 1), cwProb N β J h k * cwMag N k

theorem cwPartition_pos (N : ℕ) (β J h : ℝ) : 0 < cwPartition N β J h := by
  apply sum_pos' (fun k _ => show 0 ≤ cwWeight N β J h k by unfold cwWeight; positivity)
  exact ⟨0, by simp, by simp [cwWeight, Real.exp_pos]⟩

theorem cwProb_nonneg (N : ℕ) (β J h : ℝ) (k : ℕ) : 0 ≤ cwProb N β J h k :=
  div_nonneg (by unfold cwWeight; positivity) (cwPartition_pos ..).le

theorem cwProb_sum_one (N : ℕ) (β J h : ℝ) : ∑ k ∈ range (N+1), cwProb N β J h k = 1 := by
  simp only [cwProb, ← sum_div]; exact div_self (cwPartition_pos ..).ne'

theorem cwWeight_zero_field_symm {N k : ℕ} (hk : k ≤ N) (β J : ℝ) :
    cwWeight N β J 0 (N-k) = cwWeight N β J 0 k := by
  simp only [cwWeight, Nat.choose_symm hk, Nat.cast_sub hk, zero_mul, add_zero]
  ring_nf

theorem cwProb_zero_field_symm {N k : ℕ} (hk : k ≤ N) (β J : ℝ) :
    cwProb N β J 0 (N-k) = cwProb N β J 0 k := by simp [cwProb, cwWeight_zero_field_symm hk]

theorem cwExpectedMag_zero_field_eq_zero (N : ℕ) (β J : ℝ) : cwExpectedMag N β J 0 = 0 := by
  let term := fun k => cwProb N β J 0 k * cwMag N k
  have rev := sum_range_reflect term (N+1)
  simp only [Nat.add_sub_cancel] at rev
  have negsum : (∑ k ∈ range (N+1), term (N-k)) = -(∑ k ∈ range (N+1), term k) := by
    rw [← sum_neg_distrib]; apply sum_congr rfl; intro k hk
    have hle : k ≤ N := Nat.le_of_lt_succ (mem_range.mp hk)
    dsimp [term, cwMag]; rw [cwProb_zero_field_symm hle, Nat.cast_sub hle]; ring
  change (∑ k ∈ range (N+1), term k) = 0; linarith

theorem cwExpectedMag_tendsto_zero_field (N : ℕ) (β J : ℝ) :
    Tendsto (cwExpectedMag N β J) (𝓝 0) (𝓝 0) := by
  have hw (k : ℕ) : Continuous (fun h => cwWeight N β J h k) := by unfold cwWeight; fun_prop
  have hz : Continuous (cwPartition N β J) := by unfold cwPartition; fun_prop
  have hc : Continuous (cwExpectedMag N β J) := by
    unfold cwExpectedMag cwProb
    exact continuous_finsetSum _ (fun k _ => ((hw k).div hz (fun h => (cwPartition_pos ..).ne')).mul continuous_const)
  simpa [cwExpectedMag_zero_field_eq_zero] using hc.tendsto 0

def cwMeanFieldStep (β J m : ℝ) := Real.tanh (β * J * m)

theorem cwMeanFieldStep_commutes_neg (β J : ℝ) :
    Becoming.Law.Commutes (cwMeanFieldStep β J) (fun m => -m) := by
  intro m; simp [cwMeanFieldStep, Real.tanh_neg]

theorem cwMeanFieldStep_keeps_zero (β J : ℝ) (n : ℕ) :
    (Becoming.Law.run (cwMeanFieldStep β J) 0).state n = 0 := by
  have hh := (cwMeanFieldStep_commutes_neg β J).keeps_fixed (x := 0) (neg_zero) n
  linarith

theorem cwTanh_deriv (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  rw [show Real.tanh = Real.sinh / Real.cosh from funext Real.tanh_eq_sinh_div_cosh]
  simpa only [← sq, Real.cosh_sq_sub_sinh_sq] using hd

theorem cwMeanFieldStep_bound {β J : ℝ} (ha : 0 ≤ β * J) (m : ℝ) :
    |cwMeanFieldStep β J m| ≤ β * J * |m| := by
  have hb (x : ℝ) : ‖1 / Real.cosh x ^ 2‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [Real.one_le_cosh x]
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x ∈ (univ : Set ℝ)) => (cwTanh_deriv x).hasDerivWithinAt)
    (fun x _ => hb x) convex_univ (mem_univ (0 : ℝ)) (mem_univ (β * J * m))
  simpa only [cwMeanFieldStep, Real.norm_eq_abs, Real.tanh_zero, sub_zero, one_mul,
    abs_mul (β*J) m, abs_of_nonneg ha] using hh

def cwParamagneticTube {β J : ℝ} (ha : 0 ≤ β * J) (hb : β * J < 1) (r : ℝ) (hr : 0 ≤ r) :
    OperationalSpace.ContractiveTube ℝ where
  metric := ⟨dist, fun _ _ => dist_nonneg, dist_self, dist_comm, dist_triangle⟩
  step := cwMeanFieldStep β J
  ref := fun _ => 0
  viable := fun m => |m| ≤ r
  α := β * J
  ε := 0
  radius := r
  hAlphaNonneg := ha
  hAlphaLtOne := hb
  hEpsNonneg := le_rfl
  hRadiusClosed := by simpa using mul_le_mul_of_nonneg_right hb.le hr
  hStepContract := fun m => by simpa [Real.dist_eq] using cwMeanFieldStep_bound ha m
  hTubeSound := fun m hm => by simpa [Real.dist_eq] using hm

theorem cwParamagnetic_certifies_kernel {β J r m : ℝ} (ha : 0 ≤ β * J) (hb : β * J < 1)
    (hm : |m| ≤ r) : Becoming.Viability.Kernel (Becoming.detProcess (cwMeanFieldStep β J))
      (fun x => |x| ≤ r) m := by
  apply (cwParamagneticTube ha hb r ((abs_nonneg m).trans hm)).certifies_kernel
  simpa [OperationalSpace.ContractiveTube.tubeSet, cwParamagneticTube, Real.dist_eq] using hm

theorem cwParamagnetic_geometric_decay {β J : ℝ} (ha : 0 ≤ β * J) (m : ℝ) (n : ℕ) :
    |(Becoming.Law.run (cwMeanFieldStep β J) m).state n| ≤ (β * J)^n * |m| := by
  induction n with
  | zero => change |m| ≤ _; simp
  | succ n ih => exact (cwMeanFieldStep_bound ha _).trans (by
      rw [pow_succ]; calc _ ≤ β * J * ((β * J)^n * |m|) := mul_le_mul_of_nonneg_left ih ha
                          _ = _ := by ring)

theorem cwParamagnetic_tendsto_zero {β J : ℝ} (ha : 0 ≤ β * J) (hb : β * J < 1) (m : ℝ) :
    Tendsto (fun n => (Becoming.Law.run (cwMeanFieldStep β J) m).state n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (cwParamagnetic_geometric_decay ha m)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha hb).mul_const |m|)

theorem cwPositiveSlope {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 0) (ha : 0 < a) :
    ∃ δ > 0, ∀ x ∈ Ioc 0 δ, f 0 < f x := by
  apply (mem_nhdsGT_iff_exists_Ioc_subset (s := {x | f 0 < f x})).mp
  filter_upwards [hd.tendsto_slope_zero_right.eventually_const_lt ha, self_mem_nhdsWithin] with x hx hp
  simp only [zero_add, smul_eq_mul] at hx
  exact sub_pos.mp (pos_of_mul_pos_right hx (inv_nonneg.mpr (le_of_lt hp)))

theorem cwFerromagnetic_zero_unstable {β J : ℝ} (ha : 1 < β * J) :
    ∃ δ > 0, ∀ m, 0 < m → m ≤ δ → m < cwMeanFieldStep β J m := by
  have hd := ((cwTanh_deriv (β * J * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul (β*J))).sub (hasDerivAt_id 0)
  obtain ⟨δ, hp, hδ⟩ := cwPositiveSlope hd (by simpa using sub_pos.mpr ha)
  exact ⟨δ, hp, fun m hm hle => by simpa [Function.comp_def, cwMeanFieldStep] using hδ m ⟨hm, hle⟩⟩

theorem cwFerromagnetic_broken_fixed_points {β J : ℝ} (ha : 1 < β * J) :
    ∃ mStar : ℝ, 0 < mStar ∧ mStar < 1 ∧ cwMeanFieldStep β J mStar = mStar ∧
      cwMeanFieldStep β J (-mStar) = -mStar := by
  obtain ⟨δ, hp, hδ⟩ := cwFerromagnetic_zero_unstable ha
  let seed := min δ (1/2 : ℝ)
  have hs : 0 < seed := lt_min hp (by norm_num)
  have hc : Continuous (fun x => cwMeanFieldStep β J x - x) := by
    unfold cwMeanFieldStep; simp only [Real.tanh_eq_sinh_div_cosh]; fun_prop (disch := intro x; exact (Real.cosh_pos _).ne')
  obtain ⟨m, hm, he⟩ := intermediate_value_Ioo' (show seed ≤ 1 by dsimp [seed]; exact (min_le_right ..).trans (by norm_num)) hc.continuousOn
    (show (0 : ℝ) ∈ Ioo (cwMeanFieldStep β J 1 - 1) (cwMeanFieldStep β J seed - seed) from
      ⟨sub_neg.mpr (Real.tanh_lt_one _), sub_pos.mpr (hδ seed hs (min_le_left ..))⟩)
  have hfix := sub_eq_zero.mp he
  exact ⟨m, hs.trans hm.1, hm.2, hfix, ((cwMeanFieldStep_commutes_neg β J) m).trans (congrArg Neg.neg hfix)⟩

def binEnt (p : ℝ) := -(p * Real.log p + (1-p) * Real.log (1-p))

theorem binEnt_eq (p : ℝ) : binEnt p = Real.binEntropy p := by
  simp [binEnt, Real.binEntropy, Real.log_inv]; ring

def cwBinTerm (N : ℕ) (p : ℝ) (i : ℕ) := (N.choose i : ℝ) * p^i * (1-p)^(N-i)

theorem cwBinTerm_sum (N : ℕ) (p : ℝ) : ∑ i ∈ range (N+1), cwBinTerm N p i = 1 := by
  calc _ = (p + (1-p))^N := by
         rw [add_pow]; apply sum_congr rfl; intro i _; unfold cwBinTerm; ring
       _ = _ := by simp

theorem cwBinTerm_mode {N k : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1) (hk : k ≤ N)
    (hmean : (N : ℝ) * p = k) {i : ℕ} (hi : i ≤ N) : cwBinTerm N p i ≤ cwBinTerm N p k := by
  let term := cwBinTerm N p
  have hn (j : ℕ) : 0 ≤ term j := by dsimp [term, cwBinTerm]; positivity
  have adj (j : ℕ) (hj : j < N) :
      ((j : ℝ)+1)*(1-p)*term (j+1) = ((N : ℝ)-j)*p*term j := by
    have hc : (N.choose (j+1) : ℝ) * (j+1) = (N.choose j : ℝ) * ((N : ℝ)-j) := by
      simpa only [Nat.cast_mul, Nat.cast_add_one, Nat.cast_sub hj.le] using
        congrArg ((↑) : ℕ → ℝ) (Nat.choose_succ_right_eq N j)
    dsimp [term, cwBinTerm]
    rw [show N-j = (N-(j+1))+1 by omega, pow_succ (1-p), pow_succ p]
    linear_combination p^j * p * (1-p)^(N-(j+1)) * (1-p) * hc
  rcases le_total i k with hik | hki
  · have hmono : MonotoneOn term (Iic k) := by
      apply monotoneOn_of_le_succ (inferInstance : (Iic k).OrdConnected)
      intro j _ _ hj
      have hjk : j+1 ≤ k := hj
      have hcast : (j : ℝ)+1 ≤ k := by exact_mod_cast hjk
      change term j ≤ term (j+1)
      apply le_of_mul_le_mul_left _ (show 0 < ((j : ℝ)+1)*(1-p) by positivity)
      rw [adj j (by omega)]
      apply mul_le_mul_of_nonneg_right _ (hn j); nlinarith
    exact hmono hik (Set.mem_Iic.mpr le_rfl) hik
  · have hanti : AntitoneOn term (Icc k N) := by
      apply antitoneOn_of_succ_le (inferInstance : (Icc k N).OrdConnected)
      intro j _ hj hs
      have hkj : k ≤ j := hj.1
      have hjN : j+1 ≤ N := hs.2
      have hcast : (k : ℝ) ≤ j := by exact_mod_cast hkj
      change term (j+1) ≤ term j
      apply le_of_mul_le_mul_left _ (show 0 < ((j : ℝ)+1)*(1-p) by positivity)
      rw [adj j (by omega)]
      apply mul_le_mul_of_nonneg_right _ (hn j); nlinarith
    exact hanti ⟨le_rfl,hk⟩ ⟨hki,hi⟩ hki

theorem cwChoose_sandwich {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    let E := Real.exp ((N : ℝ) * binEnt (k / (N : ℝ)))
    E / (N+1) ≤ (N.choose k : ℝ) ∧ (N.choose k : ℝ) ≤ E := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  rcases eq_or_lt_of_le (Nat.zero_le k) with he | hkp
  · subst k; simpa [binEnt, one_div] using inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ N+1 by linarith)
  rcases eq_or_lt_of_le hk with he | hlt
  · subst k; simpa [div_self hpos.ne', binEnt, one_div] using inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ N+1 by linarith)
  let p : ℝ := k / (N : ℝ)
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : p < 1 := (div_lt_one hpos).mpr (by exact_mod_cast hlt)
  have hm : (N : ℝ)*p = k := by dsimp [p]; field_simp
  have he : Real.exp (-((N : ℝ)*binEnt p)) = p^k * (1-p)^(N-k) := by
    rw [show -((N : ℝ)*binEnt p) = (k : ℝ)*Real.log p + ((N-k : ℕ) : ℝ)*Real.log (1-p) by
      rw [Nat.cast_sub hk, ← hm]; unfold binEnt; ring]
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp, Real.exp_log (sub_pos.mpr hq)]
  let E := Real.exp ((N : ℝ)*binEnt p)
  have hterm : cwBinTerm N p k = (N.choose k : ℝ) / E := by
    rw [cwBinTerm, mul_assoc, ← he, Real.exp_neg]; rfl
  have hupper := single_le_sum (f := cwBinTerm N p) (fun j _ => show 0 ≤ cwBinTerm N p j by unfold cwBinTerm; positivity)
    (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hlower := sum_le_sum (s := range (N+1)) (fun j hj => cwBinTerm_mode hp hq hk hm (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [cwBinTerm_sum, hterm] at hupper hlower
  have hE : 0 < E := Real.exp_pos _
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one] at hlower
  change E / (N+1) ≤ _ ∧ _ ≤ E
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [← mul_div_assoc, le_div_iff₀ hE] at hlower; linarith
  · simpa using (div_le_iff₀ hE).mp hupper

theorem choose_le_exp_binEnt {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    (N.choose k : ℝ) ≤ Real.exp ((N : ℝ) * binEnt (k / (N : ℝ))) := (cwChoose_sandwich hN hk).2

theorem exp_binEnt_div_le_choose {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    Real.exp ((N : ℝ) * binEnt (k / (N : ℝ))) / (N+1) ≤ (N.choose k : ℝ) := (cwChoose_sandwich hN hk).1

def cwRate (β J x : ℝ) := binEnt ((1+x)/2) + β*J/2*x^2

theorem cwRate_continuous (β J : ℝ) : Continuous (cwRate β J) := by
  unfold cwRate; simp only [binEnt_eq]; fun_prop

theorem cwRate_zero (β J : ℝ) : cwRate β J 0 = Real.log 2 := by
  simp [cwRate, binEnt_eq, one_div]

theorem cwRate_even (β J x : ℝ) : cwRate β J (-x) = cwRate β J x := by
  simp only [cwRate, binEnt_eq, show (1 + -x)/2 = 1-(1+x)/2 by ring, Real.binEntropy_one_sub, neg_sq]

def cwRateSlope (β J x : ℝ) := (Real.log ((1-x)/2) - Real.log ((1+x)/2))/2 + β*J*x

theorem cwRate_deriv {β J x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (cwRate β J) (cwRateSlope β J x) x := by
  have hp := ((hasDerivAt_id x).const_add 1).div_const 2
  have he := (Real.hasDerivAt_binEntropy (p := (1+x)/2) (by linarith [hx.1]) (by linarith [hx.2])).comp x hp
  have hd := he.add (((hasDerivAt_id x).pow 2).const_mul (β*J/2))
  convert hd using 1
  · ext y; simp [cwRate, binEnt_eq, Function.comp_def]
  · simp [cwRateSlope, show 1-(1+x)/2 = (1-x)/2 by ring]; ring

theorem cwRate_curvature_zero (β J : ℝ) : HasDerivAt (cwRateSlope β J) (β*J-1) 0 := by
  have hi := hasDerivAt_id (0 : ℝ)
  have hp := ((hi.const_add 1).div_const 2).log (by norm_num)
  have hq := ((hi.const_sub 1).div_const 2).log (by norm_num)
  convert ((hq.sub hp).div_const 2).add (hi.const_mul (β*J)) using 1; norm_num; ring

theorem cwRate_positive_gap {β J : ℝ} (ha : 1 < β*J) :
    ∃ x ∈ Ioo (0 : ℝ) 1, cwRate β J 0 < cwRate β J x := by
  obtain ⟨δ, hδ, hs⟩ := cwPositiveSlope (cwRate_curvature_zero β J) (sub_pos.mpr ha)
  let x := min δ (1/2 : ℝ)
  have hx : 0 < x := lt_min hδ (by norm_num)
  have hx1 : x < 1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  refine ⟨x, ⟨hx,hx1⟩, strictMonoOn_of_deriv_pos (convex_Icc 0 x) (cwRate_continuous β J).continuousOn ?_ (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx⟩
  intro y hy; rw [interior_Icc] at hy
  rw [(cwRate_deriv ⟨by linarith [hy.1], hy.2.trans hx1⟩).deriv]
  simpa [cwRateSlope] using hs y ⟨hy.1, hy.2.le.trans (min_le_left ..)⟩

def cwTilt (β J h x : ℝ) := cwRate β J x + β*h*x

theorem cwWeight_sandwich {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) (β J h : ℝ) :
    let E := Real.exp ((N : ℝ)*cwTilt β J h (cwMag N k))
    E / (N+1) ≤ cwWeight N β J h k ∧ cwWeight N β J h k ≤ E := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hp : (1 + cwMag N k)/2 = k/(N : ℝ) := by unfold cwMag; field_simp; ring
  have hh : (N : ℝ)*cwTilt β J h (cwMag N k) = N * binEnt (k/(N : ℝ)) +
      β * (J/(2*N)*(2*(k : ℝ)-N)^2 + h*(2*k-N)) := by
    unfold cwTilt cwRate; rw [hp]; unfold cwMag; field_simp; ring
  dsimp only; rw [hh, Real.exp_add]; unfold cwWeight
  constructor
  · rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (exp_binEnt_div_le_choose hN hk) (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (choose_le_exp_binEnt hN hk) (Real.exp_pos _).le

theorem cwMag_mem {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) : cwMag N k ∈ Icc (-1 : ℝ) 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (k : ℝ) ≤ N := by exact_mod_cast hk
  exact ⟨(le_div_iff₀ hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]), (div_le_iff₀ hn).mpr (by linarith)⟩

def cwLatticeIndex (x : ℝ) (N : ℕ) := ⌊((1+x)/2)*(N : ℝ)⌋₊

theorem cwLatticeIndex_le {x : ℝ} (hx : x ≤ 1) (N : ℕ) : cwLatticeIndex x N ≤ N := by
  apply Nat.floor_le_of_le; nlinarith [mul_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg (α := ℝ) N)]

theorem cwLattice_tendsto {x : ℝ} (hx : -1 ≤ x) :
    Tendsto (fun N => cwMag N (cwLatticeIndex x N)) atTop (𝓝 x) := by
  have ht := (tendsto_nat_floor_mul_div_atTop (show 0 ≤ (1+x)/2 by linarith)).comp tendsto_natCast_atTop_atTop
  have ht' := (ht.const_mul 2).sub_const 1
  rw [show 2*((1+x)/2)-1 = x by ring] at ht'
  apply ht'.congr'; filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  dsimp [Function.comp_def, cwMag, cwLatticeIndex]; field_simp

def cwMass (N : ℕ) (β J h : ℝ) (bad : ℝ → Prop) [DecidablePred bad] :=
  ∑ k ∈ (range (N+1)).filter (fun k => bad (cwMag N k)), cwProb N β J h k

theorem cwMass_bound {β J h x gap : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hg : 0 < gap)
    (bad : ℝ → Prop) [DecidablePred bad]
    (sep : ∀ y ∈ Icc (-1 : ℝ) 1, bad y → cwTilt β J h y ≤ cwTilt β J h x - gap) :
    ∀ᶠ N : ℕ in atTop, cwMass N β J h bad ≤ ((N : ℝ)+1)^2 * Real.exp (-(N : ℝ)*(gap/2)) := by
  have cont : Continuous (cwTilt β J h) := (cwRate_continuous β J).add (continuous_const.mul continuous_id)
  have ht := (cont.tendsto x).comp (cwLattice_tendsto hx.1)
  filter_upwards [ht.eventually_const_lt (show cwTilt β J h x - gap/2 < _ by linarith), eventually_ge_atTop 1] with N hclose hN
  let j := cwLatticeIndex x N
  let score := fun k => cwTilt β J h (cwMag N k)
  change cwTilt β J h x - gap/2 < score j at hclose
  have hj := cwLatticeIndex_le hx.2 N
  have hz : Real.exp (N * score j) / (N+1) ≤ cwPartition N β J h :=
    (cwWeight_sandwich hN hj β J h).1.trans (single_le_sum (fun k _ => show 0 ≤ cwWeight N β J h k by unfold cwWeight; positivity) (mem_range.mpr (Nat.lt_succ_of_le hj)))
  let B := ((N : ℝ)+1) * Real.exp (-(N : ℝ)*(gap/2))
  have bound (k : ℕ) (hk : k ≤ N) (hb : bad (cwMag N k)) : cwProb N β J h k ≤ B := by
    apply (div_le_iff₀ (cwPartition_pos ..)).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left hz (show 0 ≤ B by dsimp [B]; positivity))
    apply (cwWeight_sandwich hN hk β J h).2.trans
    have hs := sep _ (cwMag_mem hN hk) hb
    have hgk : score k ≤ score j - gap/2 := by change cwTilt β J h (cwMag N k) ≤ _; linarith
    dsimp only [B]; rw [show ((N : ℝ)+1)*Real.exp (-(N : ℝ)*(gap/2))*(Real.exp (N*score j)/(N+1)) = Real.exp (-(N : ℝ)*(gap/2)) * Real.exp (N*score j) by field_simp]
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [mul_le_mul_of_nonneg_left hgk (Nat.cast_nonneg (α := ℝ) N)]
  let strip := (range (N+1)).filter (fun k => bad (cwMag N k))
  calc cwMass N β J h bad ≤ ∑ _k ∈ strip, B := sum_le_sum fun k hk =>
         bound k (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)) (mem_filter.mp hk).2
       _ ≤ ∑ _k ∈ range (N+1), B := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by dsimp [B]; positivity)
       _ = _ := by simp [B]; ring

theorem cwMass_tendsto {β J h c : ℝ} (hc : 0 < c) (bad : ℝ → Prop) [DecidablePred bad]
    (hb : ∀ᶠ N : ℕ in atTop, cwMass N β J h bad ≤ ((N : ℝ)+1)^2 * Real.exp (-(N : ℝ)*c)) :
    Tendsto (fun N => cwMass N β J h bad) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp tendsto_natCast_atTop_atTop).const_mul 4
  apply squeeze_zero' (.of_forall fun N => sum_nonneg (fun k _ => cwProb_nonneg N β J h k)) _ (by simpa only [mul_zero] using ht)
  filter_upwards [hb, eventually_ge_atTop 1] with N hN boundN
  apply hN.trans; simp only [Function.comp_apply, Real.rpow_two]
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast boundN
  rw [show -c * (N : ℝ) = -(N : ℝ)*c by ring, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 3*(N : ℝ)+1 by positivity)]

theorem cw_equator_exponential_suppression {β J : ℝ} (ha : 1 < β*J) :
    ∃ δ > 0, ∃ c > 0,
      (∀ᶠ N : ℕ in atTop, cwMass N β J 0 (fun y => |y| ≤ δ) ≤ ((N : ℝ)+1)^2 * Real.exp (-(N : ℝ)*c)) ∧
      Tendsto (fun N => cwMass N β J 0 (fun y => |y| ≤ δ)) atTop (𝓝 0) := by
  obtain ⟨x, hx, hgap⟩ := cwRate_positive_gap ha
  let gap := (cwRate β J x - cwRate β J 0)/2
  have hg : 0 < gap := by dsimp [gap]; linarith
  have near := (cwRate_continuous β J).continuousAt (x := 0)
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp near gap hg
  have bound := cwMass_bound (β := β) (J := J) (h := 0) (x := x)
    ⟨by linarith [hx.1], hx.2.le⟩ hg (fun y => |y| ≤ r/2) (by
      intro y _ hy
      have hd := hnear (show dist y 0 < r by rw [Real.dist_eq, sub_zero]; linarith)
      rw [Real.dist_eq] at hd; have hh := (abs_lt.mp hd).2
      simp only [cwTilt, mul_zero, zero_mul, add_zero]; dsimp [gap] at *; linarith)
  exact ⟨r/2, by positivity, gap/2, by positivity, bound, cwMass_tendsto (by positivity) _ bound⟩

theorem cwExpectedMag_lower {N : ℕ} (hN : 1 ≤ N) (β J h d : ℝ) :
    d - cwMass N β J h (· ≤ d) * (1+d) ≤ cwExpectedMag N β J h := by
  let p := cwProb N β J h
  have point (k : ℕ) (hk : k ∈ range (N+1)) : p k*d ≤ p k*cwMag N k +
      (if cwMag N k ≤ d then p k*(1+d) else 0) := by
    have hp := cwProb_nonneg N β J h k
    split_ifs with hb
    · have hm := (cwMag_mem hN (Nat.le_of_lt_succ (mem_range.mp hk))).1
      dsimp [p]; nlinarith [mul_le_mul_of_nonneg_left hm hp]
    · simpa using mul_le_mul_of_nonneg_left (le_of_not_ge hb) hp
  have hs := sum_le_sum point
  rw [← sum_mul, sum_add_distrib, ← sum_filter, ← sum_mul] at hs
  change (∑ k ∈ range (N+1), cwProb N β J h k) * d ≤ cwExpectedMag N β J h + cwMass N β J h (· ≤ d) * (1+d) at hs
  rw [cwProb_sum_one, one_mul] at hs; linarith

theorem cw_noncommuting_thermodynamic_limits {β J : ℝ} (hβ : 0 < β) (ha : 1 < β*J) :
    ∃ mFloor > 0,
      (∀ N ≥ 1, Tendsto (cwExpectedMag N β J) (𝓝 0) (𝓝 0) ∧ cwExpectedMag N β J 0 = 0) ∧
      ∀ h > 0, ∀ᶠ N : ℕ in atTop, mFloor ≤ cwExpectedMag N β J h := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (cwRate_continuous β J).continuousOn
  obtain ⟨y, hy, hgap⟩ := cwRate_positive_gap ha
  have hxpos : 0 < x := by
    have hs := isMaxOn_iff.mp hmax y ⟨hy.1.le, hy.2.le⟩
    exact lt_of_le_of_ne hx.1 (fun he => by rw [← he] at hs; linarith)
  let d := x/2
  have hd : 0 < d := half_pos hxpos
  refine ⟨d/2, half_pos hd, fun N _ => ⟨cwExpectedMag_tendsto_zero_field .., cwExpectedMag_zero_field_eq_zero ..⟩, ?_⟩
  intro h hh
  have bound := cwMass_bound (β := β) (J := J) (h := h) (x := x)
    ⟨by linarith, hx.2⟩ (mul_pos (mul_pos hβ hh) hd) (· ≤ d) (by
      intro z hz hzd
      have hdom := isMaxOn_iff.mp hmax |z| ⟨abs_nonneg _, abs_le.mpr hz⟩
      have he : cwRate β J |z| = cwRate β J z := by
        rcases abs_choice z with he | he <;> rw [he]; exact cwRate_even ..
      rw [he] at hdom; unfold cwTilt; dsimp [d] at *
      nlinarith [mul_le_mul_of_nonneg_left hzd (mul_pos hβ hh).le])
  have ht := (cwMass_tendsto (half_pos (mul_pos (mul_pos hβ hh) hd)) _ bound).mul_const (1+d)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_lt_const (half_pos hd), eventually_ge_atTop 1] with N hsmall hN
  have hmean := cwExpectedMag_lower hN β J h d
  linarith

end
end CausalFlowPhysics
