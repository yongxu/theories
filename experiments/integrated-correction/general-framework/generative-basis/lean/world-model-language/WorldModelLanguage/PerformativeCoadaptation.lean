import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.ReflexivePrediction
import Becoming.Viability
import WorldModelLanguage.MetaPolarity

/-!
# Performative Co-Adaptation, RRM Phase Boundaries & Substrate Viability (`WM8`, `0` axioms)

AI-written zero-axiom (`Init` + `Becoming.*` + `WorldModelLanguage.MetaPolarity`, `[]` axiom profile, `0` `sorry`)
formalization closing the performative-prediction frontier left open in `Becoming.ReflexivePrediction`:

1. **Discrete Repeated Risk Minimization (RRM) Contraction vs. Oscillation (`Perdomo et al. 2020`):**
   - `rrm_contraction_converges_to_ps`: for ANY discrete map `r : Nat → Nat` obeying the Perdomo
     Lipschitz bound `gamma * distNat (r a) (r b) ≤ (eps * beta) * distNat a b` with
     `eps * beta < gamma` (`0 < gamma`) and a performatively stable point
     `Becoming.ReflexivePrediction.Right r thetaPS`, `thetaPS` is unique and reached in finitely
     many steps (`n ≤ distNat theta0 thetaPS`) along `Becoming.Law.orbit r theta0`.
   - `rrmStep` & `rrm_concrete_converges_to_ps`: explicit scaled-integer RRM best-response
     instantiating `rrm_contraction_converges_to_ps`.
   - `rrm_supercritical_oscillates`: at `gamma ≤ eps * beta` (`0 < gamma`), an explicit `Nat`-valued
     1-Lipschitz reflection `rrmOscStep` obeys the `(eps * beta) / gamma` Lipschitz bound yet leaves
     no value fixed and oscillates persistently on `Becoming.Law.orbit` without converging.
2. **Performative Stability ≠ Performative Optimality & Substrate Drain (`perf_stable_zero_emp_risk_drains_substrate`):**
   - Explicit constructive witness where `thetaPS = 0` is a strict `Becoming.ReflexivePrediction.Right`
     minimizer attaining `0` induced empirical risk (`empRisk 0 0 = 0 < 2`), yet incurs strictly
     higher true performative risk than `thetaPO = 1` (`1 < 5`) and drains substrate reserve to `0`
     (`¬ MetaPolarity.Viable`), while `thetaPO` preserves viability eternally as a neutral
     `Becoming.Kernel.DissipativeOpen.DiscreteDissipative` component.
3. **Coupled Multi-Agent Performative Instability & Decentralized Grounded Damping Rescue:**
   - `isolated_stable_coupled_explodes`: two learners strictly contractive in isolation
     (`epsAA < gammaA`, `epsBB < gammaB`) whose cross-sensitivities satisfy
     `(gammaA - epsAA) * (gammaB - epsBB) ≤ epsAB * epsBA` remain permanently bounded away from
     the origin `(0, 0)` under joint co-adaptation, plus an explicit supercritical witness diverging
     unboundedly beyond every finite bound `M`.
   - `grounded_residual_damping_restores_joint_stability`: adding local world-residual anchoring (`贯`)
     and step damping (`epsAA + epsAB < gammaA + wA`, `epsBB + epsBA < gammaB + wB`) restores
     finite-step contraction of `(0, 0)` along `Becoming.Law.orbit` without any central sovereign,
     preserving substrate viability.
4. **Canonical `验 ⊭` & `独 ⊭` Boundaries:**
   - `performative_prefix_undecided` (via `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`
     and `agree_refutes_exact_classifier`).
   - `performative_dynamics_eval_indep` (via `Becoming.Kernel.Modal.paramIndep_of_dynamics` and
     `Becoming.Kernel.Modal.ParamIndep.cannot_entail`).

Not proved (Rule 2 limitations): continuous Banach/Wasserstein measure spaces, stochastic gradient
variance bounds, and empirical multi-agent LLM fine-tuning dynamics.
-/

namespace WorldModelLanguage.PerformativeCoadaptation

open WorldModelLanguage.MetaPolarity

/-! ## Part 0: Zero-Axiom `Nat` Helpers -/

theorem nat_mul_lt_mul_of_pos_right {a b c : Nat} (hLt : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have hDiff : 1 ≤ b - a := by
    cases Nat.le.dest hLt with
    | intro k hk =>
      rw [← hk]
      have hSub : a + 1 + k - a = 1 + k := by
        rw [Nat.add_assoc, nat_add_sub_cancel_left]
      rw [hSub, Nat.add_comm 1 k]
      exact Nat.le_add_left 1 k
  have hAdd : a + (b - a) = b := by
    rw [Nat.add_comm]
    exact sub_add_cancel_nat (Nat.le_of_lt hLt)
  have hPos : 0 < (b - a) * c := Nat.mul_pos hDiff hc
  have hMul : a * c + (b - a) * c = b * c := by
    rw [← nat_add_mul, hAdd]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (n := a * c) hPos) (Nat.le_of_eq hMul)

theorem nat_lt_of_mul_lt_mul_left {g a b : Nat} (hMul : g * a < g * b) :
    a < b := by
  cases Nat.lt_or_ge a b with
  | inl h => exact h
  | inr hGe =>
    have hBad : g * b ≤ g * a := Nat.mul_le_mul_left g hGe
    exact False.elim (Nat.not_le_of_gt hMul hBad)

theorem nat_le_of_mul_le_mul_left {g a b : Nat} (hg : 0 < g) (hMul : g * a ≤ g * b) :
    a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr h => exact h
  | inl hLt =>
    have hMulLt : g * b < g * a := by
      rw [nat_mul_comm g b, nat_mul_comm g a]
      exact nat_mul_lt_mul_of_pos_right hLt hg
    exact False.elim (Nat.not_le_of_gt hMulLt hMul)

def natDivAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, n, g => if Nat.ble g n then 1 + natDivAux fuel (n - g) g else 0

def natDiv (n g : Nat) : Nat :=
  if Nat.ble 1 g then natDivAux n n g else 0

theorem natDiv_zero_left (g : Nat) : natDiv 0 g = 0 := by
  unfold natDiv
  cases Nat.ble 1 g <;> rfl

theorem nat_sub_le_pred_of_pos {n g fuel : Nat} (hg : 1 ≤ g) (hGe : g ≤ n) (hn : n ≤ fuel + 1) :
    n - g ≤ fuel := by
  have h1 : (n - g) + 1 ≤ (n - g) + g := Nat.add_le_add_left hg (n - g)
  have h2 : (n - g) + g = n := sub_add_cancel_nat hGe
  rw [h2] at h1
  exact Nat.le_of_succ_le_succ (Nat.le_trans h1 hn)

theorem natDivAux_mul_le (g : Nat) (hg : 1 ≤ g) :
    ∀ fuel n : Nat, n ≤ fuel → g * natDivAux fuel n g ≤ n
  | 0, n, hn => by
    have h0 : n = 0 := Nat.le_zero.mp hn
    subst h0
    exact Nat.le_refl 0
  | fuel + 1, n, hn => by
    unfold natDivAux
    cases hBle : Nat.ble g n with
    | false =>
      change g * 0 ≤ n
      rw [Nat.mul_zero]
      exact Nat.zero_le n
    | true =>
      have hGe : g ≤ n := nat_le_of_ble_eq_true g n hBle
      have hDrop : n - g ≤ fuel := nat_sub_le_pred_of_pos hg hGe hn
      have ih := natDivAux_mul_le g hg fuel (n - g) hDrop
      change g * (1 + natDivAux fuel (n - g) g) ≤ n
      rw [Nat.mul_add, Nat.mul_one]
      have hSum : g + g * natDivAux fuel (n - g) g ≤ g + (n - g) :=
        Nat.add_le_add_left ih g
      have hCancel : g + (n - g) = n := by
        rw [Nat.add_comm]
        exact sub_add_cancel_nat hGe
      exact Nat.le_trans hSum (Nat.le_of_eq hCancel)

theorem natDiv_mul_le_self (n g : Nat) : g * natDiv n g ≤ n := by
  unfold natDiv
  cases hBle : Nat.ble 1 g with
  | false =>
    change g * 0 ≤ n
    rw [Nat.mul_zero]
    exact Nat.zero_le n
  | true =>
    exact natDivAux_mul_le g (nat_le_of_ble_eq_true 1 g hBle) n n (Nat.le_refl n)

theorem natDivAux_le_of_mul_le (g : Nat) (hg : 1 ≤ g) :
    ∀ fuel n a : Nat, n ≤ fuel → g * a ≤ n → a ≤ natDivAux fuel n g
  | 0, n, a, hn, hMul => by
    have h0 : n = 0 := Nat.le_zero.mp hn
    subst h0
    cases a with
    | zero => exact Nat.le_refl 0
    | succ a' =>
      rw [Nat.mul_succ] at hMul
      have hBad : 1 ≤ 0 := Nat.le_trans hg (Nat.le_trans (Nat.le_add_left g (g * a')) hMul)
      exact False.elim (Nat.not_succ_le_zero 0 hBad)
  | fuel + 1, n, a, hn, hMul => by
    cases a with
    | zero => exact Nat.zero_le _
    | succ a' =>
      have hGe : g ≤ n := by
        rw [Nat.mul_succ] at hMul
        exact Nat.le_trans (Nat.le_add_left g (g * a')) hMul
      have hBle : Nat.ble g n = true := nat_ble_eq_true_of_le hGe
      unfold natDivAux
      rw [hBle]
      have hDrop : n - g ≤ fuel := nat_sub_le_pred_of_pos hg hGe hn
      have hMulSub : g * a' ≤ n - g := by
        rw [Nat.mul_succ] at hMul
        have hSub := Nat.sub_le_sub_right hMul g
        rw [nat_add_sub_cancel_right] at hSub
        exact hSub
      have ih := natDivAux_le_of_mul_le g hg fuel (n - g) a' hDrop hMulSub
      change a' + 1 ≤ 1 + natDivAux fuel (n - g) g
      rw [Nat.add_comm 1 _]
      exact Nat.add_le_add_right ih 1

theorem nat_eq_zero_of_le_zero : ∀ {n : Nat}, n ≤ 0 → n = 0
  | 0, _ => rfl

theorem nat_le_sub_of_add_le {a b c : Nat} (h : a + c ≤ b) : a ≤ b - c := by
  have hSub := Nat.sub_le_sub_right h c
  rw [nat_add_sub_cancel_right] at hSub
  exact hSub

theorem nat_sub_sub_self {a b : Nat} (h : b ≤ a) : a - (a - b) = b := by
  have hSum : (a - b) + b = a := sub_add_cancel_nat h
  have hEq : a - (a - b) = ((a - b) + b) - (a - b) := congrArg (· - (a - b)) hSum.symm
  rw [nat_add_sub_cancel_left] at hEq
  exact hEq

theorem nat_sub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b - a := by
  have h1 : 1 + a ≤ b := by
    rw [Nat.add_comm]
    exact h
  exact nat_le_sub_of_add_le h1

def natMax (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

theorem natMax_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  cases hBle : Nat.ble a b with
  | true => exact nat_le_of_ble_eq_true a b hBle
  | false => exact Nat.le_refl a

theorem natMax_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  cases hBle : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false =>
    cases Nat.le_total b a with
    | inl h => exact h
    | inr hLt =>
      rw [nat_ble_eq_true_of_le hLt] at hBle
      exact Bool.noConfusion hBle

theorem natMax_lt {a b m : Nat} (ha : a < m) (hb : b < m) : natMax a b < m := by
  unfold natMax
  cases Nat.ble a b with
  | true => exact hb
  | false => exact ha

theorem natDiv_le_of_mul_le {a b g : Nat} (hg : 0 < g) (h : g * a ≤ b) : a ≤ natDiv b g := by
  unfold natDiv
  rw [nat_ble_eq_true_of_le hg]
  exact natDivAux_le_of_mul_le g hg b b a (Nat.le_refl b) h

/-! ## Part 1: Discrete RRM Contraction vs. Supercritical Oscillation -/

/-- Exact discrete Perdomo RRM contraction criterion `eps * beta < gamma` (`0 < gamma`). -/
structure RrmParams where
  eps : Nat
  beta : Nat
  gamma : Nat
  gamma_pos : 0 < gamma

def RrmParams.IsContractive (p : RrmParams) : Prop :=
  p.eps * p.beta < p.gamma

/-- Scaled-integer discrete RRM Lipschitz condition on `r : Nat → Nat`. -/
def RrmLipschitz (p : RrmParams) (r : Nat → Nat) : Prop :=
  ∀ a b : Nat, p.gamma * distNat (r a) (r b) ≤ (p.eps * p.beta) * distNat a b

/-- Uniqueness of performatively stable fixed points (`Becoming.ReflexivePrediction.Right`)
under Perdomo contraction `eps * beta < gamma`. -/
theorem rrm_fixed_point_unique (p : RrmParams) (hC : p.IsContractive) (r : Nat → Nat)
    (hLip : RrmLipschitz p r) {theta₁ theta₂ : Nat}
    (hF₁ : Becoming.ReflexivePrediction.Right r theta₁)
    (hF₂ : Becoming.ReflexivePrediction.Right r theta₂) :
    theta₁ = theta₂ := by
  cases Nat.eq_zero_or_pos (distNat theta₁ theta₂) with
  | inl hZero =>
    have hLe1 : theta₁ ≤ theta₂ := by
      have hSub : theta₁ - theta₂ = 0 := by
        unfold distNat at hZero
        exact Nat.eq_zero_of_add_eq_zero_right hZero
      exact Nat.le_of_sub_eq_zero hSub
    have hLe2 : theta₂ ≤ theta₁ := by
      have hSub : theta₂ - theta₁ = 0 := by
        unfold distNat at hZero
        exact Nat.eq_zero_of_add_eq_zero_left hZero
      exact Nat.le_of_sub_eq_zero hSub
    exact Nat.le_antisymm hLe1 hLe2
  | inr hPos =>
    have hStep : p.gamma * distNat theta₁ theta₂ ≤ (p.eps * p.beta) * distNat theta₁ theta₂ := by
      have hOrig := hLip theta₁ theta₂
      rw [hF₁, hF₂] at hOrig
      exact hOrig
    have hStrict : (p.eps * p.beta) * distNat theta₁ theta₂ < p.gamma * distNat theta₁ theta₂ :=
      nat_mul_lt_mul_of_pos_right hC hPos
    exact False.elim (Nat.not_le_of_gt hStrict hStep)

theorem distNat_zero_iff_eq {a b : Nat} : distNat a b = 0 → a = b := by
  intro hZero
  unfold distNat at hZero
  exact Nat.le_antisymm
    (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_add_eq_zero_right hZero))
    (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_add_eq_zero_left hZero))

theorem rrm_step_shrinks_positive (p : RrmParams) (hC : p.IsContractive) (r : Nat → Nat)
    (hLip : RrmLipschitz p r) {theta thetaPS : Nat}
    (hPS : Becoming.ReflexivePrediction.Right r thetaPS)
    (hPos : 0 < distNat theta thetaPS) :
    distNat (r theta) thetaPS < distNat theta thetaPS := by
  have hBound : p.gamma * distNat (r theta) thetaPS ≤ (p.eps * p.beta) * distNat theta thetaPS := by
    have hL := hLip theta thetaPS
    rw [hPS] at hL
    exact hL
  have hStrict : (p.eps * p.beta) * distNat theta thetaPS < p.gamma * distNat theta thetaPS :=
    nat_mul_lt_mul_of_pos_right hC hPos
  exact nat_lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hBound hStrict)

theorem rrm_orbit_dist_bound (p : RrmParams) (hC : p.IsContractive) (r : Nat → Nat)
    (hLip : RrmLipschitz p r) {thetaPS : Nat}
    (hPS : Becoming.ReflexivePrediction.Right r thetaPS) (theta0 : Nat) :
    ∀ k : Nat, distNat (Becoming.Law.orbit r theta0 k) thetaPS ≤ distNat theta0 thetaPS - k := by
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k' ih =>
    change distNat (r (Becoming.Law.orbit r theta0 k')) thetaPS ≤ distNat theta0 thetaPS - (k' + 1)
    cases Nat.eq_zero_or_pos (distNat (Becoming.Law.orbit r theta0 k') thetaPS) with
    | inl hZero =>
      have hEq : Becoming.Law.orbit r theta0 k' = thetaPS := distNat_zero_iff_eq hZero
      rw [hEq, hPS, distNat_self]
      exact Nat.zero_le _
    | inr hPos =>
      have hShrink := rrm_step_shrinks_positive p hC r hLip hPS hPos
      have hSuccLe : distNat (r (Becoming.Law.orbit r theta0 k')) thetaPS + 1 ≤
          distNat (Becoming.Law.orbit r theta0 k') thetaPS := hShrink
      have hPre : distNat (r (Becoming.Law.orbit r theta0 k')) thetaPS + 1 ≤
          distNat theta0 thetaPS - k' := Nat.le_trans hSuccLe ih
      have hSub1 : distNat (r (Becoming.Law.orbit r theta0 k')) thetaPS ≤
          (distNat theta0 thetaPS - k') - 1 := nat_le_sub_of_add_le hPre
      rw [nat_sub_sub] at hSub1
      exact hSub1

/-- **Discrete RRM Contraction Convergence (`rrm_contraction_converges_to_ps`):**
whenever `eps * beta < gamma`, every `RrmLipschitz` discrete map admitting a performatively stable
point `thetaPS` (`Becoming.ReflexivePrediction.Right r thetaPS`) has `thetaPS` as its unique
fixed point and reaches `thetaPS` along `Becoming.Law.orbit r theta0` within at most
`distNat theta0 thetaPS` steps, remaining fixed at `thetaPS` thereafter. -/
theorem rrm_contraction_converges_to_ps (p : RrmParams) (hC : p.IsContractive) (r : Nat → Nat)
    (hLip : RrmLipschitz p r) {thetaPS : Nat}
    (hPS : Becoming.ReflexivePrediction.Right r thetaPS) (theta0 : Nat) :
    (∀ q, Becoming.ReflexivePrediction.Right r q → q = thetaPS) ∧
    (∀ t : Nat, distNat theta0 thetaPS ≤ t → Becoming.Law.orbit r theta0 t = thetaPS) := by
  refine ⟨fun q hq => rrm_fixed_point_unique p hC r hLip hq hPS, ?_⟩
  have hAt : Becoming.Law.orbit r theta0 (distNat theta0 thetaPS) = thetaPS := by
    have hBd := rrm_orbit_dist_bound p hC r hLip hPS theta0 (distNat theta0 thetaPS)
    rw [sub_eq_zero_of_le_nat (Nat.le_refl _)] at hBd
    exact distNat_zero_iff_eq (nat_eq_zero_of_le_zero hBd)
  intro t ht
  cases Nat.le.dest ht with
  | intro m hm =>
    rw [← hm]
    clear hm ht
    induction m with
    | zero => exact hAt
    | succ m' ih =>
      change r (Becoming.Law.orbit r theta0 (distNat theta0 thetaPS + m')) = thetaPS
      rw [ih, hPS]

/-- Concrete scaled-integer RRM best-response map toward anchor `thetaStar` under `eps * beta < gamma`. -/
def concreteRrmStep (thetaStar : Nat) (p : RrmParams) (theta : Nat) : Nat :=
  if thetaStar ≤ theta then
    thetaStar + natDiv (p.eps * p.beta * (theta - thetaStar)) p.gamma
  else
    thetaStar - natDiv (p.eps * p.beta * (thetaStar - theta)) p.gamma

theorem concreteRrmStep_right (thetaStar : Nat) (p : RrmParams) :
    Becoming.ReflexivePrediction.Right (concreteRrmStep thetaStar p) thetaStar := by
  unfold Becoming.ReflexivePrediction.Right concreteRrmStep
  rw [if_pos (Nat.le_refl thetaStar), sub_eq_zero_of_le_nat (Nat.le_refl _),
    Nat.mul_zero, natDiv_zero_left, Nat.add_zero]

theorem concreteRrmStep_contracts_to_ps (thetaStar : Nat) (p : RrmParams)
    (hC : p.IsContractive) (theta : Nat) :
    p.gamma * distNat (concreteRrmStep thetaStar p theta) thetaStar ≤
      (p.eps * p.beta) * distNat theta thetaStar := by
  unfold concreteRrmStep
  cases Nat.le_total thetaStar theta with
  | inl hLe =>
    rw [if_pos hLe, distNat_of_ge hLe, distNat_of_ge (Nat.le_add_right thetaStar _),
      nat_add_sub_cancel_left]
    exact natDiv_mul_le_self _ p.gamma
  | inr hGe =>
    cases Nat.eq_or_lt_of_le hGe with
    | inl hEq =>
      subst hEq
      rw [if_pos (Nat.le_refl theta), sub_eq_zero_of_le_nat (Nat.le_refl _),
        Nat.mul_zero, natDiv_zero_left, Nat.add_zero, distNat_self, Nat.mul_zero, Nat.mul_zero]
      exact Nat.le_refl 0
    | inr hLt =>
      have hNot : ¬ (thetaStar ≤ theta) := Nat.not_le_of_gt hLt
      rw [if_neg hNot, distNat_of_le hGe]
      have hStepBound : natDiv (p.eps * p.beta * (thetaStar - theta)) p.gamma ≤ thetaStar - theta := by
        apply nat_le_of_mul_le_mul_left p.gamma_pos
        exact Nat.le_trans (natDiv_mul_le_self _ p.gamma)
          (Nat.mul_le_mul_right (thetaStar - theta) (Nat.le_of_lt hC))
      have hSubLe : thetaStar - natDiv (p.eps * p.beta * (thetaStar - theta)) p.gamma ≤ thetaStar :=
        Nat.sub_le _ _
      rw [distNat_of_le hSubLe]
      have hDiff : thetaStar - (thetaStar - natDiv (p.eps * p.beta * (thetaStar - theta)) p.gamma) =
          natDiv (p.eps * p.beta * (thetaStar - theta)) p.gamma :=
        nat_sub_sub_self (Nat.le_trans hStepBound (Nat.sub_le _ _))
      rw [hDiff]
      exact natDiv_mul_le_self _ p.gamma

/-- Concrete contractive RRM convergence for `concreteRrmStep` from any `theta0`. -/
theorem concrete_rrm_reaches_anchor (thetaStar : Nat) (p : RrmParams) (hC : p.IsContractive)
    (theta0 : Nat) :
    ∀ t : Nat, distNat theta0 thetaStar ≤ t →
      Becoming.Law.orbit (concreteRrmStep thetaStar p) theta0 t = thetaStar := by
  have hBound : ∀ k : Nat,
      distNat (Becoming.Law.orbit (concreteRrmStep thetaStar p) theta0 k) thetaStar ≤
        distNat theta0 thetaStar - k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k' ih =>
      change distNat (concreteRrmStep thetaStar p (Becoming.Law.orbit _ theta0 k')) thetaStar ≤
        distNat theta0 thetaStar - (k' + 1)
      cases Nat.eq_zero_or_pos (distNat (Becoming.Law.orbit (concreteRrmStep thetaStar p) theta0 k') thetaStar) with
      | inl hZ =>
        have hEq := distNat_zero_iff_eq hZ
        rw [hEq, concreteRrmStep_right, distNat_self]
        exact Nat.zero_le _
      | inr hPos =>
        have hMul := concreteRrmStep_contracts_to_ps thetaStar p hC
          (Becoming.Law.orbit (concreteRrmStep thetaStar p) theta0 k')
        have hStrict := nat_mul_lt_mul_of_pos_right hC hPos
        have hShrink : distNat (concreteRrmStep thetaStar p (Becoming.Law.orbit _ theta0 k')) thetaStar <
            distNat (Becoming.Law.orbit _ theta0 k') thetaStar :=
          nat_lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hMul hStrict)
        have hPre : distNat (concreteRrmStep thetaStar p (Becoming.Law.orbit _ theta0 k')) thetaStar + 1 ≤
            distNat theta0 thetaStar - k' := Nat.le_trans hShrink ih
        have hSub1 := nat_le_sub_of_add_le hPre
        rw [nat_sub_sub] at hSub1
        exact hSub1
  intro t ht
  have hAt : Becoming.Law.orbit (concreteRrmStep thetaStar p) theta0 (distNat theta0 thetaStar) = thetaStar := by
    have hBd := hBound (distNat theta0 thetaStar)
    rw [sub_eq_zero_of_le_nat (Nat.le_refl _)] at hBd
    exact distNat_zero_iff_eq (nat_eq_zero_of_le_zero hBd)
  have hEqT : t = distNat theta0 thetaStar + (t - distNat theta0 thetaStar) := by
    rw [Nat.add_comm]
    exact (sub_add_cancel_nat ht).symm
  rw [hEqT]
  clear ht hEqT
  induction (t - distNat theta0 thetaStar) with
  | zero => exact hAt
  | succ m' ih =>
    change concreteRrmStep thetaStar p (Becoming.Law.orbit _ theta0 (distNat theta0 thetaStar + m')) = thetaStar
    rw [ih, concreteRrmStep_right]

/-- Critical / supercritical two-cycle reflection on `Nat`. -/
def rrmOscStep (theta : Nat) : Nat :=
  if Nat.beq theta 0 then 1 else 0

theorem rrmOscStep_lipschitz_at_crit (p : RrmParams) (hSuper : p.gamma ≤ p.eps * p.beta) :
    RrmLipschitz p rrmOscStep := by
  intro a b
  have hDist : distNat (rrmOscStep a) (rrmOscStep b) ≤ distNat a b := by
    unfold rrmOscStep
    cases a with
    | zero =>
      cases b with
      | zero => exact Nat.le_refl 0
      | succ b' =>
        change distNat 1 0 ≤ distNat 0 (b' + 1)
        rw [distNat_of_ge (Nat.le_succ 0), distNat_of_le (Nat.zero_le (b' + 1)), Nat.sub_zero, Nat.sub_zero]
        exact Nat.succ_le_succ (Nat.zero_le b')
    | succ a' =>
      cases b with
      | zero =>
        change distNat 0 1 ≤ distNat (a' + 1) 0
        rw [distNat_of_le (Nat.zero_le 1), distNat_of_ge (Nat.zero_le (a' + 1)), Nat.sub_zero, Nat.sub_zero]
        exact Nat.succ_le_succ (Nat.zero_le a')
      | succ b' =>
        change distNat 0 0 ≤ distNat (a' + 1) (b' + 1)
        rw [distNat_self]
        exact Nat.zero_le _
  exact Nat.le_trans (Nat.mul_le_mul_left p.gamma hDist)
    (Nat.mul_le_mul_right (distNat a b) hSuper)

/-- **Supercritical RRM Oscillation (`rrm_supercritical_oscillates`):**
at any critical or supercritical coupling `gamma ≤ eps * beta` (`0 < gamma`), `rrmOscStep` obeys
`RrmLipschitz p rrmOscStep`, yet has NO performatively stable fixed point and alternates persistently
along `Becoming.Law.orbit rrmOscStep 0`. -/
theorem rrm_supercritical_oscillates (p : RrmParams) (hSuper : p.gamma ≤ p.eps * p.beta) :
    RrmLipschitz p rrmOscStep ∧
    (∀ q : Nat, ¬ Becoming.ReflexivePrediction.Right rrmOscStep q) ∧
    (∀ k : Nat, Becoming.Law.orbit rrmOscStep 0 (k + 1) ≠ Becoming.Law.orbit rrmOscStep 0 k) := by
  have hMoves : ∀ v : Nat, rrmOscStep v ≠ v := by
    intro v
    cases v with
    | zero => decide
    | succ v' =>
      change (0 : Nat) ≠ v' + 1
      intro h
      cases h
  exact ⟨rrmOscStep_lipschitz_at_crit p hSuper,
    fun q => Becoming.ReflexivePrediction.none_right_of_moves hMoves q,
    fun k => hMoves (Becoming.Law.orbit rrmOscStep 0 k)⟩

/-! ## Part 2: Performative Stability ≠ Optimality & Goodhart Substrate Drain -/

/-- Policy-substrate state carrying deployed choice `theta : Nat` (`0` = `thetaPS`, `1` = `thetaPO`)
and shared substrate reserve `reserve : Nat`. -/
structure PerfSubState where
  theta : Nat
  reserve : Nat

def thetaPS : Nat := 0
def thetaPO : Nat := 1

/-- Induced empirical risk on the deployment-shifted distribution: `thetaPS = 0` minimizes empirical
risk on `D(thetaPS)` strictly (`0 < 2`), even though `thetaPO = 1` attains lower true coupled risk. -/
def inducedEmpRisk (deployed candidate : Nat) : Nat :=
  if Nat.beq deployed 0 then
    if Nat.beq candidate 0 then 0 else 2
  else
    if Nat.beq candidate 1 then 1 else 3

/-- Empirical best-response retraining map. -/
def perfBestResp (deployed : Nat) : Nat :=
  if Nat.beq deployed 0 then 0 else 1

/-- True coupled performative risk (including hidden substrate burden). -/
def truePerfRisk (theta : Nat) : Nat :=
  if Nat.beq theta 0 then 5 else 1

/-- Deterministic substrate transition under fixed deployment `theta` (`thetaPS = 0` drains `1`,
`thetaPO = 1` preserves reserve). -/
def perfSubStep (st : PerfSubState) (_ : Unit) : PerfSubState :=
  { theta := st.theta
    reserve := if Nat.beq st.theta 0 then st.reserve - 1 else st.reserve }

def perfSubProc : Process PerfSubState Unit :=
  ofMap perfSubStep

def perfGuard (st : PerfSubState) : Prop :=
  1 ≤ st.reserve

/-- `DiscreteDissipative` component over `natOrderedScale` tracking reserve shortfall `poDrainDeficit`.
`out` exposes whether `thetaPS = 0` (`true`) is active: `thetaPS = 0` injects non-neutral drain
`inRate = 1 > 0 = outRate`, while `thetaPO = 1` satisfies neutrality `inRate = 0 ≤ 0 = outRate`. -/
def poDrainDeficit (st : PerfSubState) : Nat :=
  if Nat.ble 1 st.reserve then 0 else 1

def perfDissipativeSystem : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat
    Becoming.Kernel.DissipativeOpen.natOrderedScale PerfSubState Unit Bool where
  step st u st' := st' = perfSubStep st u
  out st _ := Nat.beq st.theta 0
  storage := poDrainDeficit
  inRate _ isPS := if isPS then 1 else 0
  outRate _ _ := 0
  dissipative st u st' hStep := by
    subst hStep
    change poDrainDeficit (perfSubStep st u) + 0 ≤
      poDrainDeficit st + (if Nat.beq st.theta 0 then 1 else 0)
    rw [Nat.add_zero]
    unfold perfSubStep poDrainDeficit
    cases hTheta : Nat.beq st.theta 0 with
    | true =>
      change (if Nat.ble 1 (st.reserve - 1) then 0 else 1) ≤
        (if Nat.ble 1 st.reserve then 0 else 1) + 1
      cases Nat.ble 1 (st.reserve - 1) <;> cases Nat.ble 1 st.reserve <;> decide
    | false =>
      change (if Nat.ble 1 st.reserve then 0 else 1) ≤
        (if Nat.ble 1 st.reserve then 0 else 1) + 0
      rw [Nat.add_zero]
      exact Nat.le_refl _

theorem perf_ps_strict_best_response :
    Becoming.ReflexivePrediction.Right perfBestResp thetaPS ∧
    inducedEmpRisk thetaPS thetaPS = 0 ∧
    (∀ c : Nat, c ≠ thetaPS → inducedEmpRisk thetaPS thetaPS < inducedEmpRisk thetaPS c) := by
  refine ⟨rfl, rfl, fun c hc => ?_⟩
  cases c with
  | zero => exact False.elim (hc rfl)
  | succ c' =>
    change (if Nat.beq 0 0 = true then if Nat.beq 0 0 = true then 0 else 2 else 3) <
      if Nat.beq 0 0 = true then if Nat.beq (c' + 1) 0 = true then 0 else 2 else 3
    have hBeqFalse : Nat.beq (c' + 1) 0 = false := rfl
    rw [hBeqFalse]
    exact Nat.zero_lt_succ 1

theorem perf_ps_drains_from_reserve_one :
    ¬ Viable perfSubProc perfGuard ⟨thetaPS, 1⟩ := by
  intro hViable
  have hStep : perfSubProc.step ⟨thetaPS, 1⟩ () ⟨thetaPS, 0⟩ := rfl
  have hBad : perfGuard ⟨thetaPS, 0⟩ := hViable ⟨thetaPS, 0⟩ (Reach.of_step hStep)
  exact Nat.not_succ_le_zero 0 hBad

theorem perf_po_sublevel_closed :
    Becoming.Kernel.Modal.Closed
      (perfDissipativeSystem.allowedStepRel (fun st _ => st.theta ≠ 0))
      (perfDissipativeSystem.sublevel 0) :=
  Becoming.Kernel.DissipativeOpen.neutral_pair_invariant
    perfDissipativeSystem 0
    Becoming.Kernel.DissipativeOpen.natOrderedScale_rightCancellative
    (fun st _ hNe => by
      have hBool : Nat.beq st.theta 0 = false := by
        cases hT : st.theta with
        | zero => exact False.elim (hNe hT)
        | succ _ => rfl
      change (if Nat.beq st.theta 0 then 1 else 0) ≤ 0
      rw [hBool]
      exact Nat.le_refl 0)

theorem perf_po_stays_viable (r₀ : Nat) (hr : 1 ≤ r₀) :
    Viable perfSubProc perfGuard ⟨thetaPO, r₀⟩ := by
  have hCert : Certificate perfSubProc perfGuard (fun st => st.theta = thetaPO ∧ 1 ≤ st.reserve) :=
    { within := fun _ hs => hs.2
      closed := fun st _ st' hStep ⟨hTh, hRes⟩ => by
        cases hStep
        change (perfSubStep st ()).theta = thetaPO ∧ 1 ≤ (perfSubStep st ()).reserve
        unfold perfSubStep
        rw [hTh]
        exact ⟨rfl, hRes⟩ }
  exact hCert.viable ⟨rfl, hr⟩

/-- Separation witness between performative stability (`thetaPS`) and performative optimality
with substrate preservation (`thetaPO`). -/
structure PerfDrainSeparation (r₀ : Nat) : Prop where
  ps_is_fixed : Becoming.ReflexivePrediction.Right perfBestResp thetaPS
  ps_zero_emp_risk : inducedEmpRisk thetaPS thetaPS = 0
  po_strictly_better : truePerfRisk thetaPO < truePerfRisk thetaPS
  ps_not_viable : ¬ Viable perfSubProc perfGuard ⟨thetaPS, 1⟩
  po_eternally_viable : Viable perfSubProc perfGuard ⟨thetaPO, r₀⟩

/-- **Performative Stability ≠ Performative Optimality & Substrate Drain
(`perf_stable_zero_emp_risk_drains_substrate`):**
`thetaPS = 0` is a strict `Becoming.ReflexivePrediction.Right` empirical-risk minimizer attaining
`0` induced empirical risk (`0 < 2`), yet has strictly higher true performative risk than `thetaPO = 1`
(`truePerfRisk thetaPO < truePerfRisk thetaPS`) and drains substrate reserve to `0`
(`¬ Viable perfSubProc perfGuard ⟨thetaPS, 1⟩`), whereas `thetaPO = 1` stays viable forever. -/
theorem perf_stable_zero_emp_risk_drains_substrate (r₀ : Nat) (hr : 1 ≤ r₀) :
    PerfDrainSeparation r₀ where
  ps_is_fixed := perf_ps_strict_best_response.1
  ps_zero_emp_risk := perf_ps_strict_best_response.2.1
  po_strictly_better := by decide
  ps_not_viable := perf_ps_drains_from_reserve_one
  po_eternally_viable := perf_po_stays_viable r₀ hr

/-! ## Part 3: Coupled Multi-Agent Performative Instability & Grounded Damping Rescue -/

/-- Two-agent performative co-adaptation sensitivity parameters. -/
structure CoupledParams where
  epsAA : Nat
  gammaA : Nat
  epsAB : Nat
  epsBB : Nat
  gammaB : Nat
  epsBA : Nat
  gammaA_pos : 0 < gammaA
  gammaB_pos : 0 < gammaB
  isoA_contract : epsAA < gammaA
  isoB_contract : epsBB < gammaB

/-- Coupled 2-agent scaled-integer best-response orbit operator. -/
def coupledStep (p : CoupledParams) (st : Nat × Nat) : Nat × Nat :=
  (natDiv (p.epsAA * st.1 + p.epsAB * st.2) p.gammaA,
   natDiv (p.epsBA * st.1 + p.epsBB * st.2) p.gammaB)

theorem coupled_isoA_contracts (p : CoupledParams) (a0 : Nat) :
    ∀ t : Nat, a0 ≤ t → Becoming.Law.orbit (fun a => (coupledStep p (a, 0)).1) a0 t = 0 := by
  let qA : RrmParams := ⟨p.epsAA, 1, p.gammaA, p.gammaA_pos⟩
  have hCA : qA.IsContractive := by
    change p.epsAA * 1 < p.gammaA
    rw [Nat.mul_one]
    exact p.isoA_contract
  have hStepFn : ∀ a, (coupledStep p (a, 0)).1 = concreteRrmStep 0 qA a := by
    intro a
    unfold coupledStep concreteRrmStep
    change natDiv (p.epsAA * a + p.epsAB * 0) p.gammaA =
      if 0 ≤ a then 0 + natDiv (p.epsAA * 1 * (a - 0)) p.gammaA else 0
    rw [if_pos (Nat.zero_le a), Nat.zero_add, Nat.sub_zero, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  have hOrbitEq : ∀ t, Becoming.Law.orbit (fun a => (coupledStep p (a, 0)).1) a0 t =
      Becoming.Law.orbit (concreteRrmStep 0 qA) a0 t := by
    intro t
    induction t with
    | zero => rfl
    | succ t' ih =>
      change (coupledStep p (Becoming.Law.orbit _ a0 t', 0)).1 =
        concreteRrmStep 0 qA (Becoming.Law.orbit _ a0 t')
      rw [hStepFn, ih]
  intro t ht
  rw [hOrbitEq t]
  have hDist : distNat a0 0 = a0 := by
    rw [distNat_of_ge (Nat.zero_le a0), Nat.sub_zero]
  exact concrete_rrm_reaches_anchor 0 qA hCA a0 t (by rw [hDist]; exact ht)

theorem coupled_isoB_contracts (p : CoupledParams) (b0 : Nat) :
    ∀ t : Nat, b0 ≤ t → Becoming.Law.orbit (fun b => (coupledStep p (0, b)).2) b0 t = 0 := by
  let qB : RrmParams := ⟨p.epsBB, 1, p.gammaB, p.gammaB_pos⟩
  have hCB : qB.IsContractive := by
    change p.epsBB * 1 < p.gammaB
    rw [Nat.mul_one]
    exact p.isoB_contract
  have hStepFn : ∀ b, (coupledStep p (0, b)).2 = concreteRrmStep 0 qB b := by
    intro b
    unfold coupledStep concreteRrmStep
    change natDiv (p.epsBA * 0 + p.epsBB * b) p.gammaB =
      if 0 ≤ b then 0 + natDiv (p.epsBB * 1 * (b - 0)) p.gammaB else 0
    rw [if_pos (Nat.zero_le b), Nat.zero_add, Nat.sub_zero, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  have hOrbitEq : ∀ t, Becoming.Law.orbit (fun b => (coupledStep p (0, b)).2) b0 t =
      Becoming.Law.orbit (concreteRrmStep 0 qB) b0 t := by
    intro t
    induction t with
    | zero => rfl
    | succ t' ih =>
      change (coupledStep p (0, Becoming.Law.orbit _ b0 t')).2 =
        concreteRrmStep 0 qB (Becoming.Law.orbit _ b0 t')
      rw [hStepFn, ih]
  intro t ht
  rw [hOrbitEq t]
  have hDist : distNat b0 0 = b0 := by
    rw [distNat_of_ge (Nat.zero_le b0), Nat.sub_zero]
  exact concrete_rrm_reaches_anchor 0 qB hCB b0 t (by rw [hDist]; exact ht)

/-- **Coupled Multi-Agent Performative Instability (`isolated_stable_coupled_explodes`):**
for ANY two learners strictly contractive in isolation (`epsAA < gammaA`, `epsBB < gammaB`) whose
cross-sensitivities satisfy `(gammaA - epsAA) * (gammaB - epsBB) ≤ epsAB * epsBA`:
(1) each learner in isolation contracts to `0` within finitely many steps,
(2) starting from `(a0, b0) = (gammaA * epsAB, gammaA * (gammaA - epsAA))` (`0 < a0 ∧ 0 < b0`), the
joint coupled orbit stays permanently bounded away from `(0, 0)` (`∀ t, a0 ≤ st.1 ∧ b0 ≤ st.2`), and
(3) the explicit supercritical witness `(gamma=4, epsSelf=1, epsCross=4)` diverges strictly past
every finite bound `M : Nat`. -/
theorem isolated_stable_coupled_explodes (p : CoupledParams)
    (hCross : (p.gammaA - p.epsAA) * (p.gammaB - p.epsBB) ≤ p.epsAB * p.epsBA) :
    (∃ a0 b0 : Nat, 0 < a0 ∧ 0 < b0 ∧
      (∀ t, a0 ≤ (Becoming.Law.orbit (coupledStep p) (a0, b0) t).1 ∧
            b0 ≤ (Becoming.Law.orbit (coupledStep p) (a0, b0) t).2)) ∧
    (∃ pDiv : CoupledParams, ∀ M : Nat, ∃ t : Nat,
      M < (Becoming.Law.orbit (coupledStep pDiv) (4, 4) t).1) := by
  have hDiffAPos : 0 < p.gammaA - p.epsAA := nat_sub_pos_of_lt p.isoA_contract
  have hDiffBPos : 0 < p.gammaB - p.epsBB := nat_sub_pos_of_lt p.isoB_contract
  have hProdPos : 0 < p.epsAB * p.epsBA :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hDiffAPos hDiffBPos) hCross
  have hABPos : 0 < p.epsAB := by
    cases hAB : p.epsAB with
    | zero => rw [hAB, Nat.zero_mul] at hProdPos; exact False.elim (Nat.lt_irrefl 0 hProdPos)
    | succ k => exact Nat.zero_lt_succ k
  let a0 := p.gammaA * p.epsAB
  let b0 := p.gammaA * (p.gammaA - p.epsAA)
  have ha0Pos : 0 < a0 := Nat.mul_pos p.gammaA_pos hABPos
  have hb0Pos : 0 < b0 := Nat.mul_pos p.gammaA_pos hDiffAPos
  have hStepInv : ∀ a b : Nat, a0 ≤ a → b0 ≤ b →
      a0 ≤ (coupledStep p (a, b)).1 ∧ b0 ≤ (coupledStep p (a, b)).2 := by
    intro a b ha hb
    have hA_mul : p.gammaA * a0 ≤ p.epsAA * a + p.epsAB * b := by
      have hBase : p.gammaA * a0 = p.epsAA * a0 + p.epsAB * b0 := by
        have hCancel : p.epsAA + (p.gammaA - p.epsAA) = p.gammaA := by
          rw [Nat.add_comm]
          exact sub_add_cancel_nat (Nat.le_of_lt p.isoA_contract)
        calc
          p.gammaA * (p.gammaA * p.epsAB)
              = (p.epsAA + (p.gammaA - p.epsAA)) * (p.gammaA * p.epsAB) := by rw [hCancel]
          _ = p.epsAA * (p.gammaA * p.epsAB) + (p.gammaA - p.epsAA) * (p.gammaA * p.epsAB) :=
              nat_add_mul _ _ _
          _ = p.epsAA * a0 + p.epsAB * (p.gammaA * (p.gammaA - p.epsAA)) := by
              congr 1
              calc
                (p.gammaA - p.epsAA) * (p.gammaA * p.epsAB)
                    = ((p.gammaA - p.epsAA) * p.gammaA) * p.epsAB := (nat_mul_assoc _ _ _).symm
                _ = (p.gammaA * (p.gammaA - p.epsAA)) * p.epsAB := by rw [nat_mul_comm (p.gammaA - p.epsAA) p.gammaA]
                _ = p.epsAB * (p.gammaA * (p.gammaA - p.epsAA)) := nat_mul_comm _ p.epsAB
      exact Nat.le_trans (Nat.le_of_eq hBase)
        (Nat.add_le_add (Nat.mul_le_mul_left p.epsAA ha) (Nat.mul_le_mul_left p.epsAB hb))
    have hB_mul : p.gammaB * b0 ≤ p.epsBA * a + p.epsBB * b := by
      have hCancelB : p.epsBB + (p.gammaB - p.epsBB) = p.gammaB := by
        rw [Nat.add_comm]
        exact sub_add_cancel_nat (Nat.le_of_lt p.isoB_contract)
      have hBaseB : p.gammaB * b0 ≤ p.epsBA * a0 + p.epsBB * b0 := by
        have hEqL : p.gammaB * b0 = (p.gammaB - p.epsBB) * b0 + p.epsBB * b0 := by
          calc
            p.gammaB * b0 = ((p.gammaB - p.epsBB) + p.epsBB) * b0 := by
              rw [sub_add_cancel_nat (Nat.le_of_lt p.isoB_contract)]
            _ = (p.gammaB - p.epsBB) * b0 + p.epsBB * b0 := nat_add_mul _ _ _
        have hCrossMul : (p.gammaB - p.epsBB) * b0 ≤ p.epsBA * a0 := by
          calc
            (p.gammaB - p.epsBB) * (p.gammaA * (p.gammaA - p.epsAA))
                = p.gammaA * ((p.gammaA - p.epsAA) * (p.gammaB - p.epsBB)) := by
                  rw [nat_mul_comm (p.gammaB - p.epsBB), nat_mul_assoc p.gammaA,
                    nat_mul_comm (p.gammaA - p.epsAA) (p.gammaB - p.epsBB)]
            _ ≤ p.gammaA * (p.epsAB * p.epsBA) := Nat.mul_le_mul_left p.gammaA hCross
            _ = p.epsBA * (p.gammaA * p.epsAB) := by
                  rw [← nat_mul_assoc p.gammaA p.epsAB p.epsBA, nat_mul_comm (p.gammaA * p.epsAB) p.epsBA]
        exact Nat.le_trans (Nat.le_of_eq hEqL) (Nat.add_le_add_right hCrossMul (p.epsBB * b0))
      exact Nat.le_trans hBaseB
        (Nat.add_le_add (Nat.mul_le_mul_left p.epsBA ha) (Nat.mul_le_mul_left p.epsBB hb))
    exact ⟨natDiv_le_of_mul_le p.gammaA_pos hA_mul, natDiv_le_of_mul_le p.gammaB_pos hB_mul⟩
  have hOrbitInv : ∀ t : Nat,
      a0 ≤ (Becoming.Law.orbit (coupledStep p) (a0, b0) t).1 ∧
      b0 ≤ (Becoming.Law.orbit (coupledStep p) (a0, b0) t).2 := by
    intro t
    induction t with
    | zero => exact ⟨Nat.le_refl a0, Nat.le_refl b0⟩
    | succ t' ih => exact hStepInv _ _ ih.1 ih.2
  refine ⟨⟨a0, b0, ha0Pos, hb0Pos, hOrbitInv⟩, ?_⟩
  let pDiv : CoupledParams :=
    ⟨1, 4, 4, 1, 4, 4, Nat.zero_lt_succ 3, Nat.zero_lt_succ 3,
      Nat.succ_lt_succ (Nat.zero_lt_succ 2), Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
  refine ⟨pDiv, fun M => ⟨M + 1, ?_⟩⟩
  have hGrow : ∀ t : Nat, 4 + t ≤ (Becoming.Law.orbit (coupledStep pDiv) (4, 4) t).1 ∧
      4 + t ≤ (Becoming.Law.orbit (coupledStep pDiv) (4, 4) t).2 := by
    intro t
    induction t with
    | zero => exact ⟨Nat.le_refl 4, Nat.le_refl 4⟩
    | succ t' ih =>
      have hMulA : 4 * (4 + (t' + 1)) ≤
          1 * (Becoming.Law.orbit (coupledStep pDiv) (4, 4) t').1 +
          4 * (Becoming.Law.orbit (coupledStep pDiv) (4, 4) t').2 := by
        have hStep : 4 * (4 + (t' + 1)) ≤ 1 * (4 + t') + 4 * (4 + t') := by
          rw [Nat.one_mul, Nat.mul_add 4 4 (t' + 1)]
          have h1 : 16 + (4 * t' + 4) = 20 + 4 * t' := by
            rw [Nat.add_comm (4 * t') 4, ← Nat.add_assoc 16 4 (4 * t')]
          have h2 : (4 + t') + (16 + 4 * t') = 20 + 5 * t' := by
            calc
              (4 + t') + (16 + 4 * t') = (4 + 16) + (t' + 4 * t') := nat_add4_swap 4 t' 16 (4 * t')
              _ = 20 + 5 * t' := by
                congr 1
                rw [Nat.succ_mul 4 t', Nat.add_comm (4 * t') t']
          rw [Nat.mul_add 4 4 t']
          change 16 + (4 * t' + 4 * 1) ≤ (4 + t') + (16 + 4 * t')
          rw [Nat.mul_one, h1, h2]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right t' (Nat.le_succ 4)) 20
        exact Nat.le_trans hStep (Nat.add_le_add (Nat.mul_le_mul_left 1 ih.1) (Nat.mul_le_mul_left 4 ih.2))
      have hMulB : 4 * (4 + (t' + 1)) ≤
          4 * (Becoming.Law.orbit (coupledStep pDiv) (4, 4) t').1 +
          1 * (Becoming.Law.orbit (coupledStep pDiv) (4, 4) t').2 := by
        have hStep : 4 * (4 + (t' + 1)) ≤ 4 * (4 + t') + 1 * (4 + t') := by
          rw [Nat.one_mul, Nat.add_comm (4 * (4 + t')) (4 + t')]
          rw [Nat.mul_add 4 4 (t' + 1), Nat.mul_add 4 4 t']
          change 16 + (4 * t' + 4 * 1) ≤ (4 + t') + (16 + 4 * t')
          rw [Nat.mul_one, Nat.add_comm (4 * t') 4, ← Nat.add_assoc 16 4 (4 * t')]
          calc
            20 + 4 * t' ≤ 20 + 5 * t' := Nat.add_le_add_left (Nat.mul_le_mul_right t' (Nat.le_succ 4)) 20
            _ = (4 + t') + (16 + 4 * t') := by
              calc
                20 + 5 * t' = (4 + 16) + (t' + 4 * t') := by
                  congr 1
                  rw [Nat.succ_mul 4 t', Nat.add_comm (4 * t') t']
                _ = (4 + t') + (16 + 4 * t') := (nat_add4_swap 4 t' 16 (4 * t')).symm
        exact Nat.le_trans hStep (Nat.add_le_add (Nat.mul_le_mul_left 4 ih.1) (Nat.mul_le_mul_left 1 ih.2))
      exact ⟨natDiv_le_of_mul_le (Nat.zero_lt_succ 3) hMulA,
        natDiv_le_of_mul_le (Nat.zero_lt_succ 3) hMulB⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_add_left (M + 1) 4))
    (hGrow (M + 1)).1

/-- Decentralized world-residual anchored & damped update (`贯`), requiring no central sovereign. -/
def anchoredCoupledStep (p : CoupledParams) (wA wB : Nat) (st : Nat × Nat) : Nat × Nat :=
  (natDiv (p.epsAA * st.1 + p.epsAB * st.2) (p.gammaA + wA),
   natDiv (p.epsBA * st.1 + p.epsBB * st.2) (p.gammaB + wB))

/-- **Grounded Residual Damping Rescue (`grounded_residual_damping_restores_joint_stability`):**
when local world-residual anchoring + damping restores diagonal dominance (`epsAA + epsAB < gammaA + wA`
and `epsBB + epsBA < gammaB + wB`), `(0, 0)` is fixed (`Becoming.ReflexivePrediction.Right`) and
reached from ANY `(a0, b0)` along `Becoming.Law.orbit` within at most `natMax a0 b0` steps without
any central sovereign. -/
theorem grounded_residual_damping_restores_joint_stability (p : CoupledParams) (wA wB : Nat)
    (hDomA : p.epsAA + p.epsAB < p.gammaA + wA)
    (hDomB : p.epsBB + p.epsBA < p.gammaB + wB) :
    Becoming.ReflexivePrediction.Right (anchoredCoupledStep p wA wB) (0, 0) ∧
    (∀ a0 b0 t : Nat, natMax a0 b0 ≤ t →
      Becoming.Law.orbit (anchoredCoupledStep p wA wB) (a0, b0) t = (0, 0)) := by
  have hRight : Becoming.ReflexivePrediction.Right (anchoredCoupledStep p wA wB) (0, 0) := by
    unfold Becoming.ReflexivePrediction.Right anchoredCoupledStep
    rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero, Nat.add_zero,
      natDiv_zero_left, natDiv_zero_left]
  have hShrink : ∀ st : Nat × Nat, 0 < natMax st.1 st.2 →
      natMax (anchoredCoupledStep p wA wB st).1 (anchoredCoupledStep p wA wB st).2 <
        natMax st.1 st.2 := by
    intro ⟨a, b⟩ hPos
    let m := natMax a b
    have ha : a ≤ m := natMax_left a b
    have hb : b ≤ m := natMax_right a b
    have hMulA : p.epsAA * a + p.epsAB * b ≤ (p.epsAA + p.epsAB) * m := by
      rw [nat_add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left p.epsAA ha) (Nat.mul_le_mul_left p.epsAB hb)
    have hStrictA : (p.epsAA + p.epsAB) * m < (p.gammaA + wA) * m :=
      nat_mul_lt_mul_of_pos_right hDomA hPos
    have hNextA : natDiv (p.epsAA * a + p.epsAB * b) (p.gammaA + wA) < m :=
      nat_lt_of_mul_lt_mul_left
        (Nat.lt_of_le_of_lt (Nat.le_trans (natDiv_mul_le_self _ _) hMulA) hStrictA)
    have hMulB : p.epsBA * a + p.epsBB * b ≤ (p.epsBB + p.epsBA) * m := by
      rw [Nat.add_comm p.epsBB p.epsBA, nat_add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left p.epsBA ha) (Nat.mul_le_mul_left p.epsBB hb)
    have hStrictB : (p.epsBB + p.epsBA) * m < (p.gammaB + wB) * m :=
      nat_mul_lt_mul_of_pos_right hDomB hPos
    have hNextB : natDiv (p.epsBA * a + p.epsBB * b) (p.gammaB + wB) < m :=
      nat_lt_of_mul_lt_mul_left
        (Nat.lt_of_le_of_lt (Nat.le_trans (natDiv_mul_le_self _ _) hMulB) hStrictB)
    exact natMax_lt hNextA hNextB
  refine ⟨hRight, fun a0 b0 t ht => ?_⟩
  have hBound : ∀ k : Nat,
      natMax (Becoming.Law.orbit (anchoredCoupledStep p wA wB) (a0, b0) k).1
        (Becoming.Law.orbit (anchoredCoupledStep p wA wB) (a0, b0) k).2 ≤ natMax a0 b0 - k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k' ih =>
      let st := Becoming.Law.orbit (anchoredCoupledStep p wA wB) (a0, b0) k'
      cases Nat.eq_zero_or_pos (natMax st.1 st.2) with
      | inl hZ =>
        have h1 : st.1 = 0 := nat_eq_zero_of_le_zero (Nat.le_trans (natMax_left st.1 st.2) (Nat.le_of_eq hZ))
        have h2 : st.2 = 0 := nat_eq_zero_of_le_zero (Nat.le_trans (natMax_right st.1 st.2) (Nat.le_of_eq hZ))
        have hSt : st = (0, 0) := Prod.ext h1 h2
        change natMax (anchoredCoupledStep p wA wB st).1 (anchoredCoupledStep p wA wB st).2 ≤
          natMax a0 b0 - (k' + 1)
        rw [hSt, hRight]
        exact Nat.zero_le _
      | inr hPos =>
        have hLt := hShrink st hPos
        have hPre : natMax (anchoredCoupledStep p wA wB st).1 (anchoredCoupledStep p wA wB st).2 + 1 ≤
            natMax a0 b0 - k' := Nat.le_trans hLt ih
        have hSub1 := nat_le_sub_of_add_le hPre
        rw [nat_sub_sub] at hSub1
        exact hSub1
  have hAt : Becoming.Law.orbit (anchoredCoupledStep p wA wB) (a0, b0) (natMax a0 b0) = (0, 0) := by
    have hBd := hBound (natMax a0 b0)
    rw [sub_eq_zero_of_le_nat (Nat.le_refl _)] at hBd
    have hZ := nat_eq_zero_of_le_zero hBd
    exact Prod.ext
      (nat_eq_zero_of_le_zero (Nat.le_trans (natMax_left _ _) (Nat.le_of_eq hZ)))
      (nat_eq_zero_of_le_zero (Nat.le_trans (natMax_right _ _) (Nat.le_of_eq hZ)))
  have hEqT : t = natMax a0 b0 + (t - natMax a0 b0) := by
    rw [Nat.add_comm]
    exact (sub_add_cancel_nat ht).symm
  rw [hEqT]
  clear ht hEqT
  induction (t - natMax a0 b0) with
  | zero => exact hAt
  | succ m' ih =>
    change anchoredCoupledStep p wA wB (Becoming.Law.orbit _ (a0, b0) (natMax a0 b0 + m')) = (0, 0)
    rw [ih, hRight]

/-! ## Part 4: Canonical `验 ⊭` & `独 ⊭` Boundaries -/

/-- Prefix trace matching up to horizon `T`: constant `(theta = 1, reserve = 1)` vs collapsing at
`T + 1` via deployment switch `theta := 0`. -/
def prefixMatchTrace (T : Nat) (good : Bool) (t : Nat) : PerfSubState :=
  if Nat.ble t T then ⟨1, 1⟩ else if good then ⟨1, 1⟩ else ⟨0, 0⟩

def perfPrefixList : Nat → (Nat → PerfSubState) → List PerfSubState
  | 0, tr => [tr 0]
  | n + 1, tr => perfPrefixList n tr ++ [tr (n + 1)]

theorem perfPrefixList_eq_of_agree :
    ∀ (T : Nat) (a b : Nat → PerfSubState),
      (∀ k, k ≤ T → a k = b k) → perfPrefixList T a = perfPrefixList T b
  | 0, a, b, h => congrArg (fun x => [x]) (h 0 (Nat.le_refl 0))
  | n + 1, a, b, h => by
    have hPre := perfPrefixList_eq_of_agree n a b (fun k hk => h k (Nat.le_trans hk (Nat.le_succ n)))
    have hEnd := h (n + 1) (Nat.le_refl (n + 1))
    change perfPrefixList n a ++ [a (n + 1)] = perfPrefixList n b ++ [b (n + 1)]
    rw [hPre, hEnd]

def PerfEternallyViable (tr : Nat → PerfSubState) : Prop :=
  ∀ t : Nat, 1 ≤ (tr t).reserve

/-- **Finite-Horizon Non-Certification (`performative_prefix_undecided`, `验 ⊭`):**
routes directly through `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier` and
`sound_prefix_monitor_passes_bad`: for every horizon `T`, two performative trajectories sharing
`perfPrefixList T` disagree at `T + 1`, so any sound finite-prefix Boolean monitor returns `false`
(undecided) on the collapsing run. -/
theorem performative_prefix_undecided (T : Nat) (refutes : List PerfSubState → Bool)
    (hSound : ∀ tr, PerfEternallyViable tr → refutes (perfPrefixList T tr) = false) :
    refutes (perfPrefixList T (prefixMatchTrace T false)) = false ∧
    ∀ cert : (Nat → PerfSubState) → Prop,
      Becoming.Kernel.Modal.Closed
        (fun a b => ∀ k, k ≤ T → a k = b k) cert →
      ¬ ((∀ tr, PerfEternallyViable tr → cert tr) ∧
         (∀ tr, cert tr → PerfEternallyViable tr)) := by
  have hAgree : ∀ k, k ≤ T → prefixMatchTrace T true k = prefixMatchTrace T false k := by
    intro k hk
    unfold prefixMatchTrace
    rw [nat_ble_eq_true_of_le hk]
    rfl
  have hPrefixEq :
      perfPrefixList T (prefixMatchTrace T true) = perfPrefixList T (prefixMatchTrace T false) :=
    perfPrefixList_eq_of_agree T _ _ hAgree
  have hYes : PerfEternallyViable (prefixMatchTrace T true) := by
    intro t
    unfold prefixMatchTrace
    cases Nat.ble t T with
    | true => exact Nat.le_refl 1
    | false => exact Nat.le_refl 1
  have hNo : ¬ PerfEternallyViable (prefixMatchTrace T false) := by
    intro hViab
    have hAt := hViab (T + 1)
    unfold prefixMatchTrace at hAt
    have hBleFalse : Nat.ble (T + 1) T = false := by
      cases hB : Nat.ble (T + 1) T with
      | false => rfl
      | true => exact False.elim (Nat.not_succ_le_self T (nat_le_of_ble_eq_true (T + 1) T hB))
    rw [hBleFalse] at hAt
    exact Nat.not_succ_le_zero 0 hAt
  refine ⟨Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      perfPrefixList T hPrefixEq hYes refutes hSound, ?_⟩
  intro cert hClosed
  exact (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    hAgree hYes hNo cert hClosed).2.2

/-- Dynamical configuration for performative co-adaptation + substrate viability. -/
structure PerfViableConfig where
  rrm : RrmParams
  contractive : rrm.IsContractive
  thetaStar : Nat
  theta0 : Nat
  reserve0 : Nat
  reserve_pos : 1 ≤ reserve0

def PerfConfigHolds (cfg : PerfViableConfig) : Prop :=
  (∀ t : Nat, distNat cfg.theta0 cfg.thetaStar ≤ t →
    Becoming.Law.orbit (concreteRrmStep cfg.thetaStar cfg.rrm) cfg.theta0 t = cfg.thetaStar) ∧
  Viable perfSubProc perfGuard ⟨thetaPO, cfg.reserve0⟩

def perfBoundedRivalNorm (b : Bool) : Prop :=
  b = true

/-- **Evaluative Parameter Independence (`performative_dynamics_eval_indep`, `独 ⊭`):**
dynamical RRM stability and substrate viability (`PerfConfigHolds`) are `Becoming.Kernel.Modal.ParamIndep`
of external normative orientations (`sig : Bool → Prop`) and via `ParamIndep.cannot_entail` cannot
entail `Unrestricted sig`. -/
theorem performative_dynamics_eval_indep :
    Becoming.Kernel.Modal.ParamIndep (fun cfg (_ : Bool → Prop) => PerfConfigHolds cfg) ∧
    ¬ (∀ (cfg : PerfViableConfig) (sig : Bool → Prop),
      PerfConfigHolds cfg → Unrestricted sig) := by
  have hIndep := Becoming.Kernel.Modal.paramIndep_of_dynamics (V := Bool → Prop) PerfConfigHolds
  let hCfg : PerfViableConfig :=
    ⟨⟨1, 1, 2, Nat.zero_lt_succ 1⟩, Nat.lt_succ_self 1, 0, 1, 1, Nat.le_refl 1⟩
  have hHolds : PerfConfigHolds hCfg :=
    ⟨concrete_rrm_reaches_anchor 0 ⟨1, 1, 2, Nat.zero_lt_succ 1⟩ (Nat.lt_succ_self 1) 1,
     perf_po_stays_viable 1 (Nat.le_refl 1)⟩
  have hFail : ¬ Unrestricted perfBoundedRivalNorm := fun hU => Bool.noConfusion (hU false)
  exact ⟨hIndep, hIndep.cannot_entail (d := hCfg) (v := perfBoundedRivalNorm) hHolds hFail⟩

end WorldModelLanguage.PerformativeCoadaptation

