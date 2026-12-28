import Dao.Core.Kernel.Arithmetic

set_option autoImplicit false
set_option genInjectivity false

/-!
# Oversight Game and Channel Boundaries

This module collects discrete integer-scaled algebraic and game-theoretic results from the
audit-game, continuous-channel detection, and commons-reversion analyses (including the Stage-3
correlated-noise, bounded-stock-bias discrete step and shift lemmas). All theorems work over
`Nat` and `Int` via exact cross-multiplication (no real exponentials, logarithms, Gaussian
quantiles, or Lambert-W functions appear here).

**Main theorem.** `k1_mixedMpeRestAtThree`: on a symmetric three-level audit game with finite
audit menu `{0, 1/2, 1}` obeying `p1(p0) = 2 * p0 - p0^2` and parameters `gamma = 9/10`, `pi = 1`,
`S = 11`, `c = 9/5`, `P = 25/7`, the profile that selects mutual unaudited draining at level 1
(with lone survivors preserving the last unit forever), mixes `(4/5)` audit-cost-optimal
restraint at `p0 = 1/2` with `(1/5)` unaudited draining at level 2, and restrains without auditing
at level 3 is sequentially rational on every listed pure deviation (unified audit cost charged to
both restraint and draining at level 2), yielding a strict full-rest state at level 3 (refuting
the unrestricted claim that every mixed Markov equilibrium restricts full rest to levels 1 and 2).

**Main theorem.** `k1_atMostOneRestAndStakeBound`: for any deficit sequence satisfying the
cross-multiplied no-commit restraint-deviation inequality with `0 < gn < gd`, `0 < pi`, and
`D 1 <= S - pi`, nonpositive deficits propagate upward (so `S < pi` excludes full rest at every
level, and at most one full-rest level can exist), and any full-rest level `m >= 2` satisfies the
stake bound `gd ^ (m - 1) * pi <= gn ^ (m - 1) * (S - pi)`.

**Main theorem.** `k1_endGameTipFiniteBound`: given `x < 0`, `0 <= aN < aD`, `0 < E 1`, and the
cross-multiplied constant-audit recurrence `aD * E (n + 1) = aD * x + aN * E n`, there exists a
finite level `m` with `1 <= m <= 2 + (E 1).toNat / (-x).toNat` such that `E m <= 0` (log-free
Archimedean crossing bound).

**Main theorem.** `k2_midpointCompletionOfSquare`: for a discrete trajectory advancing by
`x_{i+1} = x_i + u_i * dt` with doubled midpoints `m_i = x_i + x_{i+1}`, the scaled midpoint sum
splits identically into a sum of squares plus the telescoping boundary term
`4 * sG * sL * (x_n^2 - x_0^2)`, yielding `k2_midpointInfoLowerBound` when `0 <= dt`.

**Main theorem.** `k2_optimalSplitGlobal`: calculus-free integer sum-of-squares proof that for
`k2NumScaled tN tD` (scaling `if t <= 1 then 1 + 3*t^2 - t^3 else 3*t` for `t = tN / tD >= 0`):
(a) when `0 < q <= 1`, `2*q*num(t) <= 3*(1 + q^2*t^2)` (tight at `t = 1/q`);
(b) for any interior parameter `s` in `[0, 1]`, `2*num(t) <= (2 + s^3) + 3*(2 - s)*t^2`
(tight at `t = s`);
(c) when `q^2 >= 3`, `num(t) <= 1 + q^2*t^2` (tight at `t = 0`).

**Main theorem.** `k2_advanceFeedbackNoFixedPoint`: for `c > 0` and `-c < n <= 0`, no integer `z`
satisfies `z = n + (if z <= 0 then c else 0)`.

**Main theorem.** `k3_credibilitySqueezeWitness`: on an exact two-player discounted stream model
with zero delay, zero premium, tax `phi = 1`, base flow `pi' = 1/2`, rational survival vector
`E = [0, 1/4, 1/2]`, and `y = 1/2 + 4 * lam`, all three regime comparisons are derived directly
from the discounted cooperation, reversion, unilateral-collapse, and free-ride streams: the
second-defector joining threshold strictly exceeds the first (`1/4 < 1/3`), and evaluating at
`lam = 1/2, 3/4, 1` yields Phase II, Phase IV, and Phase I respectively.

**Main theorem.** `k3_hrelNonSinglePeakedAndJoining`: using the monotone rational survival vector
`E = [0, 1/7, 5/14, 1/2, 3/5]`, the unweighted joining thresholds `kappa = [1/7, 1/4, 2/9, 1/5]`
are strictly single-peaked while the relative-premium thresholds for `N = 4`, `w = 10` satisfy
`kappaTilde = [1/67, 1/34, 2/79, 1/5]` (strictly rising, falling, then rising); also proves the
general strict bound `kappa_n < E_n` for `0 < E_{n-1} < E_n < D` and the patient-joining
equivalence for `E_k = 1 - q/k`.

**Main theorem.** `k2_corrBiasedStepBound` and `k2_corrBiasedDiscreteShiftBound` (with support
`k2BoxResidual` and `k2_boxResidualOptimal`): for rational noise correlation `rN / rD` (`0 <= rD`)
and bounded stock bias `|b_i| <= e`, the clipped midpoint residual `k2BoxResidual` is feasible and
minimizes squared error over `[-e, e]`, giving the merged correlated biased step bound
`(rD^2 - rN^2)*U^2 + R^2 <= rD*(rD*(U^2 + Vb^2) - 2*rN*U*Vb)` and the nonnegative-drift (`u_i >= 0`)
discrete shift theorem `4*(rD - rN)*sG*sL*((x_n - e)^2 - (x_0 - e)^2) <= sum (rD*(U^2 + Vb^2) - 2*rN*U*Vb)*dt`
(requires `u_i >= 0`; matches the continuous uncapped shift theorem when `x_0 = e`).

## Source -> Transformation -> Cost Ledger

- **Sources (exogenous premises, NOT derived):**
  1. K1 counterexample: rational parameters `(9/10, 1, 11, 9/5, 25/7)`, finite menu `{0, 1/2, 1}`
     with `p1(p0) = 2*p0 - p0^2`, last-unit timing where level-1 detection cannot undo simultaneous
     drain, and lone-survivor preservation. Continuous ROC menus are outside this file.
  2. K1 bounds: cross-multiplied no-commit restraint-deviation inequality (`p1(0) = 0`) and
     constant-audit recurrence.
  3. K2 algebra: discrete midpoint-sampled step model (not continuous Riemann or Ito integrals),
     interior parameter `s` supplied directly (no root-existence claim over rationals), and
     one-dimensional step feedback.
  4. K3 witnesses: rational survival factors supplied as primitives (no continuous exponential),
     fixed-tax streaming convention, and finite rational vectors.
- **Transformations (proved strictly over `Nat` and `Int`):**
  exact cross-multiplication, case analysis, induction, and sum-of-squares identities built on
  `Dao.Core.Kernel.Arithmetic` and a small reflective commutative-semiring normalizer.
- **Cost / what is NOT claimed:**
  no analytic bounds (Gaussian quantiles, Neyman-Pearson Jensen, Bonferroni, Lambert-W, continuous
  ROC optimality, or empirical calibration) are formalized here.
-/

namespace Dao.Alignment.Theory.OversightGameBoundaries

open Dao.Core.Kernel.Arithmetic

/-! ## Reflective `Nat` Semiring Normalizer -/

private def getN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getN xs n

private def getZ : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getZ xs n

private def natOrd : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | a + 1, b + 1 => natOrd a b

private def monoOrd : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match natOrd a b with
    | .eq => monoOrd as bs
    | .lt => .lt
    | .gt => .gt

private def varInsert (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws =>
    match natOrd v w with
    | .gt => w :: varInsert v ws
    | .lt => v :: w :: ws
    | .eq => v :: w :: ws

private def monoMul : List Nat → List Nat → List Nat
  | [], bs => bs
  | a :: as, bs => varInsert a (monoMul as bs)

private def evalMono (env : List Nat) : List Nat → Nat
  | [] => 1
  | v :: vs => getN env v * evalMono env vs

private theorem evalVarInsert (env : List Nat) (v : Nat) :
    ∀ ws : List Nat, evalMono env (varInsert v ws) = getN env v * evalMono env ws
  | [] => rfl
  | w :: ws =>
    let ih := evalVarInsert env v ws
    let aux : ∀ o : Ordering,
        evalMono env (match o with | .gt => w :: varInsert v ws | .lt => v :: w :: ws | .eq => v :: w :: ws) =
          getN env v * (getN env w * evalMono env ws)
      | .gt => (congrArg (getN env w * ·) ih).trans (mulTurn _ _ _)
      | .lt => rfl
      | .eq => rfl
    aux (natOrd v w)

private theorem evalMonoMul (env : List Nat) :
    ∀ as bs : List Nat, evalMono env (monoMul as bs) = evalMono env as * evalMono env bs
  | [], bs => (Nat.one_mul _).symm
  | a :: as, bs => by
    change evalMono env (varInsert a (monoMul as bs)) = (getN env a * evalMono env as) * evalMono env bs
    rw [evalVarInsert, evalMonoMul env as bs, mulAssocNat]

private abbrev NPoly := List (List Nat × Nat)

private def evalNPoly (env : List Nat) : NPoly → Nat
  | [] => 0
  | (m, c) :: rest => c * evalMono env m + evalNPoly env rest

private def termInsert (m : List Nat) (c : Nat) : NPoly → NPoly
  | [] => if c == 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    match monoOrd m m' with
    | .lt => if c == 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
    | .eq => if c + c' == 0 then rest else (m', c + c') :: rest
    | .gt => (m', c') :: termInsert m c rest

private def natOrdEq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natOrdEq a b

private theorem natEqOfOrdEq : ∀ {x y : Nat}, natOrd x y = .eq → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Ordering.noConfusion h
  | _ + 1, 0, h => Ordering.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEqOfOrdEq h)

private theorem monoEqOfOrd : ∀ {a b : List Nat}, monoOrd a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Ordering.noConfusion h
  | _ :: _, [], h => Ordering.noConfusion h
  | a :: as, b :: bs, h =>
    let aux : ∀ o : Ordering, natOrd a b = o →
        (match o with | .eq => monoOrd as bs | .lt => .lt | .gt => .gt) = .eq →
        a :: as = b :: bs
      | .lt, _, h' => Ordering.noConfusion h'
      | .gt, _, h' => Ordering.noConfusion h'
      | .eq, ho, h' =>
        (congrArg (· :: as) (natEqOfOrdEq ho)).trans (congrArg (b :: ·) (monoEqOfOrd h'))
    aux (natOrd a b) rfl h

private theorem evalTermInsert (env : List Nat) (m : List Nat) (c : Nat) :
    ∀ p : NPoly, evalNPoly env (termInsert m c p) = c * evalMono env m + evalNPoly env p
  | [] =>
    let aux : ∀ b : Bool, (c == 0) = b →
        evalNPoly env (if b = true then [] else [(m, c)]) = c * evalMono env m + 0
      | true, h => by
        have hc : c = 0 := of_decide_eq_true h
        rw [hc, Nat.zero_mul, Nat.zero_add]; rfl
      | false, _ => rfl
    aux (c == 0) rfl
  | (m', c') :: rest =>
    let ih := evalTermInsert env m c rest
    let aux : ∀ o : Ordering, monoOrd m m' = o →
        evalNPoly env
          (match o with
           | .lt => if c == 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
           | .eq => if c + c' == 0 then rest else (m', c + c') :: rest
           | .gt => (m', c') :: termInsert m c rest) =
          c * evalMono env m + (c' * evalMono env m' + evalNPoly env rest)
      | .lt, _ =>
        let auxB : ∀ b : Bool, (c == 0) = b →
            evalNPoly env (if b = true then (m', c') :: rest else (m, c) :: (m', c') :: rest) =
              c * evalMono env m + (c' * evalMono env m' + evalNPoly env rest)
          | true, hb => by
            have hc : c = 0 := of_decide_eq_true hb
            change evalNPoly env ((m', c') :: rest) = c * evalMono env m + evalNPoly env ((m', c') :: rest)
            rw [hc, Nat.zero_mul, Nat.zero_add]
          | false, _ => rfl
        auxB (c == 0) rfl
      | .eq, ho =>
        let hm : m = m' := monoEqOfOrd ho
        let auxB : ∀ b : Bool, (c + c' == 0) = b →
            evalNPoly env (if b = true then rest else (m', c + c') :: rest) =
              c * evalMono env m + (c' * evalMono env m' + evalNPoly env rest)
          | true, hb => by
            have hz : c + c' = 0 := of_decide_eq_true hb
            rw [hm]
            change evalNPoly env rest = c * evalMono env m' + (c' * evalMono env m' + evalNPoly env rest)
            rw [← Nat.add_assoc, ← addMulSplit, hz, Nat.zero_mul, Nat.zero_add]
          | false, _ => by
            rw [hm]
            change (c + c') * evalMono env m' + evalNPoly env rest =
              c * evalMono env m' + (c' * evalMono env m' + evalNPoly env rest)
            rw [addMulSplit, Nat.add_assoc]
        auxB (c + c' == 0) rfl
      | .gt, _ => by
        change c' * evalMono env m' + evalNPoly env (termInsert m c rest) =
          c * evalMono env m + (c' * evalMono env m' + evalNPoly env rest)
        rw [ih, ← Nat.add_assoc, Nat.add_comm (c' * evalMono env m') (c * evalMono env m), Nat.add_assoc]
    aux (monoOrd m m') rfl

private def polyAdd : NPoly → NPoly → NPoly
  | [], q => q
  | (m, c) :: rest, q => termInsert m c (polyAdd rest q)

private theorem evalPolyAdd (env : List Nat) :
    ∀ p q : NPoly, evalNPoly env (polyAdd p q) = evalNPoly env p + evalNPoly env q
  | [], q => (Nat.zero_add _).symm
  | (m, c) :: rest, q => by
    change evalNPoly env (termInsert m c (polyAdd rest q)) = c * evalMono env m + evalNPoly env rest + evalNPoly env q
    rw [evalTermInsert, evalPolyAdd env rest q, Nat.add_assoc]

private def polyScale (m : List Nat) (c : Nat) : NPoly → NPoly
  | [] => []
  | (m', c') :: rest => termInsert (monoMul m m') (c * c') (polyScale m c rest)

private theorem evalPolyScale (env : List Nat) (m : List Nat) (c : Nat) :
    ∀ q : NPoly, evalNPoly env (polyScale m c q) = c * evalMono env m * evalNPoly env q
  | [] => (Nat.mul_zero _).symm
  | (m', c') :: rest => by
    change evalNPoly env (termInsert (monoMul m m') (c * c') (polyScale m c rest)) =
      c * evalMono env m * (c' * evalMono env m' + evalNPoly env rest)
    rw [evalTermInsert, evalPolyScale env m c rest, evalMonoMul, mulAddNat]
    exact congrArg (· + _) (mulMulMulComm c c' (evalMono env m) (evalMono env m'))

private def polyMul : NPoly → NPoly → NPoly
  | [], _ => []
  | (m, c) :: rest, q => polyAdd (polyScale m c q) (polyMul rest q)

private theorem evalPolyMul (env : List Nat) :
    ∀ p q : NPoly, evalNPoly env (polyMul p q) = evalNPoly env p * evalNPoly env q
  | [], _ => (Nat.zero_mul _).symm
  | (m, c) :: rest, q => by
    change evalNPoly env (polyAdd (polyScale m c q) (polyMul rest q)) =
      (c * evalMono env m + evalNPoly env rest) * evalNPoly env q
    rw [evalPolyAdd, evalPolyScale, evalPolyMul env rest q, addMulSplit]

private inductive NExpr where
  | lit (c : Nat)
  | var (i : Nat)
  | add (a b : NExpr)
  | mul (a b : NExpr)

private def evalNExpr (env : List Nat) : NExpr → Nat
  | .lit c => c
  | .var i => getN env i
  | .add a b => evalNExpr env a + evalNExpr env b
  | .mul a b => evalNExpr env a * evalNExpr env b

private def normNExpr : NExpr → NPoly
  | .lit c => if c == 0 then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => polyAdd (normNExpr a) (normNExpr b)
  | .mul a b => polyMul (normNExpr a) (normNExpr b)

private theorem evalNormNExpr (env : List Nat) :
    ∀ e : NExpr, evalNPoly env (normNExpr e) = evalNExpr env e
  | .lit c =>
    let aux : ∀ b : Bool, (c == 0) = b → evalNPoly env (if b = true then [] else [([], c)]) = c
      | true, h => (of_decide_eq_true h).symm
      | false, _ => by change c * 1 + 0 = c; rw [Nat.mul_one, Nat.add_zero]
    aux (c == 0) rfl
  | .var i => by
    change 1 * (getN env i * 1) + 0 = getN env i
    rw [Nat.mul_one, Nat.one_mul, Nat.add_zero]
  | .add a b => by
    change evalNPoly env (polyAdd (normNExpr a) (normNExpr b)) = evalNExpr env a + evalNExpr env b
    rw [evalPolyAdd, evalNormNExpr env a, evalNormNExpr env b]
  | .mul a b => by
    change evalNPoly env (polyMul (normNExpr a) (normNExpr b)) = evalNExpr env a * evalNExpr env b
    rw [evalPolyMul, evalNormNExpr env a, evalNormNExpr env b]

private theorem nPolyEq (env : List Nat) (a b : NExpr)
    (h : normNExpr a = normNExpr b) : evalNExpr env a = evalNExpr env b := by
  rw [← evalNormNExpr env a, ← evalNormNExpr env b, h]

/-- Subtraction-free `Nat` inequality via a nonnegative witness polynomial `d`: `a + d = b`. -/
private theorem nPolyLe (env : List Nat) (a b d : NExpr)
    (h : normNExpr (.add a d) = normNExpr b) : evalNExpr env a ≤ evalNExpr env b :=
  Nat.le_trans (Nat.le_add_right _ (evalNExpr env d)) (Nat.le_of_eq (nPolyEq env (.add a d) b h))

/-! ## Constructive `Nat` and `Int` Helpers -/

private theorem nAddLeAdd {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

private theorem nMulLeMulLeft {a b : Nat} (c : Nat) (h : a ≤ b) : c * a ≤ c * b := by
  induction c with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | succ c ih => rw [Nat.succ_mul, Nat.succ_mul]; exact nAddLeAdd ih h

private theorem nMulLeMulRight {a b : Nat} (c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact nMulLeMulLeft c h

private theorem nMulLeMul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (nMulLeMulRight c h1) (nMulLeMulLeft b h2)

private theorem nMulPos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact absurd ha (Nat.lt_irrefl 0)
  | succ a =>
    cases b with
    | zero => exact absurd hb (Nat.lt_irrefl 0)
    | succ b => rw [Nat.mul_succ]; exact Nat.succ_pos _

private theorem nDivModBound (e d : Nat) (hd : 0 < d) : e ≤ (e / d + 1) * d := by
  have ⟨h1, h2⟩ := divModDecomp hd e
  have h3 := Nat.add_le_add_left (Nat.le_of_lt h2) ((e / d) * d)
  have h4 : (e / d) * d + d = (e / d + 1) * d := by
    rw [addMulSplit, Nat.one_mul]
  exact Nat.le_trans (Nat.le_of_eq h1) (Nat.le_trans h3 (Nat.le_of_eq h4))

private theorem negOfNatEqSubNat (n : Nat) : Int.negOfNat n = Int.subNatNat 0 n := by
  cases n with
  | zero => rfl
  | succ k =>
    have h := subNatNatLtSucc 0 k
    rw [Nat.zero_add] at h
    exact h.symm

private theorem subNatNatNonNegIff {a b : Nat} : (Int.subNatNat a b).NonNeg ↔ b ≤ a := by
  cases Nat.lt_or_ge a b with
  | inl hlt =>
    rw [subNatNatOfLt hlt]
    constructor
    · intro h; cases h
    · intro h; exact absurd h (Nat.not_le_of_gt hlt)
  | inr hge =>
    rw [subNatNatOfGe hge]
    exact ⟨fun _ => hge, fun _ => Int.NonNeg.mk _⟩

private theorem subNatNatLeIff {a b c d : Nat} :
    Int.subNatNat a b ≤ Int.subNatNat c d ↔ a + d ≤ c + b := by
  change (Int.subNatNat c d + -Int.subNatNat a b).NonNeg ↔ a + d ≤ c + b
  rw [subNatNatNeg, subNatNatAdd]
  constructor
  · intro h; have h' := subNatNatNonNegIff.mp h; rwa [Nat.add_comm d a] at h'
  · intro h; apply subNatNatNonNegIff.mpr; rwa [Nat.add_comm d a]

private theorem subNatNatLtIff {a b c d : Nat} :
    Int.subNatNat a b < Int.subNatNat c d ↔ a + d < c + b := by
  change Int.subNatNat a b + Int.subNatNat 1 0 ≤ Int.subNatNat c d ↔ a + d < c + b
  rw [subNatNatAdd]
  constructor
  · intro h
    have h' := subNatNatLeIff.mp h
    rw [Nat.add_zero, Nat.add_assoc a 1 d, Nat.add_comm 1 d, ← Nat.add_assoc a d 1] at h'
    exact h'
  · intro h
    apply subNatNatLeIff.mpr
    rw [Nat.add_zero, Nat.add_assoc a 1 d, Nat.add_comm 1 d, ← Nat.add_assoc a d 1]
    exact h

private theorem subNatNatEqIff {a b c d : Nat} :
    Int.subNatNat a b = Int.subNatNat c d ↔ a + d = c + b := by
  constructor
  · intro heq
    have h1 : a + d ≤ c + b := subNatNatLeIff.mp (by rw [heq]; exact subNatNatLeIff.mpr (Nat.le_refl _))
    have h2 : c + b ≤ a + d := subNatNatLeIff.mp (by rw [heq]; exact subNatNatLeIff.mpr (Nat.le_refl _))
    exact Nat.le_antisymm h1 h2
  · exact subNatNatEqIfAddEq

private theorem subNatNatMul (a b c d : Nat) :
    Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  cases Nat.lt_or_ge a b with
  | inr hba =>
    obtain ⟨k, hk⟩ := leDest hba
    rw [hk, subNatNatOfGe (Nat.le_add_right b k), addSubCancelLeft]
    cases Nat.lt_or_ge c d with
    | inr hdc =>
      obtain ⟨m, hm⟩ := leDest hdc
      rw [hm, subNatNatOfGe (Nat.le_add_right d m), addSubCancelLeft]
      change Int.ofNat (k * m) = _
      have heq0 : Int.ofNat (k * m) = Int.subNatNat (k * m) 0 := by
        rw [subNatNatOfGe (Nat.zero_le (k * m)), Nat.sub_zero]
      rw [heq0]
      apply subNatNatEqIfAddEq
      exact nPolyEq [b, d, k, m]
        (.add (.mul (.var 2) (.var 3)) (.add (.mul (.add (.var 0) (.var 2)) (.var 1)) (.mul (.var 0) (.add (.var 1) (.var 3)))))
        (.add (.add (.mul (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) (.mul (.var 0) (.var 1))) (.lit 0))
        rfl
    | inl hcd =>
      obtain ⟨m, hm⟩ := Nat.le.dest hcd
      have hc : c + (m + 1) = d := by
        rw [← hm, Nat.succ_add, Nat.add_comm m 1, ← Nat.add_assoc]; exact Nat.succ_add c m
      rw [← hc, subNatNatLtSucc c m]
      change Int.negOfNat (k * (m + 1)) = _
      rw [negOfNatEqSubNat]
      apply subNatNatEqIfAddEq
      exact nPolyEq [b, c, k, m]
        (.add (.lit 0) (.add (.mul (.add (.var 0) (.var 2)) (.add (.var 1) (.add (.var 3) (.lit 1)))) (.mul (.var 0) (.var 1))))
        (.add (.add (.mul (.add (.var 0) (.var 2)) (.var 1)) (.mul (.var 0) (.add (.var 1) (.add (.var 3) (.lit 1))))) (.mul (.var 2) (.add (.var 3) (.lit 1))))
        rfl
  | inl hab =>
    obtain ⟨k, hk⟩ := Nat.le.dest hab
    have hb : a + (k + 1) = b := by
      rw [← hk, Nat.succ_add, Nat.add_comm k 1, ← Nat.add_assoc]; exact Nat.succ_add a k
    rw [← hb, subNatNatLtSucc a k]
    cases Nat.lt_or_ge c d with
    | inr hdc =>
      obtain ⟨m, hm⟩ := leDest hdc
      rw [hm, subNatNatOfGe (Nat.le_add_right d m), addSubCancelLeft]
      change Int.negOfNat ((k + 1) * m) = _
      rw [negOfNatEqSubNat]
      apply subNatNatEqIfAddEq
      exact nPolyEq [a, d, k, m]
        (.add (.lit 0) (.add (.mul (.var 0) (.var 1)) (.mul (.add (.var 0) (.add (.var 2) (.lit 1))) (.add (.var 1) (.var 3)))))
        (.add (.add (.mul (.var 0) (.add (.var 1) (.var 3))) (.mul (.add (.var 0) (.add (.var 2) (.lit 1))) (.var 1))) (.mul (.add (.var 2) (.lit 1)) (.var 3)))
        rfl
    | inl hcd =>
      obtain ⟨m, hm⟩ := Nat.le.dest hcd
      have hc : c + (m + 1) = d := by
        rw [← hm, Nat.succ_add, Nat.add_comm m 1, ← Nat.add_assoc]; exact Nat.succ_add c m
      rw [← hc, subNatNatLtSucc c m]
      change Int.ofNat ((k + 1) * (m + 1)) = _
      have heq0 : Int.ofNat ((k + 1) * (m + 1)) = Int.subNatNat ((k + 1) * (m + 1)) 0 := by
        rw [subNatNatOfGe (Nat.zero_le ((k + 1) * (m + 1))), Nat.sub_zero]
      rw [heq0]
      apply subNatNatEqIfAddEq
      exact nPolyEq [a, c, k, m]
        (.add (.mul (.add (.var 2) (.lit 1)) (.add (.var 3) (.lit 1))) (.add (.mul (.var 0) (.add (.var 1) (.add (.var 3) (.lit 1)))) (.mul (.add (.var 0) (.add (.var 2) (.lit 1))) (.var 1))))
        (.add (.add (.mul (.var 0) (.var 1)) (.mul (.add (.var 0) (.add (.var 2) (.lit 1))) (.add (.var 1) (.add (.var 3) (.lit 1))))) (.lit 0))
        rfl

private inductive ZExpr where
  | lit (c : Int)
  | var (i : Nat)
  | add (a b : ZExpr)
  | sub (a b : ZExpr)
  | neg (a : ZExpr)
  | mul (a b : ZExpr)

private def evalZExpr (env : List Int) : ZExpr → Int
  | .lit c => c
  | .var i => getZ env i
  | .add a b => evalZExpr env a + evalZExpr env b
  | .sub a b => evalZExpr env a - evalZExpr env b
  | .neg a => -evalZExpr env a
  | .mul a b => evalZExpr env a * evalZExpr env b

private def toPair : ZExpr → NExpr × NExpr
  | .lit c => (.lit (intPos c), .lit (intNeg c))
  | .var i => (.var (2 * i), .var (2 * i + 1))
  | .add a b =>
    let (ap, an) := toPair a
    let (bp, bn) := toPair b
    (.add ap bp, .add an bn)
  | .sub a b =>
    let (ap, an) := toPair a
    let (bp, bn) := toPair b
    (.add ap bn, .add an bp)
  | .neg a =>
    let (ap, an) := toPair a
    (an, ap)
  | .mul a b =>
    let (ap, an) := toPair a
    let (bp, bn) := toPair b
    (.add (.mul ap bp) (.mul an bn), .add (.mul ap bn) (.mul an bp))

private def pairEnv : List Int → List Nat
  | [] => []
  | x :: xs => intPos x :: intNeg x :: pairEnv xs

private theorem pairEnvGetPos (env : List Int) (i : Nat) :
    getN (pairEnv env) (2 * i) = intPos (getZ env i) := by
  induction env generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : 2 * (i + 1) = (2 * i) + 2 := by rw [Nat.mul_succ]
      rw [h]; exact ih i

private theorem pairEnvGetNeg (env : List Int) (i : Nat) :
    getN (pairEnv env) (2 * i + 1) = intNeg (getZ env i) := by
  induction env generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by rw [Nat.mul_succ, Nat.add_right_comm]
      rw [h]; exact ih i

private theorem evalToPair (env : List Int) :
    ∀ e : ZExpr, evalZExpr env e =
      Int.subNatNat (evalNExpr (pairEnv env) (toPair e).1) (evalNExpr (pairEnv env) (toPair e).2)
  | .lit c => (subNatNatPosNeg c).symm
  | .var i => by
    change getZ env i = Int.subNatNat (getN (pairEnv env) (2 * i)) (getN (pairEnv env) (2 * i + 1))
    rw [pairEnvGetPos, pairEnvGetNeg, subNatNatPosNeg]
  | .add a b => by
    change evalZExpr env a + evalZExpr env b = _
    rw [evalToPair env a, evalToPair env b, subNatNatAdd]; rfl
  | .sub a b => by
    change evalZExpr env a + -evalZExpr env b = _
    rw [evalToPair env a, evalToPair env b, subNatNatNeg, subNatNatAdd]; rfl
  | .neg a => by
    change -evalZExpr env a = _
    rw [evalToPair env a, subNatNatNeg]; rfl
  | .mul a b => by
    change evalZExpr env a * evalZExpr env b = _
    rw [evalToPair env a, evalToPair env b, subNatNatMul]; rfl

private theorem zPolyEq (env : List Int) (a b : ZExpr)
    (h : normNExpr (.add (toPair a).1 (toPair b).2) = normNExpr (.add (toPair b).1 (toPair a).2)) :
    evalZExpr env a = evalZExpr env b := by
  rw [evalToPair env a, evalToPair env b]
  exact subNatNatEqIfAddEq (nPolyEq (pairEnv env) (.add (toPair a).1 (toPair b).2) (.add (toPair b).1 (toPair a).2) h)

private theorem zPolyLeIff (env : List Int) (a b : ZExpr) :
    evalZExpr env a ≤ evalZExpr env b ↔
      evalNExpr (pairEnv env) (toPair a).1 + evalNExpr (pairEnv env) (toPair b).2 ≤
        evalNExpr (pairEnv env) (toPair b).1 + evalNExpr (pairEnv env) (toPair a).2 := by
  rw [evalToPair env a, evalToPair env b]
  exact subNatNatLeIff

private theorem zPolyLtIff (env : List Int) (a b : ZExpr) :
    evalZExpr env a < evalZExpr env b ↔
      evalNExpr (pairEnv env) (toPair a).1 + evalNExpr (pairEnv env) (toPair b).2 <
        evalNExpr (pairEnv env) (toPair b).1 + evalNExpr (pairEnv env) (toPair a).2 := by
  rw [evalToPair env a, evalToPair env b]
  exact subNatNatLtIff

/-! ## Basic Constructive `Int` Order & Ring Corollaries (all 1-line via `zPolyEq`) -/

private theorem zAddZero (a : Int) : a + 0 = a := zPolyEq [a] (.add (.var 0) (.lit 0)) (.var 0) rfl
private theorem zZeroAdd (a : Int) : 0 + a = a := zPolyEq [a] (.add (.lit 0) (.var 0)) (.var 0) rfl
private theorem zAddComm (a b : Int) : a + b = b + a := zPolyEq [a, b] (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0)) rfl
private theorem zAddAssoc (a b c : Int) : a + b + c = a + (b + c) := zPolyEq [a, b, c] (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2))) rfl
private theorem zAddRightNeg (a : Int) : a + -a = 0 := zPolyEq [a] (.add (.var 0) (.neg (.var 0))) (.lit 0) rfl
private theorem zSubSelf (a : Int) : a - a = 0 := zPolyEq [a] (.sub (.var 0) (.var 0)) (.lit 0) rfl
private theorem zNegNeg (a : Int) : -(-a) = a := zPolyEq [a] (.neg (.neg (.var 0))) (.var 0) rfl
private theorem zMulComm (a b : Int) : a * b = b * a := zPolyEq [a, b] (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)) rfl
private theorem zMulAssoc (a b c : Int) : a * b * c = a * (b * c) := zPolyEq [a, b, c] (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 2))) rfl
private theorem zMulAdd (a b c : Int) : a * (b + c) = a * b + a * c := zPolyEq [a, b, c] (.mul (.var 0) (.add (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) rfl
private theorem zMulSub (a b c : Int) : a * (b - c) = a * b - a * c := zPolyEq [a, b, c] (.mul (.var 0) (.sub (.var 1) (.var 2))) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) rfl
private theorem zSubMul (a b c : Int) : (a - b) * c = a * c - b * c := zPolyEq [a, b, c] (.mul (.sub (.var 0) (.var 1)) (.var 2)) (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) rfl
private theorem zMulZero (a : Int) : a * 0 = 0 := zPolyEq [a] (.mul (.var 0) (.lit 0)) (.lit 0) rfl
private theorem zOneMul (a : Int) : 1 * a = a := zPolyEq [a] (.mul (.lit 1) (.var 0)) (.var 0) rfl
private theorem zMulNeg (a b : Int) : a * -b = -(a * b) := zPolyEq [a, b] (.mul (.var 0) (.neg (.var 1))) (.neg (.mul (.var 0) (.var 1))) rfl
private theorem zAddSubCancel (a b : Int) : a + b - b = a := zPolyEq [a, b] (.sub (.add (.var 0) (.var 1)) (.var 1)) (.var 0) rfl
private theorem zSubAddCancel (a b : Int) : a - b + b = a := zPolyEq [a, b] (.add (.sub (.var 0) (.var 1)) (.var 1)) (.var 0) rfl
private theorem zMulTurn (a b c : Int) : a * (b * c) = b * (a * c) := zPolyEq [a, b, c] (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 1) (.mul (.var 0) (.var 2))) rfl
private theorem zNegAdd (a b : Int) : -(a + b) = -a + -b := zPolyEq [a, b] (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))) rfl
private theorem zNatPowZero (n : Nat) : (↑n : Int) ^ 0 = 1 := rfl
private theorem zNatPowSucc (n k : Nat) : (↑n : Int) ^ (k + 1) = (↑n : Int) ^ k * ↑n := rfl

/-! ## Fast Signed `ZPoly` Normalizer (cancels matching monomials on every insert) -/

private def evalZMono (env : List Int) : List Nat → Int
  | [] => 1
  | v :: vs => getZ env v * evalZMono env vs

private theorem evalZVarInsert (env : List Int) (v : Nat) :
    ∀ ws : List Nat, evalZMono env (varInsert v ws) = getZ env v * evalZMono env ws
  | [] => rfl
  | w :: ws =>
    let ih := evalZVarInsert env v ws
    let aux : ∀ o : Ordering,
        evalZMono env (match o with | .gt => w :: varInsert v ws | .lt => v :: w :: ws | .eq => v :: w :: ws) =
          getZ env v * (getZ env w * evalZMono env ws)
      | .gt => (congrArg (getZ env w * ·) ih).trans (zMulTurn _ _ _)
      | .lt => rfl
      | .eq => rfl
    aux (natOrd v w)

private theorem evalZMonoMul (env : List Int) :
    ∀ as bs : List Nat, evalZMono env (monoMul as bs) = evalZMono env as * evalZMono env bs
  | [], bs => (zOneMul _).symm
  | a :: as, bs => by
    change evalZMono env (varInsert a (monoMul as bs)) = (getZ env a * evalZMono env as) * evalZMono env bs
    rw [evalZVarInsert, evalZMonoMul env as bs, zMulAssoc]

private abbrev ZPoly := List (List Nat × Int)

private def evalZPoly (env : List Int) : ZPoly → Int
  | [] => 0
  | (m, c) :: rest => c * evalZMono env m + evalZPoly env rest

private def zTermInsert (m : List Nat) (c : Int) : ZPoly → ZPoly
  | [] => if c == 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    match monoOrd m m' with
    | .lt => if c == 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
    | .eq => if c + c' == 0 then rest else (m', c + c') :: rest
    | .gt => (m', c') :: zTermInsert m c rest

private theorem evalZTermInsert (env : List Int) (m : List Nat) (c : Int) :
    ∀ p : ZPoly, evalZPoly env (zTermInsert m c p) = c * evalZMono env m + evalZPoly env p
  | [] =>
    let aux : ∀ b : Bool, (c == 0) = b →
        evalZPoly env (if b = true then [] else [(m, c)]) = c * evalZMono env m + 0
      | true, h => by
        have hc : c = 0 := of_decide_eq_true h
        rw [hc, zMulComm 0 _, zMulZero, zZeroAdd]; rfl
      | false, _ => rfl
    aux (c == 0) rfl
  | (m', c') :: rest =>
    let ih := evalZTermInsert env m c rest
    let aux : ∀ o : Ordering, monoOrd m m' = o →
        evalZPoly env
          (match o with
           | .lt => if c == 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
           | .eq => if c + c' == 0 then rest else (m', c + c') :: rest
           | .gt => (m', c') :: zTermInsert m c rest) =
          c * evalZMono env m + (c' * evalZMono env m' + evalZPoly env rest)
      | .lt, _ =>
        let auxB : ∀ b : Bool, (c == 0) = b →
            evalZPoly env (if b = true then (m', c') :: rest else (m, c) :: (m', c') :: rest) =
              c * evalZMono env m + (c' * evalZMono env m' + evalZPoly env rest)
          | true, hb => by
            have hc : c = 0 := of_decide_eq_true hb
            change evalZPoly env ((m', c') :: rest) = c * evalZMono env m + evalZPoly env ((m', c') :: rest)
            rw [hc, zMulComm 0 _, zMulZero, zZeroAdd]
          | false, _ => rfl
        auxB (c == 0) rfl
      | .eq, ho =>
        let hm : m = m' := monoEqOfOrd ho
        let auxB : ∀ b : Bool, (c + c' == 0) = b →
            evalZPoly env (if b = true then rest else (m', c + c') :: rest) =
              c * evalZMono env m + (c' * evalZMono env m' + evalZPoly env rest)
          | true, hb => by
            have hz : c + c' = 0 := of_decide_eq_true hb
            rw [hm]
            change evalZPoly env rest = c * evalZMono env m' + (c' * evalZMono env m' + evalZPoly env rest)
            rw [← zAddAssoc, zMulComm c _, zMulComm c' _, ← zMulAdd, hz, zMulZero, zZeroAdd]
          | false, _ => by
            rw [hm]
            change (c + c') * evalZMono env m' + evalZPoly env rest =
              c * evalZMono env m' + (c' * evalZMono env m' + evalZPoly env rest)
            rw [zMulComm (c + c') _, zMulAdd, zMulComm _ c, zMulComm _ c', zAddAssoc]
        auxB (c + c' == 0) rfl
      | .gt, _ => by
        change c' * evalZMono env m' + evalZPoly env (zTermInsert m c rest) =
          c * evalZMono env m + (c' * evalZMono env m' + evalZPoly env rest)
        rw [ih, ← zAddAssoc, zAddComm (c' * evalZMono env m') (c * evalZMono env m), zAddAssoc]
    aux (monoOrd m m') rfl

private def zPolyAdd : ZPoly → ZPoly → ZPoly
  | [], q => q
  | (m, c) :: rest, q => zTermInsert m c (zPolyAdd rest q)

private theorem evalZPolyAdd (env : List Int) :
    ∀ p q : ZPoly, evalZPoly env (zPolyAdd p q) = evalZPoly env p + evalZPoly env q
  | [], q => (zZeroAdd _).symm
  | (m, c) :: rest, q => by
    change evalZPoly env (zTermInsert m c (zPolyAdd rest q)) = c * evalZMono env m + evalZPoly env rest + evalZPoly env q
    rw [evalZTermInsert, evalZPolyAdd env rest q, zAddAssoc]

private def zPolyNeg : ZPoly → ZPoly
  | [] => []
  | (m, c) :: rest => (m, -c) :: zPolyNeg rest

private theorem evalZPolyNeg (env : List Int) :
    ∀ p : ZPoly, evalZPoly env (zPolyNeg p) = -evalZPoly env p
  | [] => rfl
  | (m, c) :: rest => by
    change (-c) * evalZMono env m + evalZPoly env (zPolyNeg rest) = -(c * evalZMono env m + evalZPoly env rest)
    rw [evalZPolyNeg env rest, zNegAdd, zMulComm (-c) _, zMulNeg, zMulComm _ c]

private def zPolyScale (m : List Nat) (c : Int) : ZPoly → ZPoly
  | [] => []
  | (m', c') :: rest => zTermInsert (monoMul m m') (c * c') (zPolyScale m c rest)

private theorem evalZPolyScale (env : List Int) (m : List Nat) (c : Int) :
    ∀ q : ZPoly, evalZPoly env (zPolyScale m c q) = c * evalZMono env m * evalZPoly env q
  | [] => (zMulZero _).symm
  | (m', c') :: rest => by
    change evalZPoly env (zTermInsert (monoMul m m') (c * c') (zPolyScale m c rest)) =
      c * evalZMono env m * (c' * evalZMono env m' + evalZPoly env rest)
    rw [evalZTermInsert, evalZPolyScale env m c rest, evalZMonoMul, zMulAdd]
    apply congrArg (· + _)
    rw [zMulAssoc c c' _, zMulTurn c' (evalZMono env m) _, ← zMulAssoc c (evalZMono env m) _]

private def zPolyMul : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | (m, c) :: rest, q => zPolyAdd (zPolyScale m c q) (zPolyMul rest q)

private theorem evalZPolyMul (env : List Int) :
    ∀ p q : ZPoly, evalZPoly env (zPolyMul p q) = evalZPoly env p * evalZPoly env q
  | [], _ => by change 0 = 0 * _; rw [zMulComm, zMulZero]
  | (m, c) :: rest, q => by
    change evalZPoly env (zPolyAdd (zPolyScale m c q) (zPolyMul rest q)) =
      (c * evalZMono env m + evalZPoly env rest) * evalZPoly env q
    rw [evalZPolyAdd, evalZPolyScale, evalZPolyMul env rest q,
        zMulComm (_ + _) _, zMulAdd,
        zMulComm (evalZPoly env q) (c * evalZMono env m),
        zMulComm (evalZPoly env q) (evalZPoly env rest)]

private def normZExpr : ZExpr → ZPoly
  | .lit c => if c == 0 then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => zPolyAdd (normZExpr a) (normZExpr b)
  | .sub a b => zPolyAdd (normZExpr a) (zPolyNeg (normZExpr b))
  | .neg a => zPolyNeg (normZExpr a)
  | .mul a b => zPolyMul (normZExpr a) (normZExpr b)

private theorem evalNormZExpr (env : List Int) :
    ∀ e : ZExpr, evalZPoly env (normZExpr e) = evalZExpr env e
  | .lit c =>
    let aux : ∀ b : Bool, (c == 0) = b → evalZPoly env (if b = true then [] else [([], c)]) = c
      | true, h => (of_decide_eq_true h).symm
      | false, _ => by change c * 1 + 0 = c; rw [zMulComm c 1, zOneMul, zAddZero]
    aux (c == 0) rfl
  | .var i => by
    change 1 * (getZ env i * 1) + 0 = getZ env i
    rw [zOneMul, zMulComm _ 1, zOneMul, zAddZero]
  | .add a b => by
    change evalZPoly env (zPolyAdd (normZExpr a) (normZExpr b)) = evalZExpr env a + evalZExpr env b
    rw [evalZPolyAdd, evalNormZExpr env a, evalNormZExpr env b]
  | .sub a b => by
    change evalZPoly env (zPolyAdd (normZExpr a) (zPolyNeg (normZExpr b))) = evalZExpr env a + -evalZExpr env b
    rw [evalZPolyAdd, evalZPolyNeg, evalNormZExpr env a, evalNormZExpr env b]
  | .neg a => by
    change evalZPoly env (zPolyNeg (normZExpr a)) = -evalZExpr env a
    rw [evalZPolyNeg, evalNormZExpr env a]
  | .mul a b => by
    change evalZPoly env (zPolyMul (normZExpr a) (normZExpr b)) = evalZExpr env a * evalZExpr env b
    rw [evalZPolyMul, evalNormZExpr env a, evalNormZExpr env b]

/-- Fast signed reflective equality check: cancels matching terms during normalization. -/
private theorem zPolyEqFast (env : List Int) (a b : ZExpr)
    (h : normZExpr a = normZExpr b) : evalZExpr env a = evalZExpr env b := by
  rw [← evalNormZExpr env a, ← evalNormZExpr env b, h]

private theorem zLeRefl (a : Int) : a ≤ a := by
  rw [← subNatNatPosNeg a]
  exact subNatNatLeIff.mpr (Nat.le_refl _)

private theorem zLeTrans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rw [← subNatNatPosNeg a, ← subNatNatPosNeg b] at h1
  rw [← subNatNatPosNeg b, ← subNatNatPosNeg c] at h2
  rw [← subNatNatPosNeg a, ← subNatNatPosNeg c]
  have h1' := subNatNatLeIff.mp h1
  have h2' := subNatNatLeIff.mp h2
  apply subNatNatLeIff.mpr
  have hs := nAddLeAdd h1' h2'
  have hL : intPos a + intNeg b + (intPos b + intNeg c) = intPos a + intNeg c + (intPos b + intNeg b) :=
    nPolyEq [intPos a, intNeg a, intPos b, intNeg b, intPos c, intNeg c]
      (.add (.add (.var 0) (.var 3)) (.add (.var 2) (.var 5)))
      (.add (.add (.var 0) (.var 5)) (.add (.var 2) (.var 3))) rfl
  have hR : intPos b + intNeg a + (intPos c + intNeg b) = intPos c + intNeg a + (intPos b + intNeg b) :=
    nPolyEq [intPos a, intNeg a, intPos b, intNeg b, intPos c, intNeg c]
      (.add (.add (.var 2) (.var 1)) (.add (.var 4) (.var 3)))
      (.add (.add (.var 4) (.var 1)) (.add (.var 2) (.var 3))) rfl
  rw [hL, hR] at hs
  exact leOfAddLeAddRight (intPos b + intNeg b) hs

private theorem zLeOfLt {a b : Int} (h : a < b) : a ≤ b := by
  rw [← subNatNatPosNeg a, ← subNatNatPosNeg b] at h ⊢
  exact subNatNatLeIff.mpr (Nat.le_of_lt (subNatNatLtIff.mp h))

private theorem zLtOfLtOfLe {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c := zLeTrans h1 h2

private theorem zAddLeAddRight {a b : Int} (c : Int) (h : a ≤ b) : a + c ≤ b + c := by
  have := (zPolyLeIff [a, b, c] (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2))).mpr
  rw [← subNatNatPosNeg a, ← subNatNatPosNeg b] at h
  have h' := subNatNatLeIff.mp h
  apply this
  have hs := Nat.add_le_add_right h' (intPos c + intNeg c)
  have hL : intPos a + intPos c + (intNeg b + intNeg c) = intPos a + intNeg b + (intPos c + intNeg c) :=
    nPolyEq [intPos a, intNeg a, intPos b, intNeg b, intPos c, intNeg c]
      (.add (.add (.var 0) (.var 4)) (.add (.var 3) (.var 5)))
      (.add (.add (.var 0) (.var 3)) (.add (.var 4) (.var 5))) rfl
  have hR : intPos b + intPos c + (intNeg a + intNeg c) = intPos b + intNeg a + (intPos c + intNeg c) :=
    nPolyEq [intPos a, intNeg a, intPos b, intNeg b, intPos c, intNeg c]
      (.add (.add (.var 2) (.var 4)) (.add (.var 1) (.var 5)))
      (.add (.add (.var 2) (.var 1)) (.add (.var 4) (.var 5))) rfl
  change intPos a + intPos c + (intNeg b + intNeg c) ≤ intPos b + intPos c + (intNeg a + intNeg c)
  rw [hL, hR]; exact hs

private theorem zAddLeAddLeft {a b : Int} (c : Int) (h : a ≤ b) : c + a ≤ c + b := by
  rw [zAddComm c a, zAddComm c b]; exact zAddLeAddRight c h

private theorem zAddLeAdd {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  zLeTrans (zAddLeAddRight c h1) (zAddLeAddLeft b h2)

private theorem zSubNonnegOfLe {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := zAddLeAddRight (-a) h
  rwa [zAddRightNeg] at h1

private theorem zLeOfSubNonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := zAddLeAddRight a h
  rwa [zZeroAdd, zSubAddCancel] at h1

private theorem zLtOfLeOfLt {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  zLeTrans (zAddLeAddRight 1 h1) h2

private theorem zNotLeOfLt {a b : Int} (h : a < b) : ¬ b ≤ a := by
  intro hle
  have h1 : a < a := zLtOfLtOfLe h hle
  rw [← subNatNatPosNeg a] at h1
  exact Nat.lt_irrefl _ (subNatNatLtIff.mp h1)

private theorem zLeOrLt (a b : Int) : a ≤ b ∨ b < a := by
  cases Nat.lt_or_ge (intPos b + intNeg a) (intPos a + intNeg b) with
  | inl hlt =>
    right; rw [← subNatNatPosNeg a, ← subNatNatPosNeg b]; exact subNatNatLtIff.mpr hlt
  | inr hle =>
    left; rw [← subNatNatPosNeg a, ← subNatNatPosNeg b]; exact subNatNatLeIff.mpr hle

private theorem zMulNonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h0 : (0 : Int) = Int.subNatNat 0 0 := rfl
  rw [h0, ← subNatNatPosNeg a] at ha
  rw [h0, ← subNatNatPosNeg b] at hb
  have ha' := subNatNatLeIff.mp ha; rw [Nat.zero_add, Nat.add_zero] at ha'
  have hb' := subNatNatLeIff.mp hb; rw [Nat.zero_add, Nat.add_zero] at hb'
  obtain ⟨k, hk⟩ := leDest ha'
  obtain ⟨m, hm⟩ := leDest hb'
  rw [h0, ← subNatNatPosNeg a, ← subNatNatPosNeg b, subNatNatMul]
  apply subNatNatLeIff.mpr
  rw [Nat.zero_add, Nat.add_zero, hk, hm]
  have h : (intNeg a + k) * intNeg b + intNeg a * (intNeg b + m) ≤
      (intNeg a + k) * (intNeg b + m) + intNeg a * intNeg b :=
    nPolyLe [intNeg a, intNeg b, k, m]
      (.add (.mul (.add (.var 0) (.var 2)) (.var 1)) (.mul (.var 0) (.add (.var 1) (.var 3))))
      (.add (.mul (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) (.mul (.var 0) (.var 1)))
      (.mul (.var 2) (.var 3)) rfl
  exact h

private theorem zMulPos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h0 : (0 : Int) = Int.subNatNat 0 0 := rfl
  rw [h0, ← subNatNatPosNeg a] at ha
  rw [h0, ← subNatNatPosNeg b] at hb
  have ha0 := subNatNatLtIff.mp ha; rw [Nat.zero_add, Nat.add_zero] at ha0
  have hb0 := subNatNatLtIff.mp hb; rw [Nat.zero_add, Nat.add_zero] at hb0
  obtain ⟨k, hk⟩ := Nat.le.dest ha0
  obtain ⟨m, hm⟩ := Nat.le.dest hb0
  have ha' : intPos a = intNeg a + (k + 1) := by
    rw [← hk, Nat.succ_add, Nat.add_comm k 1, ← Nat.add_assoc]; exact (Nat.succ_add (intNeg a) k).symm
  have hb' : intPos b = intNeg b + (m + 1) := by
    rw [← hm, Nat.succ_add, Nat.add_comm m 1, ← Nat.add_assoc]; exact (Nat.succ_add (intNeg b) m).symm
  rw [h0, ← subNatNatPosNeg a, ← subNatNatPosNeg b, subNatNatMul]
  apply subNatNatLtIff.mpr
  rw [Nat.zero_add, Nat.add_zero, ha', hb']
  have h : (intNeg a + (k + 1)) * intNeg b + intNeg a * (intNeg b + (m + 1)) + 1 ≤
      (intNeg a + (k + 1)) * (intNeg b + (m + 1)) + intNeg a * intNeg b :=
    nPolyLe [intNeg a, intNeg b, k, m]
      (.add (.add (.mul (.add (.var 0) (.add (.var 2) (.lit 1))) (.var 1))
                  (.mul (.var 0) (.add (.var 1) (.add (.var 3) (.lit 1))))) (.lit 1))
      (.add (.mul (.add (.var 0) (.add (.var 2) (.lit 1))) (.add (.var 1) (.add (.var 3) (.lit 1))))
            (.mul (.var 0) (.var 1)))
      (.add (.var 2) (.add (.var 3) (.mul (.var 2) (.var 3)))) rfl
  exact h

private theorem zMulLeMulOfNonnegLeft {a b c : Int} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  apply zLeOfSubNonneg; rw [← zMulSub]; exact zMulNonneg ha (zSubNonnegOfLe hbc)

private theorem zMulLeMulOfNonnegRight {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [zMulComm a c, zMulComm b c]; exact zMulLeMulOfNonnegLeft hc hab

private theorem zMulNonposOfNonnegOfNonpos {a b : Int} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h := zMulLeMulOfNonnegLeft ha hb; rwa [zMulZero] at h

private theorem zLeCancelMulLeft {a b c : Int} (ha : 0 < a) (h : a * b ≤ a * c) : b ≤ c := by
  cases zLeOrLt b c with
  | inl hle => exact hle
  | inr hgt =>
    have hsubPos : 0 < b - c := by
      have h1 := zAddLeAddRight (-c) hgt
      change c + 1 + -c ≤ b + -c at h1
      have heq : c + 1 + -c = 1 := zPolyEq [c] (.add (.add (.var 0) (.lit 1)) (.neg (.var 0))) (.lit 1) rfl
      rwa [heq] at h1
    have hpos : 0 < a * (b - c) := zMulPos ha hsubPos
    have hnp : a * (b - c) ≤ 0 := by
      rw [zMulSub]
      have h1 := zAddLeAddRight (-(a * c)) h
      rwa [zAddRightNeg] at h1
    exact absurd hnp (zNotLeOfLt hpos)

private theorem zSqNonneg (a : Int) : 0 ≤ a * a := by
  cases zLeOrLt 0 a with
  | inl h => exact zMulNonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by
      have h1 := zAddLeAddRight (-a) (zLeOfLt h)
      rwa [zZeroAdd, zAddRightNeg] at h1
    have heq : (-a) * (-a) = a * a := zPolyEq [a] (.mul (.neg (.var 0)) (.neg (.var 0))) (.mul (.var 0) (.var 0)) rfl
    rw [← heq]
    exact zMulNonneg hneg hneg

private theorem zNatPowNonneg (n k : Nat) : (0 : Int) ≤ (↑n : Int) ^ k := by
  induction k with
  | zero =>
    rw [zNatPowZero]
    have h0 : (0 : Int) = Int.subNatNat 0 0 := (subNatNatOfGe (Nat.le_refl 0)).symm
    have h1 : (1 : Int) = Int.subNatNat 1 0 := (subNatNatOfGe (Nat.zero_le 1)).symm
    rw [h0, h1]; exact subNatNatLeIff.mpr (by rw [Nat.add_zero, Nat.add_zero]; exact Nat.zero_le 1)
  | succ k ih =>
    rw [zNatPowSucc]
    have h0 : (0 : Int) = Int.subNatNat 0 0 := (subNatNatOfGe (Nat.le_refl 0)).symm
    have hn : (↑n : Int) = Int.subNatNat n 0 := (subNatNatOfGe (Nat.zero_le n)).symm
    exact zMulNonneg ih (by rw [h0, hn]; exact subNatNatLeIff.mpr (by rw [Nat.add_zero, Nat.add_zero]; exact Nat.zero_le n))

private theorem zOfNatLe {a b : Nat} (h : a ≤ b) : (↑a : Int) ≤ ↑b := by
  have ha : (↑a : Int) = Int.subNatNat a 0 := (subNatNatOfGe (Nat.zero_le a)).symm
  have hb : (↑b : Int) = Int.subNatNat b 0 := (subNatNatOfGe (Nat.zero_le b)).symm
  rw [ha, hb]; exact subNatNatLeIff.mpr (by rw [Nat.add_zero, Nat.add_zero]; exact h)

private theorem zOfNatLt {a b : Nat} (h : a < b) : (↑a : Int) < ↑b := by
  have ha : (↑a : Int) = Int.subNatNat a 0 := (subNatNatOfGe (Nat.zero_le a)).symm
  have hb : (↑b : Int) = Int.subNatNat b 0 := (subNatNatOfGe (Nat.zero_le b)).symm
  rw [ha, hb]; exact subNatNatLtIff.mpr (by rw [Nat.add_zero, Nat.add_zero]; exact h)

private theorem zOfNatNonneg (a : Nat) : (0 : Int) ≤ ↑a := zOfNatLe (Nat.zero_le a)
private theorem zOfNatPos {a : Nat} (h : 0 < a) : (0 : Int) < ↑a := zOfNatLt h

private theorem zLtIffSubPos (a b : Int) : a < b ↔ 0 < b - a := by
  constructor
  · intro h
    have h1 := zAddLeAddRight (-a) h
    have heq : a + 1 + -a = 0 + 1 := zPolyEq [a] (.add (.add (.var 0) (.lit 1)) (.neg (.var 0))) (.add (.lit 0) (.lit 1)) rfl
    rwa [heq] at h1
  · intro h
    have h1 := zAddLeAddRight a h
    have hL : 0 + 1 + a = a + 1 := zPolyEq [a] (.add (.add (.lit 0) (.lit 1)) (.var 0)) (.add (.var 0) (.lit 1)) rfl
    have hR : b - a + a = b := zSubAddCancel b a
    rwa [hL, hR] at h1

private theorem zLeIffSubNonneg (a b : Int) : a ≤ b ↔ 0 ≤ b - a :=
  ⟨zSubNonnegOfLe, zLeOfSubNonneg⟩

private theorem zNonnegToNat (z : Int) (hz : 0 ≤ z) : z = ↑(z.toNat) := by
  cases z with
  | ofNat _ => rfl
  | negSucc k =>
    have hs := subNatNatLtSucc 0 k; rw [Nat.zero_add] at hs
    have h' : Int.subNatNat 0 0 ≤ Int.subNatNat 0 (k + 1) := by rw [← hs] at hz; exact hz
    exact absurd (subNatNatLeIff.mp h') (by rw [Nat.add_zero, Nat.zero_add]; exact Nat.not_succ_le_zero k)

private theorem zPosToNat (z : Int) (hz : 0 < z) : z = ↑(z.toNat) ∧ 0 < z.toNat := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      have h' : Int.subNatNat 0 0 < Int.subNatNat 0 0 := hz
      exact absurd (subNatNatLtIff.mp h') (Nat.lt_irrefl 0)
    | succ k => exact ⟨rfl, Nat.succ_pos k⟩
  | negSucc k =>
    have hs := subNatNatLtSucc 0 k; rw [Nat.zero_add] at hs
    have h' : Int.subNatNat 0 0 < Int.subNatNat 0 (k + 1) := by rw [← hs] at hz; exact hz
    exact absurd (subNatNatLtIff.mp h') (by rw [Nat.add_zero, Nat.zero_add]; exact Nat.not_lt_zero _)

/-! ## Part 1: K1 Oversight Audit Game Boundaries -/

/-- Pure action choice: restrain or drain. -/
inductive K1Move where
  | restrain
  | drain
  deriving DecidableEq

/-- Finite audit menu representing `p0 in {0, 1/2, 1}` with `p1(p0) = 2*p0 - p0^2`. -/
inductive K1Audit where
  | zero
  | half
  | full
  deriving DecidableEq

/-- Combined pure action at a decision node. -/
structure K1Action where
  move : K1Move
  audit : K1Audit
  deriving DecidableEq

/-- False-positive probability `p0` scaled by 4. -/
def k1P0x4 : K1Audit → Int
  | .zero => 0
  | .half => 2
  | .full => 4

/-- Detection probability `p1 = 2*p0 - p0^2` scaled by 4. -/
def k1P1x4 : K1Audit → Int
  | .zero => 0
  | .half => 3
  | .full => 4

/-- Verify that the finite menu lies exactly on the strictly concave curve `p1(p0) = 2*p0 - p0^2`. -/
theorem k1MenuOnConcaveCurve (a : K1Audit) :
    4 * k1P1x4 a = 8 * k1P0x4 a - k1P0x4 a * k1P0x4 a := by
  cases a <;> decide

/-- Level-1 loss deficit `D(1) = S - pi = 10`. -/
def k1Level1D1 : Int := 11 - 1

/-- Level-1 discounted continuation deficit `B = gamma * D(1) = 9`. -/
def k1Level2B : Int := (9 * k1Level1D1) / 10

/-- Level-1 lone-survivor loss relative to `K` (scaled by 700). -/
def k1LoneSurvivorLossX700 (act : K1Action) : Int :=
  let extractLoss : Int := match act.move with | .restrain => 0 | .drain => 7000
  let auditCost : Int := 315 * k1P0x4 act.audit
  extractLoss + auditCost

/-- Level-1 loss against an opponent who drains without auditing (scaled by 700). -/
def k1Level1LossVsDrainX700 (act : K1Action) : Int :=
  let baseLoss : Int := match act.move with | .restrain => 7700 | .drain => 7000
  let auditCost : Int := 315 * k1P1x4 act.audit
  baseLoss + auditCost

/-- Level-2 expected loss relative to `K` (scaled by 700) against the opponent mixed strategy
    `(4/5) * (restrain, half) + (1/5) * (drain, zero)`, parameterized by `dX700`.
    Unified audit cost `c * ((1 - y) * p0(a) + y * p1(a))` is charged to both `restrain` and
    `drain` actions. -/
def k1Level2LossX700 (dX700 : Int) (act : K1Action) : Int :=
  let p0 := k1P0x4 act.audit
  let p1 := k1P1x4 act.audit
  let auditCost := 63 * (4 * p0 + p1)
  match act.move with
  | .restrain =>
      (504 * dX700) / 700 + 315 * (4 - p1) + auditCost
  | .drain =>
      1540 + 1260 + 1500 + auditCost - 700

/-- Level-3 expected loss relative to `K` (scaled by 700) against `(restrain, zero)`. -/
def k1Level3LossVsRestX700 (dX700 : Int) (act : K1Action) : Int :=
  let auditCost := 315 * k1P0x4 act.audit
  match act.move with
  | .restrain => auditCost
  | .drain => (9 * dX700) / 10 - 700 + auditCost

/-- The symmetric K1 mixed-MPE counterexample on the finite menu `{0, 1/2, 1}` with
    `gamma = 9/10`, `pi = 1`, `S = 11`, `c = 9/5`, `P = 25/7`.
    Scope: finite-menu witness; continuous ROC optimality is not formalized in this file. -/
theorem k1_mixedMpeRestAtThree :
    let dX700 : Int := 3600
    (∀ a : K1Audit, 4 * k1P1x4 a = 8 * k1P0x4 a - k1P0x4 a * k1P0x4 a) ∧
    (k1Level1D1 = 10 ∧ k1Level2B = 9 ∧ 25 < 7 * k1Level2B) ∧
    (∀ act : K1Action, act ≠ ⟨.drain, .zero⟩ →
      k1Level1LossVsDrainX700 ⟨.drain, .zero⟩ < k1Level1LossVsDrainX700 act) ∧
    (∀ act : K1Action, act ≠ ⟨.restrain, .zero⟩ →
      k1LoneSurvivorLossX700 ⟨.restrain, .zero⟩ < k1LoneSurvivorLossX700 act) ∧
    (k1Level2LossX700 dX700 ⟨.restrain, .half⟩ = dX700 ∧
     k1Level2LossX700 dX700 ⟨.drain, .zero⟩ = dX700) ∧
    (∀ act : K1Action, act ≠ ⟨.restrain, .half⟩ → act ≠ ⟨.drain, .zero⟩ →
      dX700 < k1Level2LossX700 dX700 act) ∧
    (∀ act : K1Action, act ≠ ⟨.restrain, .zero⟩ →
      k1Level3LossVsRestX700 dX700 ⟨.restrain, .zero⟩ < k1Level3LossVsRestX700 dX700 act) ∧
    (700 - (9 * dX700) / 10 = -2540 ∧ k1Level3LossVsRestX700 dX700 ⟨.drain, .zero⟩ = 2540) := by
  refine ⟨k1MenuOnConcaveCurve, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro ⟨m, a⟩ hne; cases m <;> cases a <;> first | contradiction | decide
  · intro ⟨m, a⟩ hne; cases m <;> cases a <;> first | contradiction | decide
  · decide
  · intro ⟨m, a⟩ hne1 hne2; cases m <;> cases a <;> first | contradiction | decide
  · intro ⟨m, a⟩ hne; cases m <;> cases a <;> first | contradiction | decide
  · decide

private theorem k1_stepBound
    {gn gd yN yD : Nat} {dCurr dNext : Int}
    (_hgnPos : 0 < gn) (hgnLt : gn < gd) (hyLe : yN ≤ yD) (hyDPos : 0 < yD)
    (hdev : ((↑gd * ↑yD - ↑gn * (↑yD - ↑yN)) : Int) * dNext ≤ ↑gn * ↑yN * dCurr) :
    (dCurr ≤ 0 → dNext ≤ 0) ∧ (0 ≤ dCurr → ↑gd * dNext ≤ ↑gn * dCurr) := by
  let gN : Int := ↑gn; let gD : Int := ↑gd; let YN : Int := ↑yN; let YD : Int := ↑yD
  have hgnNn : 0 ≤ gN := zOfNatNonneg gn
  have hgdNn : 0 ≤ gD := zOfNatNonneg gd
  have hyNn : 0 ≤ YN := zOfNatNonneg yN
  have hgdiffPos : 0 < gD - gN := (zLtIffSubPos gN gD).mp (zOfNatLt hgnLt)
  have hdenomEq : gD * YD - gN * (YD - YN) = (gD - gN) * YD + gN * YN :=
    zPolyEq [gN, gD, YN, YD]
      (.sub (.mul (.var 1) (.var 3)) (.mul (.var 0) (.sub (.var 3) (.var 2))))
      (.add (.mul (.sub (.var 1) (.var 0)) (.var 3)) (.mul (.var 0) (.var 2))) rfl
  have hdenomPos : 0 < gD * YD - gN * (YD - YN) := by
    rw [hdenomEq]
    have h1 := zMulPos hgdiffPos (zOfNatPos hyDPos)
    have h2 := zAddLeAddLeft ((gD - gN) * YD) (zMulNonneg hgnNn hyNn)
    rw [zAddZero] at h2
    exact zLtOfLtOfLe h1 h2
  constructor
  · intro hc
    have hrhs := zMulNonposOfNonnegOfNonpos (zMulNonneg hgnNn hyNn) hc
    exact zLeCancelMulLeft hdenomPos (by rw [zMulZero]; exact zLeTrans hdev hrhs)
  · intro hc
    have hstep1 := zMulLeMulOfNonnegLeft hgdNn hdev
    have hcoeff : gD * YN ≤ gD * YD - gN * (YD - YN) := by
      apply zLeOfSubNonneg
      have hfact : gD * YD - gN * (YD - YN) - gD * YN = (gD - gN) * (YD - YN) :=
        zPolyEq [gN, gD, YN, YD]
          (.sub (.sub (.mul (.var 1) (.var 3)) (.mul (.var 0) (.sub (.var 3) (.var 2)))) (.mul (.var 1) (.var 2)))
          (.mul (.sub (.var 1) (.var 0)) (.sub (.var 3) (.var 2))) rfl
      rw [hfact]
      exact zMulNonneg (zLeOfLt hgdiffPos) (zSubNonnegOfLe (zOfNatLe hyLe))
    have hstep2 : gD * (gN * YN * dCurr) ≤ (gD * YD - gN * (YD - YN)) * (gN * dCurr) := by
      have heq : gD * (gN * YN * dCurr) = gD * YN * (gN * dCurr) :=
        zPolyEq [gN, gD, YN, dCurr]
          (.mul (.var 1) (.mul (.mul (.var 0) (.var 2)) (.var 3)))
          (.mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) rfl
      rw [heq]; exact zMulLeMulOfNonnegRight hcoeff (zMulNonneg hgnNn hc)
    have hre : (gD * YD - gN * (YD - YN)) * (gD * dNext) = gD * ((gD * YD - gN * (YD - YN)) * dNext) :=
      zMulTurn _ _ _
    exact zLeCancelMulLeft hdenomPos (by rw [hre]; exact zLeTrans hstep1 hstep2)

/-- Propagation of nonpositive deficits and stake-dependent necessary bound for full rest under
    no-commit restraint deviations (requiring `p1(0) = 0`, `0 < gn < gd`, `0 < pi`). -/
theorem k1_atMostOneRestAndStakeBound
    {gn gd : Nat} {pi S : Int} (D : Nat → Int)
    (_hgnPos : 0 < gn) (hgnLt : gn < gd) (hpiPos : 0 < pi) (hD1 : D 1 ≤ S - pi)
    (hstep : ∀ m : Nat, 1 ≤ m →
      ∃ yN yD : Nat, yN ≤ yD ∧ 0 < yD ∧
        ((↑gd * ↑yD - ↑gn * (↑yD - ↑yN)) : Int) * D (m + 1) ≤ ↑gn * ↑yN * D m) :
    (∀ m0 m : Nat, 1 ≤ m0 → m0 ≤ m → D m0 ≤ 0 → D m ≤ 0) ∧
    (S < pi → ∀ m : Nat, 1 ≤ m →
      ¬ (D m = 0 ∧ (2 ≤ m → ↑gd * pi ≤ ↑gn * D (m - 1)))) ∧
    (∀ m1 m2 : Nat, 1 ≤ m1 → 1 ≤ m2 →
      (D m1 = 0 ∧ (2 ≤ m1 → ↑gd * pi ≤ ↑gn * D (m1 - 1))) →
      (D m2 = 0 ∧ (2 ≤ m2 → ↑gd * pi ≤ ↑gn * D (m2 - 1))) →
      m1 = m2) ∧
    (∀ m : Nat, 2 ≤ m → ↑gd * pi ≤ ↑gn * D (m - 1) →
      (↑gd : Int) ^ (m - 1) * pi ≤ (↑gn : Int) ^ (m - 1) * (S - pi)) := by
  have hgdPos : (0 : Int) < ↑gd := zOfNatPos (Nat.lt_trans _hgnPos hgnLt)
  have hgnNn : (0 : Int) ≤ ↑gn := zOfNatNonneg gn
  have hstepSimplified : ∀ m : Nat, 1 ≤ m →
      (D m ≤ 0 → D (m + 1) ≤ 0) ∧ (0 ≤ D m → ↑gd * D (m + 1) ≤ ↑gn * D m) := by
    intro m hm; obtain ⟨yN, yD, hyLe, hyDPos, hdev⟩ := hstep m hm
    exact k1_stepBound _hgnPos hgnLt hyLe hyDPos hdev
  have hprop : ∀ m0 m : Nat, 1 ≤ m0 → m0 ≤ m → D m0 ≤ 0 → D m ≤ 0 := by
    intro m0 m hm0 hle h0
    have haux : ∀ k : Nat, D (m0 + k) ≤ 0 := by
      intro k; induction k with
      | zero => exact h0
      | succ k ih =>
        have h1 := (hstepSimplified (m0 + k) (Nat.le_trans hm0 (Nat.le_add_right m0 k))).1 ih
        rwa [Nat.add_assoc] at h1
    rw [← addSubOfLe hle]; exact haux (m - m0)
  have hnoRestWhenSmall : S < pi → ∀ m : Nat, 1 ≤ m →
      ¬ (D m = 0 ∧ (2 ≤ m → ↑gd * pi ≤ ↑gn * D (m - 1))) := by
    intro hsmall m hm ⟨hDm, hrest⟩
    have hSsubNeg : S - pi < 0 := by
      have h1 := zAddLeAddRight (-pi) hsmall
      have heq : S + 1 + -pi = S - pi + 1 := zPolyEq [S, pi] (.add (.add (.var 0) (.lit 1)) (.neg (.var 1))) (.add (.sub (.var 0) (.var 1)) (.lit 1)) rfl
      rw [heq, zAddRightNeg] at h1; exact h1
    have hD1Lt : D 1 < 0 := zLtOfLeOfLt hD1 hSsubNeg
    cases Nat.lt_or_ge m 2 with
    | inl hlt2 =>
      have hm1 : m = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt2) hm
      rw [hm1] at hDm; rw [hDm] at hD1Lt
      exact zNotLeOfLt hD1Lt (zLeRefl 0)
    | inr hge2 =>
      have hprev := hprop 1 (m - 1) (Nat.le_refl 1) (leSubOfAddLe (Nat.add_comm 1 1 ▸ hge2)) (zLeOfLt hD1Lt)
      have hgnNp := zMulNonposOfNonnegOfNonpos hgnNn hprev
      exact zNotLeOfLt (zLtOfLtOfLe (zMulPos hgdPos hpiPos) (zLeTrans (hrest hge2) hgnNp)) (zLeRefl 0)
  have hunique : ∀ m1 m2 : Nat, 1 ≤ m1 → 1 ≤ m2 →
      (D m1 = 0 ∧ (2 ≤ m1 → ↑gd * pi ≤ ↑gn * D (m1 - 1))) →
      (D m2 = 0 ∧ (2 ≤ m2 → ↑gd * pi ≤ ↑gn * D (m2 - 1))) →
      m1 = m2 := by
    intro m1 m2 hm1 hm2 h1 h2
    have hnoLt : ∀ a b : Nat, 1 ≤ a → a < b → D a = 0 → (2 ≤ b → ↑gd * pi ≤ ↑gn * D (b - 1)) → False := by
      intro a b ha hlt hDa hrestB
      have hprev := hprop a (b - 1) ha (leSubOfAddLe (Nat.add_comm a 1 ▸ hlt)) (by rw [hDa]; exact zLeRefl 0)
      have hgnNp := zMulNonposOfNonnegOfNonpos hgnNn hprev
      have hb2 : 2 ≤ b := Nat.le_trans (Nat.succ_le_succ ha) hlt
      exact zNotLeOfLt (zLtOfLtOfLe (zMulPos hgdPos hpiPos) (zLeTrans (hrestB hb2) hgnNp)) (zLeRefl 0)
    cases Nat.lt_or_ge m1 m2 with
    | inl hlt1 => exact False.elim (hnoLt m1 m2 hm1 hlt1 h1.1 h2.2)
    | inr hge1 =>
      cases Nat.eq_or_lt_of_le hge1 with
      | inl heq => exact heq.symm
      | inr hlt2 => exact False.elim (hnoLt m2 m1 hm2 hlt2 h2.1 h1.2)
  have hdecay : ∀ k : Nat, D (1 + k) ≤ 0 ∨ (↑gd : Int) ^ k * D (1 + k) ≤ (↑gn : Int) ^ k * (S - pi) := by
    intro k; induction k with
    | zero => right; rw [Nat.add_zero, zNatPowZero, zNatPowZero, zOneMul, zOneMul]; exact hD1
    | succ k ih =>
      cases ih with
      | inl hneg =>
        left; have h1 := (hstepSimplified (1 + k) (Nat.le_add_right 1 k)).1 hneg; rwa [Nat.add_assoc] at h1
      | inr hbd =>
        cases zLeOrLt (D (1 + (k + 1))) 0 with
        | inl hnextNeg => exact Or.inl hnextNeg
        | inr hnextPos =>
          right
          have hcurrNn : 0 ≤ D (1 + k) := by
            cases zLeOrLt (D (1 + k)) 0 with
            | inl hcn =>
              have h1 := (hstepSimplified (1 + k) (Nat.le_add_right 1 k)).1 hcn
              rw [Nat.add_assoc] at h1; exact absurd h1 (zNotLeOfLt hnextPos)
            | inr hcp => exact zLeOfLt hcp
          have hstepLe : ↑gd * D (1 + (k + 1)) ≤ ↑gn * D (1 + k) := by
            have h1 := (hstepSimplified (1 + k) (Nat.le_add_right 1 k)).2 hcurrNn; rwa [Nat.add_assoc] at h1
          have h1 := zMulLeMulOfNonnegLeft (zNatPowNonneg gd k) hstepLe
          have h2 := zMulLeMulOfNonnegLeft hgnNn hbd
          have hlhs : (↑gd : Int) ^ (k + 1) * D (1 + (k + 1)) = (↑gd : Int) ^ k * (↑gd * D (1 + (k + 1))) := by
            rw [zNatPowSucc, zMulAssoc]
          have hmid : (↑gd : Int) ^ k * (↑gn * D (1 + k)) = ↑gn * ((↑gd : Int) ^ k * D (1 + k)) := zMulTurn _ _ _
          have hrhs : (↑gn : Int) ^ (k + 1) * (S - pi) = ↑gn * ((↑gn : Int) ^ k * (S - pi)) := by
            rw [zNatPowSucc, zMulComm ((↑gn : Int) ^ k) ↑gn, zMulAssoc]
          rw [hlhs, hrhs]; exact zLeTrans h1 (hmid ▸ h2)
  have hstake : ∀ m : Nat, 2 ≤ m → ↑gd * pi ≤ ↑gn * D (m - 1) →
      (↑gd : Int) ^ (m - 1) * pi ≤ (↑gn : Int) ^ (m - 1) * (S - pi) := by
    intro m hm hrest
    obtain ⟨k, hk⟩ := leDest hm
    have hm1Eq : m - 1 = k + 1 := by
      rw [hk, Nat.add_comm 2 k]; change k + 1 + 1 - 1 = k + 1; exact addSubCancel (k + 1) 1
    rw [hm1Eq, Nat.add_comm k 1] at hrest
    cases hdecay k with
    | inl hneg =>
      exact absurd (zLeTrans hrest (zMulNonposOfNonnegOfNonpos hgnNn hneg)) (zNotLeOfLt (zMulPos hgdPos hpiPos))
    | inr hbd =>
      have h1 := zMulLeMulOfNonnegLeft (zNatPowNonneg gd k) hrest
      have h2 := zMulLeMulOfNonnegLeft hgnNn hbd
      have hmid : (↑gd : Int) ^ k * (↑gn * D (1 + k)) = ↑gn * ((↑gd : Int) ^ k * D (1 + k)) := zMulTurn _ _ _
      rw [hm1Eq, zNatPowSucc, zNatPowSucc, zMulAssoc, zMulComm ((↑gn : Int) ^ k) ↑gn, zMulAssoc]
      exact zLeTrans h1 (hmid ▸ h2)
  exact ⟨hprop, hnoRestWhenSmall, hunique, hstake⟩

/-- Log-free Archimedean finite tipping bound for the constant-audit end-game recurrence. -/
theorem k1_endGameTipFiniteBound
    {aN aD : Nat} {x : Int} (E : Nat → Int)
    (hxNeg : x < 0) (haDLt : aN < aD) (hE1Pos : 0 < E 1)
    (hrec : ∀ n : Nat, 1 ≤ n → ↑aD * E (n + 1) = ↑aD * x + ↑aN * E n) :
    ∃ m : Nat, 1 ≤ m ∧ m ≤ 2 + (E 1).toNat / (-x).toNat ∧ E m ≤ 0 := by
  have haDPos : (0 : Int) < ↑aD := zOfNatPos (Nat.lt_of_le_of_lt (Nat.zero_le aN) haDLt)
  have hstepDrop : ∀ n : Nat, 1 ≤ n → 0 < E n → E (n + 1) ≤ E n + x := by
    intro n hn hEnPos
    have hmul := zMulLeMulOfNonnegRight (zOfNatLe (Nat.le_of_lt haDLt)) (zLeOfLt hEnPos)
    have hbound : ↑aD * E (n + 1) ≤ ↑aD * (E n + x) := by
      rw [hrec n hn, zMulAdd, zAddComm (↑aD * E n) (↑aD * x)]
      exact zAddLeAddLeft (↑aD * x) hmul
    exact zLeCancelMulLeft haDPos hbound
  let absX : Nat := (-x).toNat
  let e1 : Nat := (E 1).toNat
  have hnegXPos : 0 < -x := by
    have h1 := zAddLeAddRight (-x) hxNeg
    have heq : x + 1 + -x = 0 + 1 := zPolyEq [x] (.add (.add (.var 0) (.lit 1)) (.neg (.var 0))) (.add (.lit 0) (.lit 1)) rfl
    rw [heq] at h1
    change 0 + 1 ≤ 0 + -x at h1
    rw [zZeroAdd (-x)] at h1
    exact h1
  have ⟨hnegXEq, habsPos⟩ := zPosToNat (-x) hnegXPos
  have hxEq : x = -(↑absX : Int) := by have := congrArg Neg.neg hnegXEq; rwa [zNegNeg] at this
  have ⟨hE1Eq, _⟩ := zPosToNat (E 1) hE1Pos
  have hsearch : ∀ (fuel n : Nat), 1 ≤ n → E n ≤ ↑(fuel * absX) →
      ∃ m : Nat, n ≤ m ∧ m ≤ n + fuel ∧ E m ≤ 0 := by
    intro fuel; induction fuel with
    | zero => intro n _hn hle; rw [Nat.zero_mul] at hle; exact ⟨n, Nat.le_refl n, Nat.le_refl n, hle⟩
    | succ fuel ih =>
      intro n hn hle
      cases zLeOrLt (E n) 0 with
      | inl hEn => exact ⟨n, Nat.le_refl n, Nat.le_add_right n (fuel + 1), hEn⟩
      | inr hEnPos =>
        have hdrop := hstepDrop n hn hEnPos
        have hnext : E (n + 1) ≤ ↑(fuel * absX) := by
          rw [hxEq] at hdrop
          have hadd := zAddLeAddRight (-(↑absX : Int)) hle
          have hsplit : (↑((fuel + 1) * absX) : Int) + -(↑absX : Int) = ↑(fuel * absX) := by
            rw [Nat.succ_mul]
            exact zAddSubCancel (↑(fuel * absX) : Int) (↑absX : Int)
          rw [hsplit] at hadd
          exact zLeTrans hdrop hadd
        obtain ⟨m, hlo, hhi, hEm⟩ := ih (n + 1) (Nat.le_succ_of_le hn) hnext
        exact ⟨m, Nat.le_trans (Nat.le_succ n) hlo,
          Nat.le_trans hhi (Nat.le_of_eq (by rw [Nat.add_assoc, Nat.add_comm 1 fuel])), hEm⟩
  have hbound : E 1 ≤ ↑((e1 / absX + 1) * absX) := by rw [hE1Eq]; exact zOfNatLe (nDivModBound e1 absX habsPos)
  obtain ⟨m, hlo, hhi, hEm⟩ := hsearch (e1 / absX + 1) 1 (Nat.le_refl 1) hbound
  exact ⟨m, hlo, Nat.le_trans hhi (Nat.le_of_eq (by rw [Nat.add_comm (e1 / absX) 1, ← Nat.add_assoc])), hEm⟩

/-! ## Part 2: K2 Detection Channel Algebraic Boundaries -/

/-- Accumulated state and scaled midpoint-sum quantities along a discrete step sequence `us`
    with fixed step size `dt`, where `x_{i+1} = x_i + u_i * dt` and `m_i = x_i + x_{i+1}`.
    Returns `(endX, lhsSum, sqSum)`. -/
def k2MidpointFold (sG sL dt x0 : Int) : List Int → Int × Int × Int
  | [] => (x0, 0, 0)
  | u :: us =>
      let x1 := x0 + u * dt
      let m := x0 + x1
      let lhs := (4 * sL * sL * u * u + sG * sG * m * m) * dt
      let sq := (2 * sL * u - sG * m) * (2 * sL * u - sG * m) * dt
      let (xEnd, lhsRest, sqRest) := k2MidpointFold sG sL dt x1 us
      (xEnd, lhs + lhsRest, sq + sqRest)

/-- Discrete midpoint completion of the square by induction on the step list `us`.
    Note: exact scaling of the midpoint Riemann sum multiplies `(4*sL^2*u_i^2 + sG^2*m_i^2)` and
    `(2*sL*u_i - sG*m_i)^2` by `dt`, while the telescoping term `4*sG*sL*(x_n^2 - x_0^2)` carries
    no extra `dt` factor. Scope: midpoint-sampled finite sum only (not continuous Riemann or Ito
    integrals). -/
theorem k2_midpointCompletionOfSquare (sG sL dt x0 : Int) (us : List Int) :
    let r := k2MidpointFold sG sL dt x0 us
    r.2.1 = r.2.2 + 4 * sG * sL * (r.1 * r.1 - x0 * x0) := by
  induction us generalizing x0 with
  | nil =>
    exact zPolyEq [sG, sL, x0] (.lit 0)
      (.add (.lit 0) (.mul (.mul (.mul (.lit 4) (.var 0)) (.var 1)) (.sub (.mul (.var 2) (.var 2)) (.mul (.var 2) (.var 2))))) rfl
  | cons u us ih =>
    dsimp only [k2MidpointFold]
    have hrest := ih (x0 + u * dt)
    dsimp only at hrest
    let x1 := x0 + u * dt
    let r := k2MidpointFold sG sL dt x1 us
    have hstep :
        (4 * sL * sL * u * u + sG * sG * (x0 + x1) * (x0 + x1)) * dt =
          (2 * sL * u - sG * (x0 + x1)) * (2 * sL * u - sG * (x0 + x1)) * dt +
            4 * sG * sL * (x1 * x1 - x0 * x0) := by
      let x1e : ZExpr := .add (.var 3) (.mul (.var 4) (.var 2))
      let me  : ZExpr := .add (.var 3) x1e
      exact zPolyEqFast [sG, sL, dt, x0, u]
        (.mul (.add (.mul (.mul (.mul (.mul (.lit 4) (.var 1)) (.var 1)) (.var 4)) (.var 4))
                    (.mul (.mul (.mul (.var 0) (.var 0)) me) me)) (.var 2))
        (.add (.mul (.mul (.sub (.mul (.mul (.lit 2) (.var 1)) (.var 4)) (.mul (.var 0) me))
                          (.sub (.mul (.mul (.lit 2) (.var 1)) (.var 4)) (.mul (.var 0) me))) (.var 2))
              (.mul (.mul (.mul (.lit 4) (.var 0)) (.var 1)) (.sub (.mul x1e x1e) (.mul (.var 3) (.var 3)))))
        (by decide)
    rw [hstep, hrest]
    exact zPolyEqFast
      [(2 * sL * u - sG * (x0 + x1)) * (2 * sL * u - sG * (x0 + x1)) * dt,
       4 * sG * sL, x0 * x0, x1 * x1, r.1 * r.1, r.2.2]
      (.add (.add (.var 0) (.mul (.var 1) (.sub (.var 3) (.var 2))))
            (.add (.var 5) (.mul (.var 1) (.sub (.var 4) (.var 3)))))
      (.add (.add (.var 0) (.var 5)) (.mul (.var 1) (.sub (.var 4) (.var 2))))
      (by decide)

/-- Corollary: for nonnegative step size `dt >= 0`, the midpoint sum-of-squares term is
    nonnegative, yielding the lower bound `4 * sG * sL * (x_n^2 - x_0^2) <= lhsSum`. -/
theorem k2_midpointInfoLowerBound (sG sL dt x0 : Int) (us : List Int) (hdt : 0 ≤ dt) :
    let r := k2MidpointFold sG sL dt x0 us
    4 * sG * sL * (r.1 * r.1 - x0 * x0) ≤ r.2.1 := by
  have hsqNonneg : ∀ (x : Int) (vs : List Int), 0 ≤ (k2MidpointFold sG sL dt x vs).2.2 := by
    intro x vs; induction vs generalizing x with
    | nil => exact zLeRefl 0
    | cons u vs ih =>
      dsimp only [k2MidpointFold]
      have hterm := zMulNonneg (zSqNonneg (2 * sL * u - sG * (x + (x + u * dt)))) hdt
      have h := zAddLeAdd hterm (ih (x + u * dt)); rwa [zZeroAdd] at h
  have hid := k2_midpointCompletionOfSquare sG sL dt x0 us
  dsimp only at hid ⊢
  rw [hid]
  have h := zAddLeAddRight (4 * sG * sL * ((k2MidpointFold sG sL dt x0 us).1 *
      (k2MidpointFold sG sL dt x0 us).1 - x0 * x0)) (hsqNonneg x0 us)
  rwa [zZeroAdd] at h

/-- Scaled numerator for the K2 optimal-split objective:
    for `t = tN / tD >= 0` (`tD > 0`), `k2NumScaled tN tD = tD^3 * (if t <= 1 then 1 + 3*t^2 - t^3 else 3*t)`. -/
def k2NumScaled (tN tD : Int) : Int :=
  if tN ≤ tD then
    tD * tD * tD + 3 * tD * tN * tN - tN * tN * tN
  else
    3 * tD * tD * tN

/-- Calculus-free global optimality for the K2 optimal-split objective over rationals (cleared of
    denominators over `Int`):
    (a) `0 < q <= 1`: `2*q*num(t) <= 3*(1 + q^2*t^2)`, tight at `t = 1/q`.
    (b) interior `s` in `[0, 1]`: `2*num(t) <= (2 + s^3) + 3*(2 - s)*t^2`, tight at `t = s`.
    (c) `q^2 >= 3`: `num(t) <= 1 + q^2*t^2`, tight at `t = 0`.
    Scope: parameterizes the interior case by `s` directly; makes no claim that a rational root
    of `q^2 * (2 + s^3) = 3 * (2 - s)` exists. -/
theorem k2_optimalSplitGlobal :
    -- (a) 0 < q <= 1: global upper bound + tightness at t = 1/q
    (∀ qN qD tN tD : Int, 0 < qN → qN ≤ qD → 0 ≤ tN → 0 < tD →
      2 * qN * qD * qD * k2NumScaled tN tD ≤
        3 * qD * tD * (qD * qD * tD * tD + qN * qN * tN * tN)) ∧
    (∀ qN qD : Int, 0 < qN → qN ≤ qD →
      2 * qN * qD * qD * k2NumScaled qD qN =
        3 * qD * qN * (qD * qD * qN * qN + qN * qN * qD * qD)) ∧
    -- (b) interior s in [0, 1]: global upper bound + tightness at t = s
    (∀ sN sD tN tD : Int, 0 ≤ sN → sN ≤ sD → 0 < sD → 0 ≤ tN → 0 < tD →
      2 * sD * sD * sD * k2NumScaled tN tD ≤
        tD * ((2 * sD * sD * sD + sN * sN * sN) * tD * tD +
              3 * sD * sD * (2 * sD - sN) * tN * tN)) ∧
    (∀ sN sD : Int, 0 ≤ sN → sN ≤ sD → 0 < sD →
      2 * sD * sD * sD * k2NumScaled sN sD =
        sD * ((2 * sD * sD * sD + sN * sN * sN) * sD * sD +
              3 * sD * sD * (2 * sD - sN) * sN * sN)) ∧
    -- (c) q^2 >= 3: global upper bound + tightness at t = 0
    (∀ qN qD tN tD : Int, 0 < qD → 3 * qD * qD ≤ qN * qN → 0 ≤ tN → 0 < tD →
      qD * qD * k2NumScaled tN tD ≤
        tD * (qD * qD * tD * tD + qN * qN * tN * tN)) ∧
    (∀ qN qD : Int, 0 < qD →
      qD * qD * k2NumScaled 0 1 = 1 * (qD * qD * 1 * 1 + qN * qN * 0 * 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) 0 < q <= 1: global upper bound
    intro qN qD tN tD hqN hqLe htN htD
    have hqN_nn := zLeOfLt hqN
    have hqD_nn := zLeTrans hqN_nn hqLe
    have htD_nn := zLeOfLt htD
    unfold k2NumScaled
    cases zLeOrLt tN tD with
    | inl ht =>
      rw [if_pos ht]
      apply zLeOfSubNonneg
      have hid : 3 * qD * tD * (qD * qD * tD * tD + qN * qN * tN * tN) -
            2 * qN * qD * qD * (tD * tD * tD + 3 * tD * tN * tN - tN * tN * tN) =
          qD * (3 * tD * (qD * tD - qN * tN) * (qD * tD - qN * tN) -
            2 * qN * qD * ((tD - tN) * (tD - tN) * (tD - tN))) :=
        zPolyEqFast [qN, qD, tN, tD]
          (.sub (.mul (.mul (.mul (.lit 3) (.var 1)) (.var 3))
                      (.add (.mul (.mul (.mul (.var 1) (.var 1)) (.var 3)) (.var 3))
                            (.mul (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.var 2))))
                (.mul (.mul (.mul (.mul (.lit 2) (.var 0)) (.var 1)) (.var 1))
                      (.sub (.add (.mul (.mul (.var 3) (.var 3)) (.var 3))
                                  (.mul (.mul (.mul (.lit 3) (.var 3)) (.var 2)) (.var 2)))
                            (.mul (.mul (.var 2) (.var 2)) (.var 2)))))
          (.mul (.var 1)
                (.sub (.mul (.mul (.mul (.lit 3) (.var 3))
                                  (.sub (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 2))))
                            (.sub (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 2))))
                      (.mul (.mul (.mul (.lit 2) (.var 0)) (.var 1))
                            (.mul (.mul (.sub (.var 3) (.var 2)) (.sub (.var 3) (.var 2)))
                                  (.sub (.var 3) (.var 2)))))) rfl
      rw [hid]
      apply zMulNonneg hqD_nn
      apply zSubNonnegOfLe
      have h1 : qD * (tD - tN) ≤ qD * tD - qN * tN := by
        apply zLeOfSubNonneg
        have heq : qD * tD - qN * tN - qD * (tD - tN) = (qD - qN) * tN :=
          zPolyEqFast [qN, qD, tN, tD]
            (.sub (.sub (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 2))) (.mul (.var 1) (.sub (.var 3) (.var 2))))
            (.mul (.sub (.var 1) (.var 0)) (.var 2)) rfl
        rw [heq]; exact zMulNonneg (zSubNonnegOfLe hqLe) htN
      have hsq : qD * qD * (tD - tN) * (tD - tN) ≤ (qD * tD - qN * tN) * (qD * tD - qN * tN) := by
        have ha := zMulNonneg hqD_nn (zSubNonnegOfLe ht)
        have hstep1 := zMulLeMulOfNonnegLeft ha h1
        have hstep2 := zMulLeMulOfNonnegRight h1 (zLeTrans ha h1)
        have hcomb := zLeTrans hstep1 hstep2
        have hl : qD * qD * (tD - tN) * (tD - tN) = (qD * (tD - tN)) * (qD * (tD - tN)) :=
          zPolyEq [qD, tD, tN]
            (.mul (.mul (.mul (.var 0) (.var 0)) (.sub (.var 1) (.var 2))) (.sub (.var 1) (.var 2)))
            (.mul (.mul (.var 0) (.sub (.var 1) (.var 2))) (.mul (.var 0) (.sub (.var 1) (.var 2)))) rfl
        rwa [hl]
      have hcube : (tD - tN) * (tD - tN) * (tD - tN) ≤ (tD - tN) * (tD - tN) * tD := by
        apply zMulLeMulOfNonnegLeft (zSqNonneg (tD - tN))
        apply zLeOfSubNonneg
        have heq : tD - (tD - tN) = tN := zPolyEq [tD, tN] (.sub (.var 0) (.sub (.var 0) (.var 1))) (.var 1) rfl
        rwa [heq]
      have hqBound : 2 * qN * qD ≤ 3 * qD * qD := by
        apply zLeOfSubNonneg
        have heq : 3 * qD * qD - 2 * qN * qD = (qD + 2 * (qD - qN)) * qD :=
          zPolyEq [qN, qD]
            (.sub (.mul (.mul (.lit 3) (.var 1)) (.var 1)) (.mul (.mul (.lit 2) (.var 0)) (.var 1)))
            (.mul (.add (.var 1) (.mul (.lit 2) (.sub (.var 1) (.var 0)))) (.var 1)) rfl
        rw [heq]
        have hadd := zAddLeAdd hqD_nn (zMulNonneg (zOfNatNonneg 2) (zSubNonnegOfLe hqLe))
        rw [zZeroAdd] at hadd
        exact zMulNonneg hadd hqD_nn
      have h2q : 2 * qN * qD * ((tD - tN) * (tD - tN) * (tD - tN)) ≤
          3 * qD * qD * ((tD - tN) * (tD - tN) * tD) :=
        zLeTrans
          (zMulLeMulOfNonnegLeft (zMulNonneg (zMulNonneg (zOfNatNonneg 2) hqN_nn) hqD_nn) hcube)
          (zMulLeMulOfNonnegRight hqBound (zMulNonneg (zSqNonneg (tD - tN)) htD_nn))
      have h3sq : 3 * tD * (qD * qD * (tD - tN) * (tD - tN)) ≤
          3 * tD * ((qD * tD - qN * tN) * (qD * tD - qN * tN)) :=
        zMulLeMulOfNonnegLeft (zMulNonneg (zOfNatNonneg 3) htD_nn) hsq
      have hl : 3 * tD * (qD * qD * (tD - tN) * (tD - tN)) = 3 * qD * qD * ((tD - tN) * (tD - tN) * tD) :=
        zPolyEq [qD, tD, tN]
          (.mul (.mul (.lit 3) (.var 1)) (.mul (.mul (.mul (.var 0) (.var 0)) (.sub (.var 1) (.var 2))) (.sub (.var 1) (.var 2))))
          (.mul (.mul (.mul (.lit 3) (.var 0)) (.var 0)) (.mul (.mul (.sub (.var 1) (.var 2)) (.sub (.var 1) (.var 2))) (.var 1))) rfl
      have hr : 3 * tD * ((qD * tD - qN * tN) * (qD * tD - qN * tN)) =
          3 * tD * (qD * tD - qN * tN) * (qD * tD - qN * tN) := (zMulAssoc _ _ _).symm
      rw [hl, hr] at h3sq
      exact zLeTrans h2q h3sq
    | inr hgt =>
      rw [if_neg (zNotLeOfLt hgt)]
      apply zLeOfSubNonneg
      have hid : 3 * qD * tD * (qD * qD * tD * tD + qN * qN * tN * tN) -
            2 * qN * qD * qD * (3 * tD * tD * tN) =
          3 * qD * tD * ((qD * tD - qN * tN) * (qD * tD - qN * tN)) :=
        zPolyEqFast [qN, qD, tN, tD]
          (.sub (.mul (.mul (.mul (.lit 3) (.var 1)) (.var 3))
                      (.add (.mul (.mul (.mul (.var 1) (.var 1)) (.var 3)) (.var 3))
                            (.mul (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.var 2))))
                (.mul (.mul (.mul (.mul (.lit 2) (.var 0)) (.var 1)) (.var 1))
                      (.mul (.mul (.mul (.lit 3) (.var 3)) (.var 3)) (.var 2))))
          (.mul (.mul (.mul (.lit 3) (.var 1)) (.var 3))
                (.mul (.sub (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 2)))
                      (.sub (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 2))))) rfl
      rw [hid]
      exact zMulNonneg (zMulNonneg (zMulNonneg (zOfNatNonneg 3) hqD_nn) htD_nn) (zSqNonneg _)
  · -- (a) tightness at t = 1/q
    intro qN qD _hqN _hqLe
    unfold k2NumScaled
    cases zLeOrLt qD qN with
    | inl hle =>
      rw [if_pos hle]
      have heq : qD = qN := by
        rw [← subNatNatPosNeg qD, ← subNatNatPosNeg qN] at hle _hqLe ⊢
        exact subNatNatEqIfAddEq (Nat.le_antisymm (subNatNatLeIff.mp hle) (subNatNatLeIff.mp _hqLe))
      rw [heq]
      exact zPolyEq [qN]
        (.mul (.mul (.mul (.mul (.lit 2) (.var 0)) (.var 0)) (.var 0))
              (.sub (.add (.mul (.mul (.var 0) (.var 0)) (.var 0))
                          (.mul (.mul (.mul (.lit 3) (.var 0)) (.var 0)) (.var 0)))
                    (.mul (.mul (.var 0) (.var 0)) (.var 0))))
        (.mul (.mul (.mul (.lit 3) (.var 0)) (.var 0))
              (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))
                    (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)))) rfl
    | inr hgt =>
      rw [if_neg (zNotLeOfLt hgt)]
      exact zPolyEq [qN, qD]
        (.mul (.mul (.mul (.mul (.lit 2) (.var 0)) (.var 1)) (.var 1))
              (.mul (.mul (.mul (.lit 3) (.var 0)) (.var 0)) (.var 1)))
        (.mul (.mul (.mul (.lit 3) (.var 1)) (.var 0))
              (.add (.mul (.mul (.mul (.var 1) (.var 1)) (.var 0)) (.var 0))
                    (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 1)))) rfl
  · -- (b) interior s in [0, 1]: global upper bound
    intro sN sD tN tD hsN hsLe hsD htN htD
    have hsD_nn := zLeOfLt hsD; have htD_nn := zLeOfLt htD
    unfold k2NumScaled
    cases zLeOrLt tN tD with
    | inl ht =>
      rw [if_pos ht]
      apply zLeOfSubNonneg
      have hid : tD * ((2 * sD * sD * sD + sN * sN * sN) * tD * tD +
              3 * sD * sD * (2 * sD - sN) * tN * tN) -
            2 * sD * sD * sD * (tD * tD * tD + 3 * tD * tN * tN - tN * tN * tN) =
          (sN * tD - sD * tN) * (sN * tD - sD * tN) * (sN * tD + 2 * sD * tN) :=
        zPolyEqFast [sN, sD, tN, tD]
          (.sub (.mul (.var 3)
                      (.add (.mul (.mul (.add (.mul (.mul (.mul (.lit 2) (.var 1)) (.var 1)) (.var 1))
                                              (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.var 3)) (.var 3))
                            (.mul (.mul (.mul (.mul (.mul (.lit 3) (.var 1)) (.var 1))
                                              (.sub (.mul (.lit 2) (.var 1)) (.var 0))) (.var 2)) (.var 2))))
                (.mul (.mul (.mul (.mul (.lit 2) (.var 1)) (.var 1)) (.var 1))
                      (.sub (.add (.mul (.mul (.var 3) (.var 3)) (.var 3))
                                  (.mul (.mul (.mul (.lit 3) (.var 3)) (.var 2)) (.var 2)))
                            (.mul (.mul (.var 2) (.var 2)) (.var 2)))))
          (.mul (.mul (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
                      (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
                (.add (.mul (.var 0) (.var 3)) (.mul (.mul (.lit 2) (.var 1)) (.var 2)))) rfl
      rw [hid]
      have hlin := zAddLeAdd (zMulNonneg hsN htD_nn) (zMulNonneg (zMulNonneg (zOfNatNonneg 2) hsD_nn) htN)
      rw [zZeroAdd] at hlin
      exact zMulNonneg (zSqNonneg _) hlin
    | inr hgt =>
      rw [if_neg (zNotLeOfLt hgt)]
      let A : Int := 2 * sD * sD * sD + sN * sN * sN
      let B : Int := 3 * sD * sD * (2 * sD - sN)
      let S3 : Int := sD * sD * sD
      have h2sPos : 0 < 2 * sD - sN := by
        apply (zLtIffSubPos sN (2 * sD)).mp
        have h1 := zAddLeAdd hsLe (zLeRefl sD)
        have heq : sD + sD = 2 * sD := zPolyEqFast [sD] (.add (.var 0) (.var 0)) (.mul (.lit 2) (.var 0)) rfl
        rw [heq] at h1
        have h2 : sN < sN + sD := by
          have h := zAddLeAddLeft sN hsD
          have hL : sN + (0 + 1) = sN + 1 := zPolyEqFast [sN] (.add (.var 0) (.add (.lit 0) (.lit 1))) (.add (.var 0) (.lit 1)) rfl
          rwa [hL] at h
        exact zLtOfLtOfLe h2 h1
      have hBPos : 0 < B := zMulPos (zMulPos (zMulPos (zOfNatPos (by decide : 0 < 3)) hsD) hsD) h2sPos
      have hAB : 0 ≤ A * B - 9 * S3 * S3 := by
        have hfact : A * B - 9 * S3 * S3 =
            3 * sD * sD * ((sD - sN) * (sD - sN) * (sD - sN) * (sD + sN)) :=
          zPolyEqFast [sN, sD]
            (.sub (.mul (.add (.mul (.mul (.mul (.lit 2) (.var 1)) (.var 1)) (.var 1))
                              (.mul (.mul (.var 0) (.var 0)) (.var 0)))
                        (.mul (.mul (.mul (.lit 3) (.var 1)) (.var 1)) (.sub (.mul (.lit 2) (.var 1)) (.var 0))))
                  (.mul (.mul (.lit 9) (.mul (.mul (.var 1) (.var 1)) (.var 1))) (.mul (.mul (.var 1) (.var 1)) (.var 1))))
            (.mul (.mul (.mul (.lit 3) (.var 1)) (.var 1))
                  (.mul (.mul (.mul (.sub (.var 1) (.var 0)) (.sub (.var 1) (.var 0))) (.sub (.var 1) (.var 0)))
                        (.add (.var 1) (.var 0)))) rfl
        rw [hfact]
        have hsum := zAddLeAdd hsD_nn hsN; rw [zZeroAdd] at hsum
        exact zMulNonneg (zMulNonneg (zMulNonneg (zOfNatNonneg 3) hsD_nn) hsD_nn)
          (zMulNonneg (zMulNonneg (zSqNonneg (sD - sN)) (zSubNonnegOfLe hsLe)) hsum)
      apply zLeOfSubNonneg
      apply zLeCancelMulLeft hBPos
      rw [zMulZero]
      have hBmul : B * (tD * (A * tD * tD + B * tN * tN) - 2 * sD * sD * sD * (3 * tD * tD * tN)) =
          tD * ((B * tN - 3 * S3 * tD) * (B * tN - 3 * S3 * tD) + (A * B - 9 * S3 * S3) * (tD * tD)) := by
        have hS3 : 2 * sD * sD * sD = 2 * S3 := zPolyEqFast [sD]
          (.mul (.mul (.mul (.lit 2) (.var 0)) (.var 0)) (.var 0))
          (.mul (.lit 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) rfl
        rw [hS3]
        exact zPolyEqFast [A, B, S3, tN, tD]
          (.mul (.var 1) (.sub (.mul (.var 4) (.add (.mul (.mul (.var 0) (.var 4)) (.var 4)) (.mul (.mul (.var 1) (.var 3)) (.var 3))))
                               (.mul (.mul (.lit 2) (.var 2)) (.mul (.mul (.mul (.lit 3) (.var 4)) (.var 4)) (.var 3)))))
          (.mul (.var 4) (.add (.mul (.sub (.mul (.var 1) (.var 3)) (.mul (.mul (.lit 3) (.var 2)) (.var 4)))
                                     (.sub (.mul (.var 1) (.var 3)) (.mul (.mul (.lit 3) (.var 2)) (.var 4))))
                               (.mul (.sub (.mul (.var 0) (.var 1)) (.mul (.mul (.lit 9) (.var 2)) (.var 2))) (.mul (.var 4) (.var 4)))))
          (by decide)
      rw [hBmul]
      have hsum := zAddLeAdd (zSqNonneg (B * tN - 3 * S3 * tD)) (zMulNonneg hAB (zSqNonneg tD))
      rw [zZeroAdd] at hsum
      exact zMulNonneg htD_nn hsum
  · -- (b) tightness at t = s
    intro sN sD _hsN hsLe _hsD
    unfold k2NumScaled; rw [if_pos hsLe]
    exact zPolyEq [sN, sD]
      (.mul (.mul (.mul (.mul (.lit 2) (.var 1)) (.var 1)) (.var 1))
            (.sub (.add (.mul (.mul (.var 1) (.var 1)) (.var 1))
                        (.mul (.mul (.mul (.lit 3) (.var 1)) (.var 0)) (.var 0)))
                  (.mul (.mul (.var 0) (.var 0)) (.var 0))))
      (.mul (.var 1)
            (.add (.mul (.mul (.add (.mul (.mul (.mul (.lit 2) (.var 1)) (.var 1)) (.var 1))
                                    (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.var 1)) (.var 1))
                  (.mul (.mul (.mul (.mul (.mul (.lit 3) (.var 1)) (.var 1))
                                    (.sub (.mul (.lit 2) (.var 1)) (.var 0))) (.var 0)) (.var 0)))) rfl
  · -- (c) q^2 >= 3: global upper bound
    intro qN qD tN tD hqD hqGe htN htD
    have htD_nn := zLeOfLt htD
    have hnumLe : k2NumScaled tN tD ≤ tD * (tD * tD + 3 * tN * tN) := by
      unfold k2NumScaled
      cases zLeOrLt tN tD with
      | inl ht =>
        rw [if_pos ht]; apply zLeOfSubNonneg
        have hid : tD * (tD * tD + 3 * tN * tN) - (tD * tD * tD + 3 * tD * tN * tN - tN * tN * tN) =
            tN * tN * tN :=
          zPolyEq [tN, tD]
            (.sub (.mul (.var 1) (.add (.mul (.var 1) (.var 1)) (.mul (.mul (.lit 3) (.var 0)) (.var 0))))
                  (.sub (.add (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.mul (.mul (.mul (.lit 3) (.var 1)) (.var 0)) (.var 0)))
                        (.mul (.mul (.var 0) (.var 0)) (.var 0))))
            (.mul (.mul (.var 0) (.var 0)) (.var 0)) rfl
        rw [hid]; exact zMulNonneg (zSqNonneg tN) htN
      | inr hgt =>
        rw [if_neg (zNotLeOfLt hgt)]; apply zLeOfSubNonneg
        have hid : tD * (tD * tD + 3 * tN * tN) - 3 * tD * tD * tN =
            tD * tD * tD + 3 * tD * tN * (tN - tD) :=
          zPolyEq [tN, tD]
            (.sub (.mul (.var 1) (.add (.mul (.var 1) (.var 1)) (.mul (.mul (.lit 3) (.var 0)) (.var 0))))
                  (.mul (.mul (.mul (.lit 3) (.var 1)) (.var 1)) (.var 0)))
            (.add (.mul (.mul (.var 1) (.var 1)) (.var 1))
                  (.mul (.mul (.mul (.lit 3) (.var 1)) (.var 0)) (.sub (.var 0) (.var 1)))) rfl
        rw [hid]
        have hsum := zAddLeAdd (zMulNonneg (zSqNonneg tD) htD_nn)
          (zMulNonneg (zMulNonneg (zMulNonneg (zOfNatNonneg 3) htD_nn) htN) (zSubNonnegOfLe (zLeOfLt hgt)))
        rwa [zZeroAdd] at hsum
    have h1 := zMulLeMulOfNonnegLeft (zSqNonneg qD) hnumLe
    have h2 : qD * qD * (tD * (tD * tD + 3 * tN * tN)) ≤ tD * (qD * qD * tD * tD + qN * qN * tN * tN) := by
      apply zLeOfSubNonneg
      have hid : tD * (qD * qD * tD * tD + qN * qN * tN * tN) - qD * qD * (tD * (tD * tD + 3 * tN * tN)) =
          (qN * qN - 3 * qD * qD) * (tD * tN * tN) :=
        zPolyEqFast [qN, qD, tN, tD]
          (.sub (.mul (.var 3) (.add (.mul (.mul (.mul (.var 1) (.var 1)) (.var 3)) (.var 3))
                                     (.mul (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.var 2))))
                (.mul (.mul (.var 1) (.var 1)) (.mul (.var 3) (.add (.mul (.var 3) (.var 3)) (.mul (.mul (.lit 3) (.var 2)) (.var 2))))))
          (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.mul (.lit 3) (.var 1)) (.var 1)))
                (.mul (.mul (.var 3) (.var 2)) (.var 2))) rfl
      rw [hid]
      exact zMulNonneg (zSubNonnegOfLe hqGe) (by rw [zMulAssoc]; exact zMulNonneg htD_nn (zSqNonneg tN))
    exact zLeTrans h1 h2
  · -- (c) tightness at t = 0
    intro qN qD _hqD
    unfold k2NumScaled; rw [if_pos (by decide : (0 : Int) ≤ 1)]
    exact zPolyEqFast [qN, qD]
      (.mul (.mul (.var 1) (.var 1))
            (.sub (.add (.mul (.mul (.lit 1) (.lit 1)) (.lit 1))
                        (.mul (.mul (.mul (.lit 3) (.lit 1)) (.lit 0)) (.lit 0)))
                  (.mul (.mul (.lit 0) (.lit 0)) (.lit 0))))
      (.mul (.lit 1)
            (.add (.mul (.mul (.mul (.var 1) (.var 1)) (.lit 1)) (.lit 1))
                  (.mul (.mul (.mul (.var 0) (.var 0)) (.lit 0)) (.lit 0))))
      (by decide)

/-- One-dimensional advance-feedback non-existence: for `c > 0` and `-c < n <= 0`, no integer `z`
    is a fixed point of `z ↦ n + (if z <= 0 then c else 0)`. -/
theorem k2_advanceFeedbackNoFixedPoint (c n : Int) (_hc : 0 < c) (hlo : -c < n) (hhi : n ≤ 0) :
    ¬ ∃ z : Int, z = n + (if z ≤ 0 then c else 0) := by
  intro ⟨z, hz⟩
  cases zLeOrLt z 0 with
  | inl h =>
    rw [if_pos h] at hz
    have hpos : 0 < n + c := by
      have h1 := zAddLeAddRight c hlo
      have heq : -c + 1 + c = 0 + 1 := zPolyEq [c] (.add (.add (.neg (.var 0)) (.lit 1)) (.var 0)) (.add (.lit 0) (.lit 1)) rfl
      rwa [heq] at h1
    rw [hz] at h; exact zNotLeOfLt hpos h
  | inr hgt =>
    rw [if_neg (zNotLeOfLt hgt), zAddZero] at hz
    rw [hz] at hgt; exact zNotLeOfLt hgt hhi

/-! ## Part 3: K3 Commons Reversion, Credibility Squeeze, and Joining Thresholds -/

/-- Exact scaled discounted payoff stream (multiplied by `r` and by `4`) for the two-player K3
    witness (`N = 2`, `w = 0`, `tau = 0`, `pi' = 1/2`, `phi = 1`, `E = [0, 1/4, 1/2]`). -/
structure K3StreamParams where
  /-- Base extraction flow `pi'` scaled by 4 (`2` represents `1/2`). -/
  piPrimeX4 : Int
  /-- Safety tax `phi` paid while cooperating, scaled by 4 (`4` represents `1`). -/
  phiX4 : Int
  /-- Host-dependent ongoing flow `lam * piHost` scaled by 4. -/
  hostX4 : Int
  /-- Host-dependent collapse lump `lam * r * L` scaled by 4. -/
  lumpX4 : Int

/-- Total effective stake `y = pi' + host + lump`, scaled by 4. -/
def k3StakeX4 (p : K3StreamParams) : Int := p.piPrimeX4 + p.hostX4 + p.lumpX4

/-- Discounted stream (scaled by 16) of perpetual cooperation. -/
def k3CoopForeverX16 (p : K3StreamParams) : Int := 4 * (p.piPrimeX4 - p.phiX4 + p.hostX4)

/-- Discounted stream (scaled by 16) of defecting until collapse at survival factor `eX4 / 4`. -/
def k3DefectCollapseX16 (p : K3StreamParams) (eX4 : Int) : Int :=
  (p.piPrimeX4 + p.hostX4) * (4 - eX4) - eX4 * p.lumpX4

/-- Discounted stream (scaled by 16) of remaining a cooperator until collapse at `eX4 / 4`. -/
def k3FreeRideCoopX16 (p : K3StreamParams) (eX4 : Int) : Int :=
  (p.piPrimeX4 - p.phiX4 + p.hostX4) * (4 - eX4) - eX4 * p.lumpX4

/-- Concrete parameter family for the exact two-player K3 credibility squeeze:
    `pi' = 1/2`, `phi = 1`, `host + lump = 4 * lam` (passed as `lamX4 = 4 * lam`). -/
def k3Witness (lamX4 : Int) : K3StreamParams :=
  { piPrimeX4 := 2, phiX4 := 4, hostX4 := 0, lumpX4 := 4 * lamX4 }

/-- Exact two-player K3 credibility-squeeze witness derived directly from the discounted payoff
    streams (no `credible` flag, no pre-encoded phase).
    Scope: rational survival factor `1/2` is supplied as a primitive (no continuous `exp`). -/
theorem k3_credibilitySqueezeWitness :
    let e0 : Int := 0
    let e1 : Int := 1
    let e2 : Int := 2
    -- 1. First- and second-defector joining thresholds: kappa_1 = 1/4 < 1/3 = kappa_2
    ((e1 - e0) * (4 - e1) < (e2 - e1) * (4 - e0) ∧
     4 * (e1 - e0) = 4 - e0 ∧
     3 * (e2 - e1) = 4 - e1) ∧
    -- 2. Stream identities: exact equivalence with F_R = 2, kappa_2 = 1/3, F_I = 4
    (∀ p : K3StreamParams,
      (k3DefectCollapseX16 p e2 < k3CoopForeverX16 p ↔ 2 * p.phiX4 < k3StakeX4 p) ∧
      (k3DefectCollapseX16 p e1 < k3CoopForeverX16 p ↔ 4 * p.phiX4 < k3StakeX4 p) ∧
      (k3FreeRideCoopX16 p e1 ≤ k3DefectCollapseX16 p e2 ↔ k3StakeX4 p ≤ 3 * p.phiX4)) ∧
    -- 3. lam = 1/2 (lamX4 = 2, y = 5/2): Phase II (reversion deters, credible, no natural deterrence)
    (let p := k3Witness 2
     k3StakeX4 p = 10 ∧
     k3DefectCollapseX16 p e2 < k3CoopForeverX16 p ∧
     k3FreeRideCoopX16 p e1 ≤ k3DefectCollapseX16 p e2 ∧
     k3CoopForeverX16 p ≤ k3DefectCollapseX16 p e1) ∧
    -- 4. lam = 3/4 (lamX4 = 3, y = 7/2): Phase IV (credibility squeeze)
    (let p := k3Witness 3
     k3StakeX4 p = 14 ∧
     k3DefectCollapseX16 p e2 < k3CoopForeverX16 p ∧
     k3DefectCollapseX16 p e2 < k3FreeRideCoopX16 p e1 ∧
     k3CoopForeverX16 p ≤ k3DefectCollapseX16 p e1) ∧
    -- 5. lam = 1 (lamX4 = 4, y = 9/2): Phase I (natural deterrence)
    (let p := k3Witness 4
     k3StakeX4 p = 18 ∧
     k3DefectCollapseX16 p e1 < k3CoopForeverX16 p) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  intro p
  have hdiffD : ∀ e : Int, k3CoopForeverX16 p - k3DefectCollapseX16 p e = e * k3StakeX4 p - 4 * p.phiX4 := fun e =>
    zPolyEq [p.piPrimeX4, p.phiX4, p.hostX4, p.lumpX4, e]
      (.sub (.mul (.lit 4) (.add (.sub (.var 0) (.var 1)) (.var 2)))
            (.sub (.mul (.add (.var 0) (.var 2)) (.sub (.lit 4) (.var 4))) (.mul (.var 4) (.var 3))))
      (.sub (.mul (.var 4) (.add (.add (.var 0) (.var 2)) (.var 3))) (.mul (.lit 4) (.var 1))) rfl
  have hdiffJ : k3DefectCollapseX16 p 2 - k3FreeRideCoopX16 p 1 = 3 * p.phiX4 - k3StakeX4 p :=
    zPolyEq [p.piPrimeX4, p.phiX4, p.hostX4, p.lumpX4]
      (.sub (.sub (.mul (.add (.var 0) (.var 2)) (.sub (.lit 4) (.lit 2))) (.mul (.lit 2) (.var 3)))
            (.sub (.mul (.add (.sub (.var 0) (.var 1)) (.var 2)) (.sub (.lit 4) (.lit 1))) (.mul (.lit 1) (.var 3))))
      (.sub (.mul (.lit 3) (.var 1)) (.add (.add (.var 0) (.var 2)) (.var 3))) rfl
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h1 := (zLtIffSubPos (k3DefectCollapseX16 p 2) (k3CoopForeverX16 p)).mp h
      rw [hdiffD 2] at h1
      have h4 : 2 * k3StakeX4 p - 4 * p.phiX4 = 2 * (k3StakeX4 p - 2 * p.phiX4) :=
        zPolyEqFast [k3StakeX4 p, p.phiX4]
          (.sub (.mul (.lit 2) (.var 0)) (.mul (.lit 4) (.var 1)))
          (.mul (.lit 2) (.sub (.var 0) (.mul (.lit 2) (.var 1)))) rfl
      rw [h4] at h1
      apply (zLtIffSubPos (2 * p.phiX4) (k3StakeX4 p)).mpr
      cases zLeOrLt (k3StakeX4 p - 2 * p.phiX4) 0 with
      | inl hnp => exact absurd (zMulNonposOfNonnegOfNonpos (zOfNatNonneg 2) hnp) (zNotLeOfLt h1)
      | inr hp => exact hp
    · intro h
      have hp := (zLtIffSubPos (2 * p.phiX4) (k3StakeX4 p)).mp h
      apply (zLtIffSubPos (k3DefectCollapseX16 p 2) (k3CoopForeverX16 p)).mpr
      rw [hdiffD 2]
      have h4 : 2 * k3StakeX4 p - 4 * p.phiX4 = 2 * (k3StakeX4 p - 2 * p.phiX4) :=
        zPolyEqFast [k3StakeX4 p, p.phiX4]
          (.sub (.mul (.lit 2) (.var 0)) (.mul (.lit 4) (.var 1)))
          (.mul (.lit 2) (.sub (.var 0) (.mul (.lit 2) (.var 1)))) rfl
      rw [h4]
      exact zMulPos (zOfNatPos (by decide : 0 < 2)) hp
  · constructor
    · intro h
      have h1 := (zLtIffSubPos (k3DefectCollapseX16 p 1) (k3CoopForeverX16 p)).mp h
      rw [hdiffD 1, zOneMul] at h1
      exact (zLtIffSubPos (4 * p.phiX4) (k3StakeX4 p)).mpr h1
    · intro h
      have h1 := (zLtIffSubPos (4 * p.phiX4) (k3StakeX4 p)).mp h
      apply (zLtIffSubPos (k3DefectCollapseX16 p 1) (k3CoopForeverX16 p)).mpr
      rw [hdiffD 1, zOneMul]; exact h1
  · constructor
    · intro h
      have h1 := (zLeIffSubNonneg (k3FreeRideCoopX16 p 1) (k3DefectCollapseX16 p 2)).mp h
      rw [hdiffJ] at h1
      exact (zLeIffSubNonneg (k3StakeX4 p) (3 * p.phiX4)).mpr h1
    · intro h
      have h1 := (zLeIffSubNonneg (k3StakeX4 p) (3 * p.phiX4)).mp h
      apply (zLeIffSubNonneg (k3FreeRideCoopX16 p 1) (k3DefectCollapseX16 p 2)).mpr
      rw [hdiffJ]; exact h1

/-- Unweighted joining threshold `kappa_n = (E_n - E_{n-1}) / (D - E_{n-1})`, returned as `(num, den)`. -/
def k3Kappa (D ePrev eCurr : Int) : Int × Int := (eCurr - ePrev, D - ePrev)

/-- Relative-premium (`H-rel`) adjusted joining threshold
    `kappaTilde_n = (E_n - E_{n-1}) / ((D - E_{n-1}) + w * (D - E_n))`, returned as `(num, den)`. -/
def k3KappaTilde (D ePrev eCurr w : Int) : Int × Int :=
  (eCurr - ePrev, (D - ePrev) + w * (D - eCurr))

/-- Cross-multiplied strict fraction comparison `a.1 / a.2 < b.1 / b.2` (assuming `a.2, b.2 > 0`). -/
def fracLt (a b : Int × Int) : Prop := a.1 * b.2 < b.1 * a.2

/-- Finite rational counterexample to universal `H-rel` single-peakedness, plus `kappa_n < E_n`
    and the patient-joining equivalence.
    Scope: finite rational witness; the continuous `q = 2` realization is not formalized here. -/
theorem k3_hrelNonSinglePeakedAndJoining :
    let D : Int := 70
    let k1 := k3Kappa D 0 10
    let k2 := k3Kappa D 10 25
    let k3 := k3Kappa D 25 35
    let k4 := k3Kappa D 35 42
    let t1 := k3KappaTilde D 0 10 10
    let t2 := k3KappaTilde D 10 25 10
    let t3 := k3KappaTilde D 25 35 10
    let t4 := k3KappaTilde D 35 42 0
    -- 1. Unweighted kappa = [1/7, 1/4, 2/9, 1/5], strictly single-peaked
    (k1 = (10, 70) ∧ k2 = (15, 60) ∧ k3 = (10, 45) ∧ k4 = (7, 35) ∧
     fracLt k1 k2 ∧ fracLt k3 k2 ∧ fracLt k4 k3) ∧
    -- 2. H-rel kappaTilde = [1/67, 1/34, 2/79, 1/5], rises, falls, rises
    (t1 = (10, 670) ∧ t2 = (15, 510) ∧ t3 = (10, 395) ∧ t4 = (7, 35) ∧
     fracLt t1 t2 ∧ fracLt t3 t2 ∧ fracLt t3 t4) ∧
    -- 3. General strict bound: kappa_n < E_n for 0 < ePrev < eCurr < D
    (∀ d ePrev eCurr : Int, 0 < ePrev → ePrev < eCurr → eCurr < d →
      (eCurr - ePrev) * d < eCurr * (d - ePrev)) ∧
    -- 4. Patient joining equivalence for E_k = 1 - q/k (n >= 2, 0 < q < n - 1),
    --    written with common denominator D = n * (n - 1) * qD.
    (∀ (n : Nat) (qN qD phi w pi' : Int),
      2 ≤ n → 0 < qN → 0 < qD → qN < ((↑n : Int) - 1) * qD →
      let D : Int := ↑n * ((↑n : Int) - 1) * qD
      let ePrev : Int := (((↑n : Int) - 1) * qD - qN) * ↑n
      let eCurr : Int := (↑n * qD - qN) * ((↑n : Int) - 1)
      0 < ePrev ∧ ePrev < eCurr ∧ eCurr < D ∧
      (pi' * (eCurr - ePrev) ≤ phi * ((D - ePrev) + w * (D - eCurr)) ↔
       pi' ≤ phi * ((↑n : Int) + w * ((↑n : Int) - 1)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold k3Kappa fracLt; decide
  · unfold k3KappaTilde fracLt; decide
  · intro d ePrev eCurr hpos _hlt hltD
    apply (zLtIffSubPos _ _).mpr
    have hid : eCurr * (d - ePrev) - (eCurr - ePrev) * d = ePrev * (d - eCurr) :=
      zPolyEq [d, ePrev, eCurr]
        (.sub (.mul (.var 2) (.sub (.var 0) (.var 1))) (.mul (.sub (.var 2) (.var 1)) (.var 0)))
        (.mul (.var 1) (.sub (.var 0) (.var 2))) rfl
    rw [hid]
    exact zMulPos hpos ((zLtIffSubPos eCurr d).mp hltD)
  · intro n qN qD phi w pi' hn hqN _hqD hqLt
    dsimp only
    let N : Int := ↑n
    have hN1 : (↑n : Int) - 1 = ↑(n - 1) := by
      have hadd : n = 1 + (n - 1) := (addSubOfLe (Nat.le_trans (by decide : 1 ≤ 2) hn)).symm
      rw [hadd, show (↑(1 + (n - 1)) : Int) = 1 + ↑(n - 1) from rfl,
          show 1 + (n - 1) - 1 = n - 1 from addSubCancelLeft 1 (n - 1)]
      exact zPolyEq [↑(n - 1)] (.sub (.add (.lit 1) (.var 0)) (.lit 1)) (.var 0) rfl
    have hN1Pos : 0 < N - 1 := by
      change 0 < (↑n : Int) - 1; rw [hN1]
      exact zOfNatPos (subPosOfLt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hn))
    have hNPos : 0 < N := zOfNatPos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)
    let D : Int := N * (N - 1) * qD
    let ePrev : Int := ((N - 1) * qD - qN) * N
    let eCurr : Int := (N * qD - qN) * (N - 1)
    have hDePrev : D - ePrev = N * qN :=
      zPolyEq [N, qN, qD]
        (.sub (.mul (.mul (.var 0) (.sub (.var 0) (.lit 1))) (.var 2))
              (.mul (.sub (.mul (.sub (.var 0) (.lit 1)) (.var 2)) (.var 1)) (.var 0)))
        (.mul (.var 0) (.var 1)) rfl
    have hDeCurr : D - eCurr = (N - 1) * qN :=
      zPolyEq [N, qN, qD]
        (.sub (.mul (.mul (.var 0) (.sub (.var 0) (.lit 1))) (.var 2))
              (.mul (.sub (.mul (.var 0) (.var 2)) (.var 1)) (.sub (.var 0) (.lit 1))))
        (.mul (.sub (.var 0) (.lit 1)) (.var 1)) rfl
    have hdiff : eCurr - ePrev = qN :=
      zPolyEq [N, qN, qD]
        (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.var 1)) (.sub (.var 0) (.lit 1)))
              (.mul (.sub (.mul (.sub (.var 0) (.lit 1)) (.var 2)) (.var 1)) (.var 0)))
        (.var 1) rfl
    have hePrevPos : 0 < ePrev := zMulPos ((zLtIffSubPos qN ((N - 1) * qD)).mp hqLt) hNPos
    have heLt : ePrev < eCurr := (zLtIffSubPos ePrev eCurr).mpr (by rw [hdiff]; exact hqN)
    have heCurrLtD : eCurr < D := (zLtIffSubPos eCurr D).mpr (by rw [hDeCurr]; exact zMulPos hN1Pos hqN)
    refine ⟨hePrevPos, heLt, heCurrLtD, ?_⟩
    rw [hdiff, hDePrev, hDeCurr]
    have hrhsEq : phi * (N * qN + w * ((N - 1) * qN)) = qN * (phi * (N + w * (N - 1))) :=
      zPolyEq [N, qN, phi, w]
        (.mul (.var 2) (.add (.mul (.var 0) (.var 1)) (.mul (.var 3) (.mul (.sub (.var 0) (.lit 1)) (.var 1)))))
        (.mul (.var 1) (.mul (.var 2) (.add (.var 0) (.mul (.var 3) (.sub (.var 0) (.lit 1)))))) rfl
    rw [hrhsEq, zMulComm pi' qN]
    exact ⟨zLeCancelMulLeft hqN, zMulLeMulOfNonnegLeft (zLeOfLt hqN)⟩

/-! ## Part 4: Stage-3 Correlated Biased Channel Discrete Lemmas -/

/-- Signed residual after projecting `z` against an additive bias offset `b ∈ [-e, e]`:
    minimizes `(z + b)^2` over `b ∈ [-e, e]` (when `0 ≤ e`). -/
def k2BoxResidual (z e : Int) : Int :=
  if e < z then
    z - e
  else if z < -e then
    z + e
  else
    0

/-- Feasibility and global optimality of `k2BoxResidual`: for `0 ≤ e`, the implied bias
    `y - z` lies in `[-e, e]` and `y^2 ≤ (z + b)^2` for every `b ∈ [-e, e]`.
    (Note: `he : 0 ≤ e` is required for feasibility `-e ≤ y - z ≤ e`.) -/
theorem k2_boxResidualOptimal
    (z e : Int) (he : 0 ≤ e) :
    let y := k2BoxResidual z e
    (-e ≤ y - z ∧ y - z ≤ e) ∧
      ∀ b : Int, -e ≤ b → b ≤ e →
        y * y ≤ (z + b) * (z + b) := by
  dsimp only
  unfold k2BoxResidual
  have hsqLe : ∀ {a b : Int}, 0 ≤ a → a ≤ b → a * a ≤ b * b := fun ha hab =>
    zLeTrans (zMulLeMulOfNonnegLeft ha hab) (zMulLeMulOfNonnegRight hab (zLeTrans ha hab))
  have hnegSq : ∀ a : Int, (-a) * (-a) = a * a := fun a =>
    zPolyEq [a] (.mul (.neg (.var 0)) (.neg (.var 0))) (.mul (.var 0) (.var 0)) rfl
  cases zLeOrLt z e with
  | inr hzGt =>
    rw [if_pos hzGt]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply zLeOfSubNonneg
      have hid : (z - e - z) - (-e) = 0 :=
        zPolyEq [z, e] (.sub (.sub (.sub (.var 0) (.var 1)) (.var 0)) (.neg (.var 1))) (.lit 0) rfl
      rw [hid]; exact zLeRefl 0
    · apply zLeOfSubNonneg
      have hid : e - (z - e - z) = 2 * e :=
        zPolyEq [z, e] (.sub (.var 1) (.sub (.sub (.var 0) (.var 1)) (.var 0))) (.mul (.lit 2) (.var 1)) rfl
      rw [hid]; exact zMulNonneg (zOfNatNonneg 2) he
    · intro b hbLo _hbHi
      have hyNn : 0 ≤ z - e := zSubNonnegOfLe (zLeOfLt hzGt)
      have hle : z - e ≤ z + b := by
        apply zLeOfSubNonneg
        have hid : (z + b) - (z - e) = b - (-e) :=
          zPolyEq [z, e, b] (.sub (.add (.var 0) (.var 2)) (.sub (.var 0) (.var 1)))
            (.sub (.var 2) (.neg (.var 1))) rfl
        rw [hid]; exact zSubNonnegOfLe hbLo
      exact hsqLe hyNn hle
  | inl hzLe =>
    have hnotGt : ¬ e < z := fun h => zNotLeOfLt h hzLe
    rw [if_neg hnotGt]
    cases zLeOrLt (-e) z with
    | inr hzLt =>
      rw [if_pos hzLt]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · apply zLeOfSubNonneg
        have hid : (z + e - z) - (-e) = 2 * e :=
          zPolyEq [z, e] (.sub (.sub (.add (.var 0) (.var 1)) (.var 0)) (.neg (.var 1))) (.mul (.lit 2) (.var 1)) rfl
        rw [hid]; exact zMulNonneg (zOfNatNonneg 2) he
      · apply zLeOfSubNonneg
        have hid : e - (z + e - z) = 0 :=
          zPolyEq [z, e] (.sub (.var 1) (.sub (.add (.var 0) (.var 1)) (.var 0))) (.lit 0) rfl
        rw [hid]; exact zLeRefl 0
      · intro b _hbLo hbHi
        have hnegY : -(z + e) = -e - z :=
          zPolyEq [z, e] (.neg (.add (.var 0) (.var 1))) (.sub (.neg (.var 1)) (.var 0)) rfl
        have hyNn : 0 ≤ -(z + e) := by rw [hnegY]; exact zSubNonnegOfLe (zLeOfLt hzLt)
        have hle : -(z + e) ≤ -(z + b) := by
          apply zLeOfSubNonneg
          have hid : -(z + b) - (-(z + e)) = e - b :=
            zPolyEq [z, e, b] (.sub (.neg (.add (.var 0) (.var 2))) (.neg (.add (.var 0) (.var 1))))
              (.sub (.var 1) (.var 2)) rfl
          rw [hid]; exact zSubNonnegOfLe hbHi
        have h := hsqLe hyNn hle
        rwa [hnegSq (z + e), hnegSq (z + b)] at h
    | inl hzGe =>
      have hnotLt : ¬ z < -e := fun h => zNotLeOfLt h hzGe
      rw [if_neg hnotLt]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · apply zLeOfSubNonneg
        have hid : (0 - z) - (-e) = e - z :=
          zPolyEq [z, e] (.sub (.sub (.lit 0) (.var 0)) (.neg (.var 1))) (.sub (.var 1) (.var 0)) rfl
        rw [hid]; exact zSubNonnegOfLe hzLe
      · apply zLeOfSubNonneg
        have hid : e - (0 - z) = z - (-e) :=
          zPolyEq [z, e] (.sub (.var 1) (.sub (.lit 0) (.var 0))) (.sub (.var 0) (.neg (.var 1))) rfl
        rw [hid]; exact zSubNonnegOfLe hzGe
      · intro b _hbLo _hbHi
        rw [zMulZero]; exact zSqNonneg (z + b)

/-- Merged correlated biased midpoint step bound: with rational noise correlation `rN / rD`
    (`0 ≤ rD`, renamed from `p, q` to avoid clashing with the K2 budget parameter `q`),
    `0 ≤ sG`, `0 ≤ e`, and bounded bias `-e ≤ b ≤ e`,
    `(rD^2 - rN^2) * U^2 + R^2 ≤ rD * (rD * (U^2 + Vb^2) - 2 * rN * U * Vb)`.
    Note: for `rD > 0` and `|rN| < rD`, dividing by `rD^2` gives the whitened biased lower bound;
    equality in the integer interior case may be unattained due to lattice divisibility. -/
theorem k2_corrBiasedStepBound
    (rN rD sG sL dt x u b e : Int)
    (hrD : 0 ≤ rD) (hsG : 0 ≤ sG) (he : 0 ≤ e) (hbLo : -e ≤ b) (hbHi : b ≤ e) :
    let x1 := x + u * dt
    let U := 2 * sL * u
    let Vb := sG * (x + x1 + 2 * b)
    let P := rD * sG * (x + x1) - rN * U
    let E := 2 * rD * sG * e
    let R := k2BoxResidual P E
    (rD * rD - rN * rN) * U * U + R * R ≤
      rD * (rD * (U * U + Vb * Vb) - 2 * rN * U * Vb) := by
  dsimp only
  let x1 := x + u * dt
  let U := 2 * sL * u
  let Vb := sG * (x + x1 + 2 * b)
  let P := rD * sG * (x + x1) - rN * U
  let E := 2 * rD * sG * e
  let scale := 2 * rD * sG
  have hscale : 0 ≤ scale := zMulNonneg (zMulNonneg (zOfNatNonneg 2) hrD) hsG
  have hE : 0 ≤ E := zMulNonneg hscale he
  have hLo : -E ≤ scale * b := by
    have h1 := zMulLeMulOfNonnegLeft hscale hbLo
    have hL : scale * (-e) = -E :=
      zPolyEq [rD, sG, e]
        (.mul (.mul (.mul (.lit 2) (.var 0)) (.var 1)) (.neg (.var 2)))
        (.neg (.mul (.mul (.mul (.lit 2) (.var 0)) (.var 1)) (.var 2))) rfl
    rwa [hL] at h1
  have hHi : scale * b ≤ E := zMulLeMulOfNonnegLeft hscale hbHi
  have hopt := (k2_boxResidualOptimal P E hE).2 (scale * b) hLo hHi
  have hshift : P + scale * b = rD * Vb - rN * U :=
    zPolyEqFast [rN, rD, sG, x, x1, b, U]
      (.add (.sub (.mul (.mul (.var 1) (.var 2)) (.add (.var 3) (.var 4))) (.mul (.var 0) (.var 6)))
            (.mul (.mul (.mul (.lit 2) (.var 1)) (.var 2)) (.var 5)))
      (.sub (.mul (.var 1) (.mul (.var 2) (.add (.add (.var 3) (.var 4)) (.mul (.lit 2) (.var 5)))))
            (.mul (.var 0) (.var 6)))
      (by decide)
  rw [hshift] at hopt
  have hsplit :
      (rD * rD - rN * rN) * U * U + (rD * Vb - rN * U) * (rD * Vb - rN * U) =
        rD * (rD * (U * U + Vb * Vb) - 2 * rN * U * Vb) :=
    zPolyEqFast [rN, rD, U, Vb]
      (.add (.mul (.mul (.sub (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))) (.var 2)) (.var 2))
            (.mul (.sub (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 2)))
                  (.sub (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 2)))))
      (.mul (.var 1)
            (.sub (.mul (.var 1) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
                  (.mul (.mul (.mul (.lit 2) (.var 0)) (.var 2)) (.var 3))))
      (by decide)
  exact zLeTrans (zAddLeAddLeft ((rD * rD - rN * rN) * U * U) hopt) (zLeOfSubNonneg (by rw [hsplit, zSubSelf]; exact zLeRefl 0))

/-- Accumulated `(endX, biasedEnergy)` along a list of `(u, b)` steps with fixed step size `dt`,
    where `x_{i+1} = x_i + u_i * dt`, `U_i = 2 * sL * u_i`, `Vb_i = sG * (x_i + x_{i+1} + 2 * b_i)`,
    and each step contributes `(rD * (U_i^2 + Vb_i^2) - 2 * rN * U_i * Vb_i) * dt`. -/
def k2CorrBiasedFold (rN rD sG sL dt x0 : Int) : List (Int × Int) → Int × Int
  | [] => (x0, 0)
  | (u, b) :: rest =>
      let x1 := x0 + u * dt
      let U := 2 * sL * u
      let Vb := sG * (x0 + x1 + 2 * b)
      let term := (rD * (U * U + Vb * Vb) - 2 * rN * U * Vb) * dt
      let (xEnd, sumRest) := k2CorrBiasedFold rN rD sG sL dt x1 rest
      (xEnd, term + sumRest)

/-- Discrete correlated biased shift theorem: for nonnegative drifts `u_i ≥ 0`, bounded biases
    `-e ≤ b_i ≤ e`, `rN ≤ rD`, and nonnegative `rD, sG, sL, dt`,
    `4 * (rD - rN) * sG * sL * ((x_n - e)^2 - (x_0 - e)^2) ≤ Σ (rD * (U_i^2 + Vb_i^2) - 2 * rN * U_i * Vb_i) * dt`.
    Scope: `u_i ≥ 0` is essential (sign flips break the per-step `U * (Vb - W) ≥ 0` bound);
    matches the continuous uncapped shift theorem when `x_0 = e`. -/
theorem k2_corrBiasedDiscreteShiftBound
    (rN rD sG sL dt x0 e : Int) (steps : List (Int × Int))
    (hrLe : rN ≤ rD) (hrD : 0 ≤ rD) (hsG : 0 ≤ sG) (hsL : 0 ≤ sL) (hdt : 0 ≤ dt)
    (hsteps : ∀ s ∈ steps, 0 ≤ s.1 ∧ -e ≤ s.2 ∧ s.2 ≤ e) :
    let r := k2CorrBiasedFold rN rD sG sL dt x0 steps
    4 * (rD - rN) * sG * sL * ((r.1 - e) * (r.1 - e) - (x0 - e) * (x0 - e)) ≤ r.2 := by
  induction steps generalizing x0 with
  | nil =>
    dsimp only [k2CorrBiasedFold]
    rw [zSubSelf, zMulZero]; exact zLeRefl 0
  | cons hd rest ih =>
    rcases hd with ⟨u, b⟩
    have hhd := hsteps (u, b) (List.mem_cons_self ..)
    have hrest := hsteps |> fun h => fun s hs => h s (List.mem_cons_of_mem (u, b) hs)
    have hu : 0 ≤ u := hhd.1
    have hbLo : -e ≤ b := hhd.2.1
    dsimp only [k2CorrBiasedFold]
    let x1 := x0 + u * dt
    let U := 2 * sL * u
    let Vb := sG * (x0 + x1 + 2 * b)
    let W := sG * (x0 + x1 - 2 * e)
    have hU : 0 ≤ U := zMulNonneg (zMulNonneg (zOfNatNonneg 2) hsL) hu
    have hWleVb : W ≤ Vb := by
      apply zLeOfSubNonneg
      have hid : Vb - W = 2 * sG * (b - (-e)) :=
        zPolyEqFast [sG, x0, x1, b, e]
          (.sub (.mul (.var 0) (.add (.add (.var 1) (.var 2)) (.mul (.lit 2) (.var 3))))
                (.mul (.var 0) (.sub (.add (.var 1) (.var 2)) (.mul (.lit 2) (.var 4)))))
          (.mul (.mul (.lit 2) (.var 0)) (.sub (.var 3) (.neg (.var 4))))
          (by decide)
      rw [hid]
      exact zMulNonneg (zMulNonneg (zOfNatNonneg 2) hsG) (zSubNonnegOfLe hbLo)
    have hstep1 : 2 * (rD - rN) * U * W ≤ 2 * (rD - rN) * U * Vb :=
      zMulLeMulOfNonnegLeft (zMulNonneg (zMulNonneg (zOfNatNonneg 2) (zSubNonnegOfLe hrLe)) hU) hWleVb
    have hstep2 : 2 * (rD - rN) * U * Vb ≤ rD * (U * U + Vb * Vb) - 2 * rN * U * Vb := by
      apply zLeOfSubNonneg
      have hid : (rD * (U * U + Vb * Vb) - 2 * rN * U * Vb) - 2 * (rD - rN) * U * Vb =
          rD * ((U - Vb) * (U - Vb)) :=
        zPolyEqFast [rN, rD, U, Vb]
          (.sub (.sub (.mul (.var 1) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
                      (.mul (.mul (.mul (.lit 2) (.var 0)) (.var 2)) (.var 3)))
                (.mul (.mul (.mul (.lit 2) (.sub (.var 1) (.var 0))) (.var 2)) (.var 3)))
          (.mul (.var 1) (.mul (.sub (.var 2) (.var 3)) (.sub (.var 2) (.var 3))))
          (by decide)
      rw [hid]; exact zMulNonneg hrD (zSqNonneg (U - Vb))
    have hstepCore : 4 * (rD - rN) * sG * sL * ((x1 - e) * (x1 - e) - (x0 - e) * (x0 - e)) ≤
        (rD * (U * U + Vb * Vb) - 2 * rN * U * Vb) * dt := by
      have hmul := zMulLeMulOfNonnegRight (zLeTrans hstep1 hstep2) hdt
      have hdiffSq : (x1 - e) * (x1 - e) - (x0 - e) * (x0 - e) = u * dt * (x0 + x1 - 2 * e) :=
        zPolyEqFast [x0, u, dt, e]
          (.sub (.mul (.sub (.add (.var 0) (.mul (.var 1) (.var 2))) (.var 3))
                      (.sub (.add (.var 0) (.mul (.var 1) (.var 2))) (.var 3)))
                (.mul (.sub (.var 0) (.var 3)) (.sub (.var 0) (.var 3))))
          (.mul (.mul (.var 1) (.var 2))
                (.sub (.add (.var 0) (.add (.var 0) (.mul (.var 1) (.var 2)))) (.mul (.lit 2) (.var 3))))
          (by decide)
      have hL : 4 * (rD - rN) * sG * sL * ((x1 - e) * (x1 - e) - (x0 - e) * (x0 - e)) =
          2 * (rD - rN) * U * W * dt := by
        rw [hdiffSq]
        exact zPolyEqFast [rD - rN, sG, sL, dt, u, x0 + x1 - 2 * e]
          (.mul (.mul (.mul (.mul (.lit 4) (.var 0)) (.var 1)) (.var 2))
                (.mul (.mul (.var 4) (.var 3)) (.var 5)))
          (.mul (.mul (.mul (.mul (.lit 2) (.var 0)) (.mul (.mul (.lit 2) (.var 2)) (.var 4)))
                      (.mul (.var 1) (.var 5)))
                (.var 3))
          (by decide)
      rwa [← hL] at hmul
    have hih := ih x1 hrest
    dsimp only at hih
    let r := k2CorrBiasedFold rN rD sG sL dt x1 rest
    have htele :
        4 * (rD - rN) * sG * sL * ((r.1 - e) * (r.1 - e) - (x0 - e) * (x0 - e)) =
          4 * (rD - rN) * sG * sL * ((x1 - e) * (x1 - e) - (x0 - e) * (x0 - e)) +
            4 * (rD - rN) * sG * sL * ((r.1 - e) * (r.1 - e) - (x1 - e) * (x1 - e)) :=
      zPolyEqFast [4 * (rD - rN) * sG * sL, (x0 - e) * (x0 - e), (x1 - e) * (x1 - e), (r.1 - e) * (r.1 - e)]
        (.mul (.var 0) (.sub (.var 3) (.var 1)))
        (.add (.mul (.var 0) (.sub (.var 2) (.var 1))) (.mul (.var 0) (.sub (.var 3) (.var 2))))
        (by decide)
    rw [htele]
    exact zAddLeAdd hstepCore hih

end Dao.Alignment.Theory.OversightGameBoundaries
