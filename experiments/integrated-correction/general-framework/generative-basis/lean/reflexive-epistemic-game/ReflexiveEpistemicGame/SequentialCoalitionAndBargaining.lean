import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.EvaluativeIndependence
import Becoming.RelativePosition

/-!
# Sequential Coalition Bargaining, United Front Concessions, and Pivotal Lianheng Order (`ReflexiveEpistemicGame.SequentialCoalitionAndBargaining`)

Row `SD2`, Layer `L1` (`0`-axiom `Init`-only, zero `Mathlib`, zero `UniversalKernel`,
zero `QuantumOperatorLayer`).

Deepens `CoalitionAndUnitedFront` (`SD1`) along three sequential / diplomatic axes in pure
constructive `Init`-only `Nat` and `List` arithmetic:
1. **United Front Bargaining Model (`UnitedFrontBargainModel`):**
   - Explicitly models diplomatic isolation burden (`isolationBurden`) and swing-party defection risk
     (`swingReservation`): offering `concession < swingReservation` causes the middle force to
     defect to the principal enemy, inflating active opposing load from `principalEnemy` to
     `principalEnemy + middleForce` and forfeiting `allyBonus`.
   - `united_front_feasible_iff_concession_band`: characterizes exact concession feasibility as the
     band `swingReservation ≤ concession ≤ (ourForce + allyBonus) - (isolationBurden + principalEnemy)`.
   - `excessive_isolation_burden_fails_wall` & `neglected_swing_defects_to_principal_wall`: proves both
     failure walls (overburdened isolation vs. neglected middle force defecting to the principal enemy).
2. **Discrete 2-Round Alternating-Offers Bargaining (`sequential_bargaining_patience_advantage`):**
   - Exact cross-multiplied `Nat` backward induction (no fractions, no `Mathlib`) across Round 0
     (`A` proposes), Round 1 (`B` counter-proposes), and Round 2 reversion (`A` holds terminal claim).
   - Proves that strictly higher patience for `A` (`HigherPatience`) shrinks `B`'s Round-1
     continuation ceiling, lowers `B`'s Round-0 reservation demand, and strictly widens `A`'s
     cross-multiplied Round-0 surplus ceiling.
3. **Sequential Lianheng Split-Order Dominance (`sequential_lianheng_pivotal_order_dominates`):**
   - General `List P` sequential defection drain model (`runSeqLianheng`): peeling a pivotal
     blocker first drops remaining coalition strength below `blockThreshold`, exposing subsequent
     allies at `exposedInducement < fullInducement` and strictly lowering total diplomatic drain
     relative to peeling a non-pivotal ally first.
4. **Evaluative Independence (`独 ⊭`, `bargaining_dominance_not_entails_orientation`):**
   - Routed directly through `Becoming.EvaluativeIndependence.Independent.cannot_entail` (`ParamIndep`).

## Limitations & Failure Walls (Rule 2)
- Theorems hold strictly inside explicit discrete `Init`-only `Nat` concession, alternating-offer,
  and sequential coalition models; empirical correspondence to historical diplomacy, multi-party
  negotiations, or deployed multi-agent bargaining is not established inside the formalism (`验 ⊭`, `独 ⊭`).
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace ReflexiveEpistemicGame.SequentialCoalitionAndBargaining

open Becoming
open Becoming.Kernel.Modal
open Becoming.EvaluativeIndependence

/-! ## 1. United Front Bargaining: Concession Band, Isolation Burden, and Swing Defection -/

/-- United Front bargaining field explicitly tracking diplomatic isolation burden (`isolationBurden`)
and swing-force reservation concession (`swingReservation`). -/
structure UnitedFrontBargainModel where
  ourForce : Nat
  principalEnemy : Nat
  middleForce : Nat
  allyBonus : Nat
  isolationBurden : Nat
  swingReservation : Nat

/-- Active opposing load under concession `concession`: if `concession < swingReservation`, the
neglected middle force defects to `principalEnemy`, adding `middleForce` to active hostility. -/
def unitedOpposingLoad (M : UnitedFrontBargainModel) (concession : Nat) : Nat :=
  if M.swingReservation ≤ concession then M.principalEnemy else M.principalEnemy + M.middleForce

/-- Effective gross protagonist capacity under concession `concession`: retains `allyBonus` only
when `swingReservation ≤ concession`. -/
def unitedEffectiveGross (M : UnitedFrontBargainModel) (concession : Nat) : Nat :=
  if M.swingReservation ≤ concession then M.ourForce + M.allyBonus else M.ourForce

/-- A United Front concession `concession` is viable when the middle force is retained
(`swingReservation ≤ concession`), diplomatic burden plus concession stays within gross capacity,
and remaining capacity covers the active opposing load. -/
def UnitedFrontFeasible (M : UnitedFrontBargainModel) (concession : Nat) : Prop :=
  M.swingReservation ≤ concession ∧
  M.isolationBurden + concession ≤ unitedEffectiveGross M concession ∧
  unitedOpposingLoad M concession ≤ unitedEffectiveGross M concession - (M.isolationBurden + concession)

theorem united_effective_when_retained (M : UnitedFrontBargainModel) {c : Nat}
    (hRet : M.swingReservation ≤ c) :
    unitedOpposingLoad M c = M.principalEnemy ∧
    unitedEffectiveGross M c = M.ourForce + M.allyBonus :=
  ⟨if_pos hRet, if_pos hRet⟩

theorem united_effective_when_neglected (M : UnitedFrontBargainModel) {c : Nat}
    (hNeg : c < M.swingReservation) :
    unitedOpposingLoad M c = M.principalEnemy + M.middleForce ∧
    unitedEffectiveGross M c = M.ourForce :=
  let hNot : ¬ M.swingReservation ≤ c := Nat.not_le_of_gt hNeg
  ⟨if_neg hNot, if_neg hNot⟩

/-- **United Front Concession-Band Characterization (`united_front_feasible_iff_concession_band`, `0` axioms):**
Whenever combined isolation burden and principal enemy fit within `ourForce + allyBonus`, a
concession `concession` keeps the United Front viable if and only if it lies in the closed band
`[M.swingReservation, (M.ourForce + M.allyBonus) - (M.isolationBurden + M.principalEnemy)]`. -/
theorem united_front_feasible_iff_concession_band (M : UnitedFrontBargainModel)
    (hCap : M.isolationBurden + M.principalEnemy ≤ M.ourForce + M.allyBonus)
    (concession : Nat) :
    UnitedFrontFeasible M concession ↔
      M.swingReservation ≤ concession ∧
      concession ≤ (M.ourForce + M.allyBonus) - (M.isolationBurden + M.principalEnemy) := by
  constructor
  · rintro ⟨hSwing, hGross, hDom⟩
    have hEff := united_effective_when_retained M hSwing
    rw [hEff.1, hEff.2] at hDom
    rw [hEff.2] at hGross
    have hSum : (M.isolationBurden + concession) + M.principalEnemy ≤ M.ourForce + M.allyBonus :=
      Naturals.add_le_of_le_sub hGross hDom
    have hRe : concession + (M.isolationBurden + M.principalEnemy) ≤ M.ourForce + M.allyBonus := by
      rw [Nat.add_comm M.isolationBurden concession, Nat.add_assoc] at hSum
      exact hSum
    exact ⟨hSwing, Naturals.le_sub_of_add_le (Nat.add_comm concession _ ▸ hRe)⟩
  · rintro ⟨hSwing, hBand⟩
    have hEff := united_effective_when_retained M hSwing
    have hSum : (M.isolationBurden + M.principalEnemy) + concession ≤ M.ourForce + M.allyBonus :=
      Naturals.add_le_of_le_sub hCap hBand
    have hRe : (M.isolationBurden + concession) + M.principalEnemy ≤ M.ourForce + M.allyBonus := by
      rw [Nat.add_assoc, Nat.add_comm M.principalEnemy concession, ← Nat.add_assoc] at hSum
      exact hSum
    have hGross : M.isolationBurden + concession ≤ M.ourForce + M.allyBonus :=
      Naturals.le_of_add_le_right hRe
    have hDom : M.principalEnemy ≤ (M.ourForce + M.allyBonus) - (M.isolationBurden + concession) :=
      Naturals.le_sub_of_add_le (Nat.add_comm (M.isolationBurden + concession) M.principalEnemy ▸ hRe)
    refine ⟨hSwing, ?_, ?_⟩
    · rw [hEff.2]; exact hGross
    · rw [hEff.1, hEff.2]; exact hDom

/-- Existence of a viable United Front concession iff the band lower bound does not exceed its
headroom (`swingReservation + isolationBurden + principalEnemy ≤ ourForce + allyBonus`). -/
theorem united_front_band_nonempty_iff (M : UnitedFrontBargainModel) :
    (∃ concession, UnitedFrontFeasible M concession) ↔
      M.swingReservation + M.isolationBurden + M.principalEnemy ≤ M.ourForce + M.allyBonus := by
  constructor
  · rintro ⟨c, hSwing, hGross, hDom⟩
    have hEff := united_effective_when_retained M hSwing
    rw [hEff.2] at hGross
    rw [hEff.1, hEff.2] at hDom
    have hSum : (M.isolationBurden + c) + M.principalEnemy ≤ M.ourForce + M.allyBonus :=
      Naturals.add_le_of_le_sub hGross hDom
    have hFloor : M.swingReservation + M.isolationBurden + M.principalEnemy ≤
        (M.isolationBurden + c) + M.principalEnemy := by
      apply Nat.add_le_add_right
      rw [Nat.add_comm M.swingReservation M.isolationBurden]
      exact Nat.add_le_add_left hSwing M.isolationBurden
    exact Nat.le_trans hFloor hSum
  · intro hFit
    have hCap : M.isolationBurden + M.principalEnemy ≤ M.ourForce + M.allyBonus :=
      Nat.le_trans
        (by rw [Nat.add_assoc]; exact Nat.le_add_left (M.isolationBurden + M.principalEnemy) M.swingReservation)
        hFit
    refine ⟨M.swingReservation, (united_front_feasible_iff_concession_band M hCap M.swingReservation).mpr ⟨Nat.le_refl _, ?_⟩⟩
    apply Naturals.le_sub_of_add_le
    rw [Nat.add_comm (M.isolationBurden + M.principalEnemy) M.swingReservation, ← Nat.add_assoc]
    exact hFit

/-- Named Prop-witness (`Gate 3b`) for excessive diplomatic isolation burden collapsing United Front
feasibility across every candidate concession. -/
structure ExcessiveIsolationBurdenWall (M : UnitedFrontBargainModel) : Prop where
  noFeasibleConcession : ∀ c, ¬ UnitedFrontFeasible M c
  burdenSqueezesAllRetained :
    ∀ c, M.swingReservation ≤ c →
      unitedEffectiveGross M c < M.isolationBurden + c + M.principalEnemy

/-- **Excessive Isolation Burden Fails Wall (`excessive_isolation_burden_fails_wall`, `0` axioms):**
Whenever `ourForce + allyBonus < swingReservation + isolationBurden + principalEnemy`, no
concession can make the United Front viable. -/
theorem excessive_isolation_burden_fails_wall (M : UnitedFrontBargainModel)
    (hOver : M.ourForce + M.allyBonus < M.swingReservation + M.isolationBurden + M.principalEnemy) :
    ExcessiveIsolationBurdenWall M :=
  { noFeasibleConcession := fun c hFeas =>
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hOver ((united_front_band_nonempty_iff M).mp ⟨c, hFeas⟩))
    burdenSqueezesAllRetained := fun c hRet => by
      rw [(united_effective_when_retained M hRet).2]
      have hLift : M.swingReservation + M.isolationBurden + M.principalEnemy ≤
          M.isolationBurden + c + M.principalEnemy := by
        apply Nat.add_le_add_right
        rw [Nat.add_comm M.swingReservation M.isolationBurden]
        exact Nat.add_le_add_left hRet M.isolationBurden
      exact Nat.lt_of_lt_of_le hOver hLift }

/-- Named Prop-witness (`Gate 3b`) for a neglected swing party defecting to the principal enemy. -/
structure NeglectedSwingDefectionWall (M : UnitedFrontBargainModel) (concession : Nat) : Prop where
  notFeasible : ¬ UnitedFrontFeasible M concession
  opposingLoadJumps : M.principalEnemy < unitedOpposingLoad M concession
  opposingIncludesSwing : unitedOpposingLoad M concession = M.principalEnemy + M.middleForce
  defectionFlipsToDefeat :
    M.ourForce < M.principalEnemy + M.middleForce →
    unitedEffectiveGross M concession - (M.isolationBurden + concession) <
      unitedOpposingLoad M concession

/-- **Neglected Swing Defects to Principal Wall (`neglected_swing_defects_to_principal_wall`, `0` axioms):**
Whenever `concession < M.swingReservation` and `0 < M.middleForce`, neglecting the swing force
invalidates United Front feasibility, pushes active opposing load up by `middleForce`, and flips
force balance into defeat whenever `ourForce < principalEnemy + middleForce`. -/
theorem neglected_swing_defects_to_principal_wall (M : UnitedFrontBargainModel)
    (concession : Nat) (hNeg : concession < M.swingReservation) (hMid : 0 < M.middleForce) :
    NeglectedSwingDefectionWall M concession := by
  have hEff := united_effective_when_neglected M hNeg
  exact {
    notFeasible := fun ⟨hSwing, _, _⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hNeg hSwing)
    opposingLoadJumps := by
      rw [hEff.1]
      exact Nat.lt_add_of_pos_right hMid
    opposingIncludesSwing := hEff.1
    defectionFlipsToDefeat := fun hOut => by
      rw [hEff.1, hEff.2]
      exact Nat.lt_of_le_of_lt (Nat.sub_le M.ourForce (M.isolationBurden + concession)) hOut
  }

/-! ## 2. Discrete 2-Round Alternating-Offers Bargaining (Cross-Multiplied `Nat`) -/

/-- Exact rational patience ratio `num / den` (`0 < den`, `num ≤ den`) in pure `Nat`. -/
structure DiscountRatio where
  num : Nat
  den : Nat
  denPos : 0 < den
  leOne : num ≤ den

/-- Strict patience ordering (`dLow.num / dLow.den < dHigh.num / dHigh.den`) cross-multiplied in `Nat`. -/
def HigherPatience (dHigh dLow : DiscountRatio) : Prop :=
  dLow.num * dHigh.den < dHigh.num * dLow.den

/-- Discrete 2-round alternating-offers bargaining game over integer surplus `totalSurplus`:
Round 0 (`A` proposes) → Round 1 (`B` proposes) → Round 2 (`A` holds reversion claim). -/
structure AlternatingBargainGame where
  totalSurplus : Nat
  discountA : DiscountRatio
  discountB : DiscountRatio

/-- Round-1 acceptance condition for `A`: `yA` covers `A`'s discounted Round-2 reversion value. -/
def Round1AcceptableA (G : AlternatingBargainGame) (yA : Nat) : Prop :=
  G.discountA.num * G.totalSurplus ≤ G.discountA.den * yA

/-- Scaled Round-1 continuation ceiling left for `B`: `(denA - numA) * V`. -/
def round1MaxRemB (G : AlternatingBargainGame) : Nat :=
  (G.discountA.den - G.discountA.num) * G.totalSurplus

/-- Helper: `a * (b + c) = a * b + a * c` proved with `0` axioms. -/
theorem seqBargain_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  rw [Nat.mul_comm a (b + c), add_mul_split b c a, Nat.mul_comm b a, Nat.mul_comm c a]

theorem seqBargain_mul_le_mul_left (a b c : Nat) (h : b ≤ c) : a * b ≤ a * c := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.add_le_add ih h

theorem seqBargain_mul_le_mul_right (a b c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact seqBargain_mul_le_mul_left c a b h

theorem seqBargain_mul_lt_mul_left {a b c : Nat} (ha : 0 < a) (h : b < c) : a * b < a * c := by
  have h1 : a * b + a ≤ a * c := by
    have hSucc : b + 1 ≤ c := h
    have hMul := seqBargain_mul_le_mul_left a (b + 1) c hSucc
    rw [seqBargain_mul_add, Nat.mul_one] at hMul
    exact hMul
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right ha) h1

theorem seqBargain_mul_lt_mul_right {a b c : Nat} (hc : 0 < c) (h : a < b) : a * c < b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact seqBargain_mul_lt_mul_left hc h

theorem seqBargain_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := seqBargain_mul_lt_mul_left ha hb
  rw [Nat.mul_zero] at h
  exact h

/-- Round-1 backward-induction bound: for every Round-1 split `(yA, yB)` acceptable to `A`, `B`'s
scaled share `denA * yB` never exceeds `round1MaxRemB G = (denA - numA) * V`. -/
theorem round1_responder_bound (G : AlternatingBargainGame) (yA yB : Nat)
    (hSplit : yA + yB = G.totalSurplus) (hAcc : Round1AcceptableA G yA) :
    G.discountA.den * yB ≤ round1MaxRemB G := by
  have hTotal : G.discountA.den * yA + G.discountA.den * yB = G.discountA.den * G.totalSurplus := by
    rw [← seqBargain_mul_add, hSplit]
  have hDecomp : G.discountA.num * G.totalSurplus + round1MaxRemB G =
      G.discountA.den * G.totalSurplus := by
    show G.discountA.num * G.totalSurplus + (G.discountA.den - G.discountA.num) * G.totalSurplus =
      G.discountA.den * G.totalSurplus
    rw [← add_mul_split, Naturals.add_sub_of_le G.discountA.leOne]
  apply Naturals.le_of_add_le_add_left (k := G.discountA.num * G.totalSurplus)
  rw [hDecomp]
  have hLower : G.discountA.num * G.totalSurplus + G.discountA.den * yB ≤
      G.discountA.den * yA + G.discountA.den * yB :=
    Nat.add_le_add_right hAcc (G.discountA.den * yB)
  rw [hTotal] at hLower
  exact hLower

/-- Round-0 subgame-perfect acceptance condition for `B` against the rational Round-1
continuation ceiling `round1MaxRemB G / denA` (cross-multiplied `numB * round1MaxRemB G ≤
denA * denB * xB`, i.e., integer-rounded upper bound rather than floor-rounded achievable `yB`). -/
def Round0SPAcceptable (G : AlternatingBargainGame) (xA xB : Nat) : Prop :=
  xA + xB = G.totalSurplus ∧
  G.discountB.num * round1MaxRemB G ≤ G.discountA.den * G.discountB.den * xB

/-- Scaled Round-0 proposer surplus ceiling for `A`. -/
def round0ProposerCeilingCoeff (G : AlternatingBargainGame) : Nat :=
  G.discountA.den * G.discountB.den - G.discountB.num * (G.discountA.den - G.discountA.num)

theorem round0_ceiling_bound_sub (G : AlternatingBargainGame) :
    G.discountB.num * (G.discountA.den - G.discountA.num) ≤ G.discountA.den * G.discountB.den := by
  have h1 : G.discountB.num * (G.discountA.den - G.discountA.num) ≤
      G.discountB.den * (G.discountA.den - G.discountA.num) :=
    seqBargain_mul_le_mul_right _ _ _ G.discountB.leOne
  have h2 : G.discountB.den * (G.discountA.den - G.discountA.num) ≤
      G.discountB.den * G.discountA.den :=
    seqBargain_mul_le_mul_left _ _ _ (Nat.sub_le G.discountA.den G.discountA.num)
  rw [Nat.mul_comm G.discountB.den G.discountA.den] at h2
  exact Nat.le_trans h1 h2

/-- Round-0 backward-induction proposer ceiling: every subgame-perfect accepted Round-0 share `xA`
satisfies `denA * denB * xA ≤ round0ProposerCeilingCoeff G * totalSurplus`. -/
theorem round0_proposer_ceiling (G : AlternatingBargainGame) (xA xB : Nat)
    (hAcc : Round0SPAcceptable G xA xB) :
    G.discountA.den * G.discountB.den * xA ≤ round0ProposerCeilingCoeff G * G.totalSurplus := by
  rcases hAcc with ⟨hSum, hB⟩
  let scale := G.discountA.den * G.discountB.den
  have hTot : scale * xA + scale * xB = scale * G.totalSurplus := by
    rw [← seqBargain_mul_add, hSum]
  have hRes : G.discountB.num * round1MaxRemB G =
      G.discountB.num * (G.discountA.den - G.discountA.num) * G.totalSurplus := by
    unfold round1MaxRemB
    exact (mul_assoc_nat _ _ _).symm
  have hDecomp : round0ProposerCeilingCoeff G * G.totalSurplus + G.discountB.num * round1MaxRemB G =
      scale * G.totalSurplus := by
    unfold round0ProposerCeilingCoeff
    rw [hRes, ← add_mul_split, Naturals.sub_add_cancel (round0_ceiling_bound_sub G)]
  apply le_of_add_le_add_right (G.discountB.num * round1MaxRemB G)
  rw [hDecomp]
  have hLow : scale * xA + G.discountB.num * round1MaxRemB G ≤ scale * xA + scale * xB :=
    Nat.add_le_add_left hB (scale * xA)
  rw [hTot] at hLow
  exact hLow

/-- Named Prop-witness (`Gate 3b`) for proposer patience advantage in 2-round alternating offers. -/
structure BargainingPatienceAdvantageWitness (G G' : AlternatingBargainGame) : Prop where
  bRound1CeilingShrinks :
    round1MaxRemB G' * G.discountA.den < round1MaxRemB G * G'.discountA.den
  bRound0ReservationDrops :
    G'.discountB.num * round1MaxRemB G' * G.discountA.den <
      G.discountB.num * round1MaxRemB G * G'.discountA.den
  everyOldAcceptableStrictlySlack :
    ∀ xA xB, Round0SPAcceptable G xA xB →
      G'.discountB.num * round1MaxRemB G' < G'.discountA.den * G'.discountB.den * xB
  aSurplusCeilingStrictlyRises :
    round0ProposerCeilingCoeff G * (G'.discountA.den * G'.discountB.den) <
      round0ProposerCeilingCoeff G' * (G.discountA.den * G.discountB.den)

/-- **Sequential Bargaining Patience Advantage (`sequential_bargaining_patience_advantage`, `0` axioms):**
When proposer `A` raises patience (`HigherPatience G'.discountA G.discountA`) at fixed `totalSurplus > 0`
and responder patience `discountB` (`0 < discountB.num`):
1. `B`'s Round-1 continuation ceiling strictly shrinks;
2. `B`'s Round-0 reservation demand strictly drops;
3. Every `G`-acceptable Round-0 split `(xA, xB)` is strictly slack for `B` in `G'`;
4. `A`'s cross-multiplied Round-0 proposer surplus ceiling strictly increases. -/
theorem sequential_bargaining_patience_advantage (G G' : AlternatingBargainGame)
    (hSurplusEq : G'.totalSurplus = G.totalSurplus)
    (hSurplusPos : 0 < G.totalSurplus)
    (hDiscountBEq : G'.discountB = G.discountB)
    (hBNumPos : 0 < G.discountB.num)
    (hPatience : HigherPatience G'.discountA G.discountA) :
    BargainingPatienceAdvantageWitness G G' := by
  have hComplLt :
      (G'.discountA.den - G'.discountA.num) * G.discountA.den <
        (G.discountA.den - G.discountA.num) * G'.discountA.den := by
    have hLeftEq :
        G.discountA.num * G'.discountA.den + (G.discountA.den - G.discountA.num) * G'.discountA.den =
          G.discountA.den * G'.discountA.den := by
      rw [← add_mul_split, Naturals.add_sub_of_le G.discountA.leOne]
    have hRightEq :
        G'.discountA.num * G.discountA.den + (G'.discountA.den - G'.discountA.num) * G.discountA.den =
          G'.discountA.den * G.discountA.den := by
      rw [← add_mul_split, Naturals.add_sub_of_le G'.discountA.leOne]
    have hAddLt :
        G.discountA.num * G'.discountA.den + (G'.discountA.den - G'.discountA.num) * G.discountA.den <
          G.discountA.num * G'.discountA.den + (G.discountA.den - G.discountA.num) * G'.discountA.den := by
      have h1 :
          G.discountA.num * G'.discountA.den + (G'.discountA.den - G'.discountA.num) * G.discountA.den <
            G'.discountA.num * G.discountA.den + (G'.discountA.den - G'.discountA.num) * G.discountA.den :=
        Nat.add_lt_add_right hPatience _
      rw [hRightEq, Nat.mul_comm G'.discountA.den G.discountA.den, ← hLeftEq] at h1
      exact h1
    exact Nat.lt_of_add_lt_add_left hAddLt
  have hR1 : round1MaxRemB G' * G.discountA.den < round1MaxRemB G * G'.discountA.den := by
    unfold round1MaxRemB
    rw [hSurplusEq, Naturals.mul_right_comm, Naturals.mul_right_comm (G.discountA.den - G.discountA.num)]
    exact seqBargain_mul_lt_mul_right hSurplusPos hComplLt
  have hR0Drop :
      G'.discountB.num * round1MaxRemB G' * G.discountA.den <
        G.discountB.num * round1MaxRemB G * G'.discountA.den := by
    rw [hDiscountBEq, mul_assoc_nat, mul_assoc_nat]
    exact seqBargain_mul_lt_mul_left hBNumPos hR1
  have hSlack : ∀ xA xB, Round0SPAcceptable G xA xB →
      G'.discountB.num * round1MaxRemB G' < G'.discountA.den * G'.discountB.den * xB := by
    intro xA xB ⟨_, hB⟩
    have hScaled :
        G'.discountB.num * round1MaxRemB G' * G.discountA.den <
          G'.discountA.den * G'.discountB.den * xB * G.discountA.den := by
      have hGe : G.discountB.num * round1MaxRemB G * G'.discountA.den ≤
          G'.discountA.den * G'.discountB.den * xB * G.discountA.den := by
        have hMul := seqBargain_mul_le_mul_right _ _ G'.discountA.den hB
        have hEqR : G.discountA.den * G.discountB.den * xB * G'.discountA.den =
            G'.discountA.den * G'.discountB.den * xB * G.discountA.den := by
          rw [hDiscountBEq]
          calc G.discountA.den * G.discountB.den * xB * G'.discountA.den
              = G.discountA.den * (G.discountB.den * xB) * G'.discountA.den := by
                  rw [mul_assoc_nat G.discountA.den G.discountB.den xB]
            _ = G.discountA.den * G'.discountA.den * (G.discountB.den * xB) :=
                  Naturals.mul_right_comm G.discountA.den (G.discountB.den * xB) G'.discountA.den
            _ = G'.discountA.den * G.discountA.den * (G.discountB.den * xB) := by
                  rw [Nat.mul_comm G.discountA.den G'.discountA.den]
            _ = G'.discountA.den * (G.discountB.den * xB) * G.discountA.den :=
                  (Naturals.mul_right_comm G'.discountA.den (G.discountB.den * xB) G.discountA.den).symm
            _ = G'.discountA.den * G.discountB.den * xB * G.discountA.den := by
                  rw [mul_assoc_nat G'.discountA.den G.discountB.den xB]
        rw [← hEqR]
        exact hMul
      exact Nat.lt_of_lt_of_le hR0Drop hGe
    match Nat.lt_or_ge (G'.discountB.num * round1MaxRemB G') (G'.discountA.den * G'.discountB.den * xB) with
    | .inl hLt => exact hLt
    | .inr hGe =>
      exfalso
      have hContra := seqBargain_mul_le_mul_right _ _ G.discountA.den hGe
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hScaled hContra)
  have hCeiling :
      round0ProposerCeilingCoeff G * (G'.discountA.den * G'.discountB.den) <
        round0ProposerCeilingCoeff G' * (G.discountA.den * G.discountB.den) := by
    let c := G.discountA.den * G.discountB.den
    let c' := G'.discountA.den * G'.discountB.den
    let r := G.discountB.num * (G.discountA.den - G.discountA.num)
    let r' := G'.discountB.num * (G'.discountA.den - G'.discountA.num)
    have hSub1 : round0ProposerCeilingCoeff G * c' + r * c' = c * c' := by
      show (c - r) * c' + r * c' = c * c'
      rw [← add_mul_split, Naturals.sub_add_cancel (round0_ceiling_bound_sub G)]
    have hSub2 : round0ProposerCeilingCoeff G' * c + r' * c = c' * c := by
      show (c' - r') * c + r' * c = c' * c
      rw [← add_mul_split, Naturals.sub_add_cancel (round0_ceiling_bound_sub G')]
    have hRemLt : r' * c < r * c' := by
      show G'.discountB.num * (G'.discountA.den - G'.discountA.num) * (G.discountA.den * G.discountB.den) <
        G.discountB.num * (G.discountA.den - G.discountA.num) * (G'.discountA.den * G'.discountB.den)
      rw [hDiscountBEq]
      have hL :
          G.discountB.num * (G'.discountA.den - G'.discountA.num) * (G.discountA.den * G.discountB.den) =
            G.discountB.num * G.discountB.den * ((G'.discountA.den - G'.discountA.num) * G.discountA.den) := by
        rw [Nat.mul_comm G.discountA.den G.discountB.den]
        exact Naturals.mul_mul_mul_comm G.discountB.num (G'.discountA.den - G'.discountA.num)
          G.discountB.den G.discountA.den
      have hR :
          G.discountB.num * (G.discountA.den - G.discountA.num) * (G'.discountA.den * G.discountB.den) =
            G.discountB.num * G.discountB.den * ((G.discountA.den - G.discountA.num) * G'.discountA.den) := by
        rw [Nat.mul_comm G'.discountA.den G.discountB.den]
        exact Naturals.mul_mul_mul_comm G.discountB.num (G.discountA.den - G.discountA.num)
          G.discountB.den G'.discountA.den
      rw [hL, hR]
      exact seqBargain_mul_lt_mul_left (seqBargain_mul_pos hBNumPos G.discountB.denPos) hComplLt
    have hAdded : round0ProposerCeilingCoeff G * c' + r' * c < round0ProposerCeilingCoeff G * c' + r * c' :=
      Nat.add_lt_add_left hRemLt _
    rw [hSub1, Nat.mul_comm c c', ← hSub2] at hAdded
    exact Nat.lt_of_add_lt_add_right hAdded
  exact {
    bRound1CeilingShrinks := hR1
    bRound0ReservationDrops := hR0Drop
    everyOldAcceptableStrictlySlack := hSlack
    aSurplusCeilingStrictlyRises := hCeiling
  }

/-! ## 3. Sequential Lianheng Split-Order Dominance -/

/-- Sequential Lianheng split game over allies `P`: peeling an ally while remaining coalition
strength still meets `blockThreshold` requires `fullInducement p`; once broken (`rem < blockThreshold`),
subduing exposed allies requires only `exposedInducement p ≤ fullInducement p`. -/
structure SeqLianhengGame (P : Type) where
  blockThreshold : Nat
  power : P → Nat
  fullInducement : P → Nat
  exposedInducement : P → Nat
  exposedLeFull : ∀ p, exposedInducement p ≤ fullInducement p

/-- Single sequential Lianheng peel step updating `(remStrength, totalDrain)`. -/
def seqLianhengStep {P : Type} (G : SeqLianhengGame P) (st : Nat × Nat) (p : P) : Nat × Nat :=
  let stepDrain := if G.blockThreshold ≤ st.1 then G.fullInducement p else G.exposedInducement p
  (st.1 - G.power p, st.2 + stepDrain)

/-- Sequential execution of a Lianheng peel sequence `order : List P` from `(remStrength, drain)`. -/
def runSeqLianhengFrom {P : Type} (G : SeqLianhengGame P) : Nat × Nat → List P → Nat × Nat
  | st, [] => st
  | st, p :: ps => runSeqLianhengFrom G (seqLianhengStep G st p) ps

/-- Sequential execution starting from `initStrength` and `0` diplomatic drain. -/
def runSeqLianheng {P : Type} (G : SeqLianhengGame P) (initStrength : Nat) (order : List P) : Nat × Nat :=
  runSeqLianhengFrom G (initStrength, 0) order

theorem seqLianheng_rem_antitone {P : Type} (G : SeqLianhengGame P) :
    ∀ (order : List P) (st : Nat × Nat), (runSeqLianhengFrom G st order).1 ≤ st.1
  | [], _ => Nat.le_refl _
  | p :: ps, st =>
    Nat.le_trans (seqLianheng_rem_antitone G ps (seqLianhengStep G st p)) (Nat.sub_le st.1 (G.power p))

theorem seqLianheng_drain_monotone {P : Type} (G : SeqLianhengGame P) :
    ∀ (order : List P) (st : Nat × Nat), st.2 ≤ (runSeqLianhengFrom G st order).2
  | [], _ => Nat.le_refl _
  | p :: ps, st =>
    Nat.le_trans (Nat.le_add_right st.2 _)
      (seqLianheng_drain_monotone G ps (seqLianhengStep G st p))

/-- Named Prop-witness (`Gate 3b`) for pivotal-first sequential Lianheng dominating non-pivotal-first. -/
structure SequentialLianhengOrderWitness {P : Type} (G : SeqLianhengGame P)
    (initStrength : Nat) (p q : P) : Prop where
  pivotalBreaksInOneStep : (seqLianhengStep G (initStrength, 0) p).1 < G.blockThreshold
  nonPivotalLeavesBlocking : G.blockThreshold ≤ (seqLianhengStep G (initStrength, 0) q).1
  pivotalOrderStrictlyLessDrain :
    (runSeqLianheng G initStrength [p, q]).2 < (runSeqLianheng G initStrength [q, p]).2
  reserveBandSeparatesOrders :
    ∃ diploReserve,
      (runSeqLianheng G initStrength [p, q]).2 ≤ diploReserve ∧
      ¬ ((runSeqLianheng G initStrength [q, p]).2 ≤ diploReserve)

/-- **Sequential Lianheng Pivotal-Order Dominance (`sequential_lianheng_pivotal_order_dominates`, `0` axioms):**
For any allies `p, q` where `p` is pivotal (`initStrength - power p < blockThreshold`) and `q` is
non-pivotal (`blockThreshold ≤ initStrength - power q`) with strictly lower exposed inducement
(`exposedInducement q < fullInducement q`), peeling `p` before `q` breaks blocking in one step,
strictly reduces total diplomatic drain, and succeeds within any `diploReserve` between the two
totals where `[q, p]` exhausts reserve. -/
theorem sequential_lianheng_pivotal_order_dominates {P : Type} (G : SeqLianhengGame P)
    (initStrength : Nat) (p q : P)
    (hInit : G.blockThreshold ≤ initStrength)
    (hPivotal : initStrength - G.power p < G.blockThreshold)
    (hNonPivotal : G.blockThreshold ≤ initStrength - G.power q)
    (hExposedDrop : G.exposedInducement q < G.fullInducement q) :
    SequentialLianhengOrderWitness G initStrength p q := by
  have hStepP : seqLianhengStep G (initStrength, 0) p =
      (initStrength - G.power p, 0 + G.fullInducement p) := by
    unfold seqLianhengStep
    rw [if_pos hInit]
  have hStepQ : seqLianhengStep G (initStrength, 0) q =
      (initStrength - G.power q, 0 + G.fullInducement q) := by
    unfold seqLianhengStep
    rw [if_pos hInit]
  have hNotP : ¬ G.blockThreshold ≤ initStrength - G.power p := Nat.not_le_of_gt hPivotal
  have hDrainPQ :
      (runSeqLianheng G initStrength [p, q]).2 = G.fullInducement p + G.exposedInducement q := by
    unfold runSeqLianheng runSeqLianhengFrom
    rw [hStepP]
    show (runSeqLianhengFrom G (seqLianhengStep G (initStrength - G.power p, 0 + G.fullInducement p) q) []).2 = _
    unfold runSeqLianhengFrom seqLianhengStep
    rw [if_neg hNotP, Nat.zero_add]
  have hDrainQP :
      (runSeqLianheng G initStrength [q, p]).2 = G.fullInducement q + G.fullInducement p := by
    unfold runSeqLianheng runSeqLianhengFrom
    rw [hStepQ]
    show (runSeqLianhengFrom G (seqLianhengStep G (initStrength - G.power q, 0 + G.fullInducement q) p) []).2 = _
    unfold runSeqLianhengFrom seqLianhengStep
    rw [if_pos hNonPivotal, Nat.zero_add]
  have hStrict :
      (runSeqLianheng G initStrength [p, q]).2 < (runSeqLianheng G initStrength [q, p]).2 := by
    rw [hDrainPQ, hDrainQP, Nat.add_comm (G.fullInducement q) (G.fullInducement p)]
    exact Nat.add_lt_add_left hExposedDrop (G.fullInducement p)
  exact {
    pivotalBreaksInOneStep := by rw [hStepP]; exact hPivotal
    nonPivotalLeavesBlocking := by rw [hStepQ]; exact hNonPivotal
    pivotalOrderStrictlyLessDrain := hStrict
    reserveBandSeparatesOrders :=
      ⟨(runSeqLianheng G initStrength [p, q]).2, Nat.le_refl _, Nat.not_le_of_gt hStrict⟩
  }

theorem seqLianheng_run_append {P : Type} (G : SeqLianhengGame P) :
    ∀ (xs ys : List P) (st : Nat × Nat),
      runSeqLianhengFrom G st (xs ++ ys) = runSeqLianhengFrom G (runSeqLianhengFrom G st xs) ys
  | [], _, _ => rfl
  | p :: xs, ys, st => seqLianheng_run_append G xs ys (seqLianhengStep G st p)

theorem seqLianheng_add_drain {P : Type} (G : SeqLianhengGame P) :
    ∀ (xs : List P) (r d₁ d₂ : Nat), d₁ ≤ d₂ →
      (runSeqLianhengFrom G (r, d₁) xs).2 ≤ (runSeqLianhengFrom G (r, d₂) xs).2 ∧
      ((d₁ < d₂) → (runSeqLianhengFrom G (r, d₁) xs).2 < (runSeqLianhengFrom G (r, d₂) xs).2)
  | [], _, _, _, hLe => ⟨hLe, fun hLt => hLt⟩
  | p :: xs, r, d₁, d₂, hLe => by
    unfold runSeqLianhengFrom seqLianhengStep
    dsimp only
    let sd := if G.blockThreshold ≤ r then G.fullInducement p else G.exposedInducement p
    have hLe' : d₁ + sd ≤ d₂ + sd := Nat.add_le_add_right hLe sd
    have hRec := seqLianheng_add_drain G xs (r - G.power p) (d₁ + sd) (d₂ + sd) hLe'
    exact ⟨hRec.1, fun hLt => hRec.2 (Nat.add_lt_add_right hLt sd)⟩

/-- Every step costs at most `G.fullInducement p` (`G.exposedLeFull`). -/
theorem seqLianheng_broken_step_le_full {P : Type} (G : SeqLianhengGame P) (st : Nat × Nat) (p : P) :
    (seqLianhengStep G st p).2 ≤ st.2 + G.fullInducement p := by
  unfold seqLianhengStep
  dsimp only
  match Nat.lt_or_ge st.1 G.blockThreshold with
  | .inl hLt =>
    rw [if_neg (Nat.not_le_of_gt hLt)]
    exact Nat.add_le_add_left (G.exposedLeFull p) st.2
  | .inr hGe =>
    rw [if_pos hGe]
    exact Nat.le_refl _

/-- General `List P` extension of `sequential_lianheng_pivotal_order_dominates`: peeling pivotal `p`
before non-pivotal `q` strictly lowers total drain across ANY suffix `rest : List P`. -/
theorem sequential_lianheng_tail_prefix_dominates {P : Type} (G : SeqLianhengGame P)
    (initStrength : Nat) (p q : P) (rest : List P)
    (hInit : G.blockThreshold ≤ initStrength)
    (hPivotal : initStrength - G.power p < G.blockThreshold)
    (hNonPivotal : G.blockThreshold ≤ initStrength - G.power q)
    (hExposedDrop : G.exposedInducement q < G.fullInducement q) :
    (runSeqLianheng G initStrength ([p, q] ++ rest)).2 <
      (runSeqLianheng G initStrength ([q, p] ++ rest)).2 := by
  have hDom := sequential_lianheng_pivotal_order_dominates G initStrength p q
    hInit hPivotal hNonPivotal hExposedDrop
  have hRemEq : (runSeqLianheng G initStrength [p, q]).1 =
      (runSeqLianheng G initStrength [q, p]).1 := by
    show initStrength - G.power p - G.power q = initStrength - G.power q - G.power p
    rw [Naturals.sub_sub, Nat.add_comm (G.power p) (G.power q), ← Naturals.sub_sub]
  unfold runSeqLianheng
  rw [seqLianheng_run_append, seqLianheng_run_append]
  have hPair1 :
      runSeqLianhengFrom G (initStrength, 0) [p, q] =
        ((runSeqLianheng G initStrength [p, q]).1, (runSeqLianheng G initStrength [p, q]).2) :=
    rfl
  have hPair2 :
      runSeqLianhengFrom G (initStrength, 0) [q, p] =
        ((runSeqLianheng G initStrength [q, p]).1, (runSeqLianheng G initStrength [q, p]).2) :=
    rfl
  rw [hPair1, hPair2, ← hRemEq]
  exact (seqLianheng_add_drain G rest _ _ _ (Nat.le_of_lt hDom.pivotalOrderStrictlyLessDrain)).2
    hDom.pivotalOrderStrictlyLessDrain

/-! ## 4. Evaluative Independence (`独 ⊭`, `ParamIndep`) -/

/-- Canonical inhabited sequential coalition & bargaining core independent of any evaluative `V`. -/
structure SequentialBargainCore where
  united : UnitedFrontBargainModel
  unitedCap : united.isolationBurden + united.principalEnemy ≤ united.ourForce + united.allyBonus
  unitedConcession : Nat
  unitedInBand :
    united.swingReservation ≤ unitedConcession ∧
    unitedConcession ≤ (united.ourForce + united.allyBonus) - (united.isolationBurden + united.principalEnemy)
  gameLow : AlternatingBargainGame
  gameHigh : AlternatingBargainGame
  surplusEq : gameHigh.totalSurplus = gameLow.totalSurplus
  surplusPos : 0 < gameLow.totalSurplus
  discountBEq : gameHigh.discountB = gameLow.discountB
  bNumPos : 0 < gameLow.discountB.num
  higherPatience : HigherPatience gameHigh.discountA gameLow.discountA
  lianheng : SeqLianhengGame Bool
  lianhengInit : Nat
  lianhengInitBlocks : lianheng.blockThreshold ≤ lianhengInit
  lianhengPivotal : lianhengInit - lianheng.power true < lianheng.blockThreshold
  lianhengNonPivotal : lianheng.blockThreshold ≤ lianhengInit - lianheng.power false
  lianhengDrop : lianheng.exposedInducement false < lianheng.fullInducement false

def canonicalUnitedBargain : UnitedFrontBargainModel where
  ourForce := 10
  principalEnemy := 4
  middleForce := 3
  allyBonus := 2
  isolationBurden := 2
  swingReservation := 2

def canonicalRatioLow : DiscountRatio where
  num := 1
  den := 2
  denPos := Nat.zero_lt_succ 1
  leOne := Nat.le_succ 1

def canonicalRatioHigh : DiscountRatio where
  num := 3
  den := 4
  denPos := Nat.zero_lt_succ 3
  leOne := Nat.le_succ 3

def canonicalGameLow : AlternatingBargainGame where
  totalSurplus := 12
  discountA := canonicalRatioLow
  discountB := canonicalRatioLow

def canonicalGameHigh : AlternatingBargainGame where
  totalSurplus := 12
  discountA := canonicalRatioHigh
  discountB := canonicalRatioLow

def canonicalSeqLianhengGame : SeqLianhengGame Bool where
  blockThreshold := 6
  power b := if b then 4 else 1
  fullInducement b := if b then 3 else 4
  exposedInducement b := if b then 1 else 1
  exposedLeFull b := by
    cases b with
    | true => exact Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)
    | false => exact Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3))

def canonicalSeqBargainCore : SequentialBargainCore where
  united := canonicalUnitedBargain
  unitedCap := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 6))))))
  unitedConcession := 3
  unitedInBand := ⟨Nat.le_succ 2, Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))⟩
  gameLow := canonicalGameLow
  gameHigh := canonicalGameHigh
  surplusEq := rfl
  surplusPos := Nat.zero_lt_succ 11
  discountBEq := rfl
  bNumPos := Nat.zero_lt_succ 0
  higherPatience := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)))))
  lianheng := canonicalSeqLianhengGame
  lianhengInit := 8
  lianhengInitBlocks := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))))))
  lianhengPivotal := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ
    (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))
  lianhengNonPivotal := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))))))
  lianhengDrop := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2))

/-- Mechanistic sequential bargaining & coalition dominance law, vacuously parameterized by
normative orientation `v : V`. -/
def seqBargainCoreLaw {V : Type} (core : SequentialBargainCore) (_ : V) : Prop :=
  UnitedFrontFeasible core.united core.unitedConcession ∧
  BargainingPatienceAdvantageWitness core.gameLow core.gameHigh ∧
  SequentialLianhengOrderWitness core.lianheng core.lianhengInit true false

theorem canonicalSeqBargainCore_holds {V : Type} (v : V) :
    seqBargainCoreLaw canonicalSeqBargainCore v :=
  ⟨(united_front_feasible_iff_concession_band canonicalSeqBargainCore.united
      canonicalSeqBargainCore.unitedCap canonicalSeqBargainCore.unitedConcession).mpr
      canonicalSeqBargainCore.unitedInBand,
   sequential_bargaining_patience_advantage canonicalSeqBargainCore.gameLow
      canonicalSeqBargainCore.gameHigh canonicalSeqBargainCore.surplusEq
      canonicalSeqBargainCore.surplusPos canonicalSeqBargainCore.discountBEq
      canonicalSeqBargainCore.bNumPos canonicalSeqBargainCore.higherPatience,
   sequential_lianheng_pivotal_order_dominates canonicalSeqBargainCore.lianheng
      canonicalSeqBargainCore.lianhengInit true false
      canonicalSeqBargainCore.lianhengInitBlocks canonicalSeqBargainCore.lianhengPivotal
      canonicalSeqBargainCore.lianhengNonPivotal canonicalSeqBargainCore.lianhengDrop⟩

/-- Mechanistic sequential bargaining law satisfies `Becoming.EvaluativeIndependence.Independent`
(`Kernel.Modal.ParamIndep`). -/
theorem seq_bargain_mechanics_param_indep {V : Type} :
    EvaluativeIndependence.Independent (seqBargainCoreLaw (V := V)) :=
  fun _ _ _ h => h

/-- **Bargaining Dominance Not Entails Orientation (`bargaining_dominance_not_entails_orientation`, `0` axioms):**
Routed through `Becoming.EvaluativeIndependence.Independent.cannot_entail` (`ParamIndep`):
concession feasibility, alternating-offer patience advantage, and pivotal Lianheng split dominance
never entail any normative orientation `Target : V → Prop` admitting a rival `v₀`. -/
theorem bargaining_dominance_not_entails_orientation {V : Type}
    (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ core v, seqBargainCoreLaw core v → Target v) :=
  (seq_bargain_mechanics_param_indep (V := V)).cannot_entail
    (canonicalSeqBargainCore_holds v₀) hFails

end ReflexiveEpistemicGame.SequentialCoalitionAndBargaining
