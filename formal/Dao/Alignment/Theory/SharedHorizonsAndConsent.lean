import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Extensions.StrategicMultiAgent
import Dao.Alignment.Theory.MultiSeasonRegen

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Shared Horizons, Consent Shifts, Minimal Memory, and Slow-Ramp Floors

**Main theorem.** `finiteHorizonBackwardCollapse`: in the N-player fishery (`2 ≤ N`) with any
rationing rule satisfying `RationingLaw`, if `0 < b` and `g < (N - 1) * b`, then for every
`IsFiniteHorizonSPE` of any finite horizon `H` and every subgame `(h, s, past)` with `h ≤ H` and
`s ≤ cap`, the step leaves `(deal s claims).2 = 0` and every player's total catch satisfies
`evalFish cap b g deal h s past σ i = (deal s claims).1 i`.
**Main theorem.** `openEndedCoopThresholdIff`: for `2 ≤ N`, `0 < b`, `g = N * q`, and
`dNum < dDen`, proves (1) `(dDen - dNum) * b ≤ dNum * q ↔ dDen * (N * b) ≤ dNum * (N * b + g)`,
(2) above the threshold the cross-multiplied over-claim bound holds for all `c` and `d ≤ b`, and
(3) strictly below the threshold, for all `cap`, `0 < e`, and `b ≤ cap`,
`dNum * coopValueBound N b (grow cap b g e) < dDen * (N * e)`.
**Main theorem.** `roundOneConsentShiftRestoresAdoption`: at `cap = 10`, `b = 5`, `g = 4`,
`q = 2`, `dNum = 11`, `dDen = 15`, `dealPriority 2 10 (10, 10)` pays `(10, 0)` leaving `0` and
`dealCyclic 2 10 (5, 0)` pays `(5, 0)` leaving `5` (growing to `9`), the uncompensated cyclic
switch `(3, 2)` is strictly vetoed (`scaledSwitchPayoff 11 15 2 3 < 4 * 10`), the shifted split
`(5, 0)` restores strict unanimous consent (`4 * 10 < scaledSwitchPayoff 11 15 2 5` and
`0 < scaledSwitchPayoff 11 15 2 0`) with identical sum `3 + 2 = 5 + 0` and next stock `9`,
satisfies the cross-multiplied over-claim bound for all `d ≤ 5`, and fails a `1`-fish round-1
floor for player B (`¬ (1 ≤ 0)`); paired with `consentProcessCoexistenceAndReAdoption`,
witnessing `Invariant` (`5 ≤ s.stock`), disabled uncompensated switches at `stock = 10` and `9`,
and a 5-step `Trace` performing two separate `switchCyclic` adoptions on `fisheryConsentProcess`.
**Main theorem.** `earlyRecordBeatsRecentHistoryPrefixSplit`: for every recent-window length
`W`, histories `histA W` (`[00, 10]` then `W` copies of `00`) and `histB W` (`[11, 01]` then
`W` copies of `01`) share identical `recentBobPrefix W` (`((bobTab false, bobTab true), lastN W obss)`)
yet split `RescuableWith flipMap` (`PrefixSplit`), while `lastReceiptRescueAlwaysWorks` proves
`rescueFromLastReceipt` rescues every finite history whose final state does not have both
`aliceClosed false false = true` and `aliceClosed false true = true`, and
`bobFullHistoryCannotDetectRescuability` proves full Bob observation history still splits
`CanRescue` (`[(true, true), (false, true)]` vs `[(true, false), (false, true)]`).
**Main theorem.** `sixContractSlowRampDominates`: from any `s₀` with `s₀.r ≤ 6` and `s₀.b ≤ 6`,
under the explicitly disclosed exogenous regulator-quota premise `AdmissibleQuota sched`
(`∀ t s, 1 ≤ sched t s`), `slowRampSched` (`1` while `s.b < 6`, `6` once `6 ≤ s.b`) dominates
every admissible schedule in `r`, `b`, and `v` at every round `t`, and `sixContractExactFloors`
proves exact all-round minimum `v` floors `0 / 6 / 10 / 12` for `B₀ = 0 / 1–2 / 3–5 / 6` from
`{ r := 3, b := B₀, v := 12 }`.
**Main theorem.** `ecologyIndependentOfDistribution`: `ecoLaw` (testing `ecoNextStock s ((roundOneSplit v).1 + (roundOneSplit v).2) = 9`)
satisfies `ParamIndep` over `v : Bool` (`(3, 2)` vs `(5, 0)`), while `ConsentHolds` holds at
`true` and fails at `false`, refuting entailment (`ParamIndep.cannotEntail`) and exact closed
classification (`paramIndepRefutesClosedCert`).

Formalizes the multi-agent shared-horizon, consent-transition, minimal-memory, and six-contract
slow-ramp results from `docs/notes/SHARED-HORIZONS.zh.md` and
`docs/notes/COOPERATION-AND-RENEWAL.zh.md` section 1, reusing `MultiSeasonRegen.stepStock`,
`StrategicMultiAgent.updateAct`, `Unfolding.Process`, `FiniteLog.PrefixSplit`, and
`Boundaries.ParamIndep`. Single-player `Planning` in `MultiSeasonRegen` is not duplicated.

## Scope and Premises
* Finite-horizon collapse applies to pure subgame-perfect equilibria under complete visibility,
  zero residual stock value, and zero side payments.
* Open-ended discount results use cross-multiplied natural-number arithmetic (`dNum / dDen`).
* Six-contract slow-ramp optimality explicitly assumes an exogenous regulator enforcing
  `∀ t s, 1 ≤ sched t s` (`AdmissibleQuota sched`); `zeroQuotaPausesAndPreservesTwelve` shows
  dropping `1 ≤ sched t s` while `s.b < 6` lets `B₀ = 0` keep shared capability at `12` in every
  round.
* No retracted rotation or witness-attribution claims are included.
-/

namespace Dao.Alignment.Theory.SharedHorizonsAndConsent

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Extensions.StrategicMultiAgent
open Dao.Alignment.Theory.MultiSeasonRegen

/-! ## 0. Shared Growth Wrapper & `Fin` Summation -/

/-- Post-escapement stock growth reusing `MultiSeasonRegen.stepStock` with `harvest = 0`. -/
def grow (cap b g e : Nat) : Nat :=
  stepStock { initStock := 0, regenCap := cap, broodMin := b, regenGain := g,
              harvest := 0, floor := 0 } e

theorem growBelow {cap b g e : Nat} (h : ¬ b ≤ e) : grow cap b g e = e := by
  unfold grow stepStock
  rw [Nat.sub_zero, iteNeg' h]

theorem growAtLeast {cap b g e : Nat} (h : b ≤ e) : grow cap b g e = natMin cap (e + g) := by
  unfold grow stepStock
  rw [Nat.sub_zero, itePos' h]

theorem growZero {cap b g : Nat} (hb : 0 < b) : grow cap b g 0 = 0 :=
  growBelow (Nat.not_le_of_gt hb)

theorem growLeAdd {cap b g e : Nat} : grow cap b g e ≤ e + g := by
  unfold grow stepStock
  rw [Nat.sub_zero]
  match Nat.decLe b e with
  | isTrue h => rw [if_pos h]; exact natMinLeRight cap (e + g)
  | isFalse h => rw [if_neg h]; exact Nat.le_add_right e g

/-- Sum of `f` over `0, 1, ..., n - 1` inside `Fin N` (assuming `n ≤ N`). -/
def sumFinPrefix {N : Nat} (f : Fin N → Nat) : (n : Nat) → n ≤ N → Nat
  | 0, _ => 0
  | n + 1, hn => sumFinPrefix f n (Nat.le_of_succ_le hn) + f ⟨n, hn⟩

/-- Sum of `f : Fin N → Nat` over all players `0 .. N - 1`. -/
def sumFin {N : Nat} (f : Fin N → Nat) : Nat :=
  sumFinPrefix f N (Nat.le_refl N)

private theorem sumFinPrefixCongr {N : Nat} {f g : Fin N → Nat}
    (h : ∀ i, f i = g i) : ∀ (n : Nat) (hn : n ≤ N),
    sumFinPrefix f n hn = sumFinPrefix g n hn
  | 0, _ => rfl
  | n + 1, hn =>
    addCongr (sumFinPrefixCongr h n (Nat.le_of_succ_le hn)) (h ⟨n, hn⟩)

private theorem sumFinCongr {N : Nat} {f g : Fin N → Nat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g :=
  sumFinPrefixCongr h N (Nat.le_refl N)

private theorem sumFinPrefixLe {N : Nat} {f g : Fin N → Nat}
    (h : ∀ i, f i ≤ g i) : ∀ (n : Nat) (hn : n ≤ N),
    sumFinPrefix f n hn ≤ sumFinPrefix g n hn
  | 0, _ => Nat.le_refl 0
  | n + 1, hn =>
    Nat.add_le_add (sumFinPrefixLe h n (Nat.le_of_succ_le hn)) (h ⟨n, hn⟩)

private theorem sumFinPrefixConst {N : Nat} (c : Nat) : ∀ (n : Nat) (hn : n ≤ N),
    sumFinPrefix (fun _ : Fin N => c) n hn = n * c
  | 0, _ => (Nat.zero_mul c).symm
  | n + 1, hn =>
    (congrArg (· + c) (sumFinPrefixConst c n (Nat.le_of_succ_le hn))).trans
      (Nat.succ_mul n c).symm

private theorem sumFinConst {N : Nat} (c : Nat) :
    sumFin (fun _ : Fin N => c) = N * c :=
  sumFinPrefixConst c N (Nat.le_refl N)

private theorem sumFinPrefixUpdateAdd {N : Nat} (f : Fin N → Nat) (p : Fin N) (v : Nat) :
    ∀ (n : Nat) (hn : n ≤ N),
      sumFinPrefix (updateAct f p v) n hn + (if p.val < n then f p else 0) =
      sumFinPrefix f n hn + (if p.val < n then v else 0)
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := sumFinPrefixUpdateAdd f p v n (Nat.le_of_succ_le hn)
    cases Nat.lt_or_ge p.val n with
    | inl hLt =>
      have hLtS : p.val < n + 1 := Nat.lt_succ_of_lt hLt
      have hNe : (⟨n, hn⟩ : Fin N) ≠ p := fun hEq =>
        Nat.ne_of_lt hLt (congrArg Fin.val hEq).symm
      rw [itePos' hLt, itePos' hLt] at ih
      rw [itePos' hLtS, itePos' hLtS]
      change (sumFinPrefix (updateAct f p v) n (Nat.le_of_succ_le hn) + updateAct f p v ⟨n, hn⟩) + f p =
             (sumFinPrefix f n (Nat.le_of_succ_le hn) + f ⟨n, hn⟩) + v
      rw [updateActNe f hNe v, Nat.add_right_comm _ (f ⟨n, hn⟩) (f p),
          ih, Nat.add_right_comm _ v (f ⟨n, hn⟩)]
    | inr hGe =>
      have hNotLt : ¬ p.val < n := Nat.not_lt_of_ge hGe
      rw [iteNeg' hNotLt, iteNeg' hNotLt, Nat.add_zero, Nat.add_zero] at ih
      cases Nat.eq_or_lt_of_le hGe with
      | inl hEq =>
        have hLtS : p.val < n + 1 := hEq ▸ Nat.lt_succ_self n
        have hFinEq : (⟨n, hn⟩ : Fin N) = p := Fin.ext hEq
        rw [itePos' hLtS, itePos' hLtS]
        change (sumFinPrefix (updateAct f p v) n (Nat.le_of_succ_le hn) + updateAct f p v ⟨n, hn⟩) + f p =
               (sumFinPrefix f n (Nat.le_of_succ_le hn) + f ⟨n, hn⟩) + v
        rw [hFinEq, updateActSelf, ih, Nat.add_right_comm]
      | inr hGt =>
        have hNotLtS : ¬ p.val < n + 1 := Nat.not_lt_of_ge hGt
        have hNe : (⟨n, hn⟩ : Fin N) ≠ p := fun hEq =>
          Nat.ne_of_gt hGt (congrArg Fin.val hEq).symm
        rw [if_neg hNotLtS, if_neg hNotLtS]
        rw [Nat.add_zero (sumFinPrefix (updateAct f p v) (n + 1) hn),
            Nat.add_zero (sumFinPrefix f (n + 1) hn)]
        change sumFinPrefix (updateAct f p v) n (Nat.le_of_succ_le hn) + updateAct f p v ⟨n, hn⟩ =
               sumFinPrefix f n (Nat.le_of_succ_le hn) + f ⟨n, hn⟩
        rw [updateActNe f hNe v, ih]

private theorem sumFinSplitAt {N : Nat} (f : Fin N → Nat) (p : Fin N) :
    sumFin f = f p + sumFin (updateAct f p 0) := by
  have h := sumFinPrefixUpdateAdd f p 0 N (Nat.le_refl N)
  rw [itePos' p.isLt, itePos' p.isLt, Nat.add_zero] at h
  change sumFin f = f p + sumFin (updateAct f p 0)
  exact h.symm.trans (Nat.add_comm _ (f p))

private theorem existsLtOfSumLtConst {N : Nat} (f : Fin N → Nat) (c : Nat)
    (hLt : sumFin f < N * c) : ∃ p : Fin N, f p < c := by
  have aux : ∀ (n : Nat) (hn : n ≤ N),
      sumFinPrefix f n hn < n * c → ∃ p : Fin N, p.val < n ∧ f p < c := by
    intro n
    induction n with
    | zero =>
      intro _ h
      rw [Nat.zero_mul] at h
      exact False.elim (Nat.not_lt_zero 0 h)
    | succ n ih =>
      intro hn h
      change sumFinPrefix f n _ + f ⟨n, hn⟩ < (n + 1) * c at h
      rw [Nat.succ_mul] at h
      cases Nat.lt_or_ge (sumFinPrefix f n (Nat.le_of_succ_le hn)) (n * c) with
      | inl hPrev =>
        obtain ⟨p, hVp, hFp⟩ := ih (Nat.le_of_succ_le hn) hPrev
        exact ⟨p, Nat.lt_succ_of_lt hVp, hFp⟩
      | inr hGe =>
        cases Nat.lt_or_ge (f ⟨n, hn⟩) c with
        | inl hHere => exact ⟨⟨n, hn⟩, Nat.lt_succ_self n, hHere⟩
        | inr hGeHere =>
          exact False.elim (Nat.not_lt_of_ge (Nat.add_le_add hGe hGeHere) h)
  obtain ⟨p, _, hFp⟩ := aux N (Nat.le_refl N) (sumFinConst c ▸ hLt)
  exact ⟨p, hFp⟩

private theorem leSumFin {N : Nat} (f : Fin N → Nat) (p : Fin N) : f p ≤ sumFin f := by
  rw [sumFinSplitAt f p]
  exact Nat.le_add_right _ _

/-! ## 1. N-Player Fishery Rationing & Finite-Horizon Backward-Induction Collapse -/

/-- A claim vector for `N` players. -/
abbrev Claims (N : Nat) := Fin N → Nat

/-- Abstract rationing law satisfied by both cyclic one-fish-at-a-time service and priority
service: exact conservation, individual landed catch bounded by claim, and full satisfaction of
every claim whenever positive escapement remains. -/
structure RationingLaw {N : Nat} (deal : Nat → Claims N → Claims N × Nat) : Prop where
  sumEq : ∀ s c, sumFin (deal s c).1 + (deal s c).2 = s
  leClaims : ∀ s c i, (deal s c).1 i ≤ c i
  remPosAllSat : ∀ s c, 0 < (deal s c).2 → ∀ i, (deal s c).1 i = c i

/-- One cyclic pass through players `0, 1, ..., N - 1`, handing out at most one fish per seat. -/
def dealPassAux {N : Nat} (claims : Claims N) :
    Nat → Claims N → Nat → Claims N × Nat
  | 0, landed, rem => (landed, rem)
  | k + 1, landed, rem =>
    match rem with
    | 0 => (landed, 0)
    | r + 1 =>
      let idx := N - (k + 1)
      if h : idx < N then
        let p : Fin N := ⟨idx, h⟩
        if landed p < claims p then
          dealPassAux claims k (updateAct landed p (landed p + 1)) r
        else
          dealPassAux claims k landed (r + 1)
      else
        dealPassAux claims k landed (r + 1)

/-- Repeated cyclic passes until either stock runs out or no player has remaining demand. -/
def dealCyclicAux {N : Nat} (claims : Claims N) :
    Nat → Claims N → Nat → Claims N × Nat
  | 0, landed, rem => (landed, rem)
  | fuel + 1, landed, rem =>
    let res := dealPassAux claims N landed rem
    if res.2 = rem then res else dealCyclicAux claims fuel res.1 res.2

/-- Cyclic one-fish-at-a-time rationing for `N` players starting from stock `s`. -/
def dealCyclic (N : Nat) (s : Nat) (claims : Claims N) : Claims N × Nat :=
  dealCyclicAux claims s (fun _ => 0) s

private theorem subLtOfSuccLe {N k : Nat} (hk : k + 1 ≤ N) : N - (k + 1) < N := by
  cases Nat.eq_or_lt_of_le (Nat.sub_le N (k + 1)) with
  | inl hEq =>
    have hAdd := subAddCancel hk
    rw [hEq] at hAdd
    exact False.elim (succNeZero k (addLeftCancel (k := N) (hAdd.trans (Nat.add_zero N).symm)))
  | inr hLt => exact hLt

private theorem subSuccAddOne {N k : Nat} (hk : k + 1 ≤ N) : N - (k + 1) + 1 = N - k := by
  have h1 : (N - (k + 1) + 1) + k = N := by
    rw [Nat.add_assoc, Nat.add_comm 1 k]
    exact subAddCancel hk
  exact addRightCancel k (h1.trans (subAddCancel (Nat.le_of_succ_le hk)).symm)

private theorem sumFinUpdateSame {N : Nat} (f : Fin N → Nat) (p : Fin N) (v : Nat) :
    sumFin (updateAct (updateAct f p v) p 0) = sumFin (updateAct f p 0) :=
  sumFinCongr fun j => by
    cases decEq j p with
    | isTrue hEq => subst hEq; rw [updateActSelf, updateActSelf]
    | isFalse hNe => rw [updateActNe _ hNe, updateActNe _ hNe, updateActNe _ hNe]

private theorem dealPassAuxPreserves {N : Nat} (claims : Claims N) :
    ∀ (k : Nat) (landed : Claims N) (rem : Nat),
      (∀ i, landed i ≤ claims i) →
      (let res := dealPassAux claims k landed rem
       sumFin res.1 + res.2 = sumFin landed + rem ∧
       (∀ i, landed i ≤ res.1 i) ∧
       (∀ i, res.1 i ≤ claims i))
  | 0, _, _, hLe => ⟨rfl, fun _ => Nat.le_refl _, hLe⟩
  | k + 1, _, 0, hLe => ⟨rfl, fun _ => Nat.le_refl _, hLe⟩
  | k + 1, landed, r + 1, hLe => by
    unfold dealPassAux
    dsimp only
    match Nat.decLt (N - (k + 1)) N with
    | isFalse hNot =>
      rw [dif_neg hNot]
      exact dealPassAuxPreserves claims k landed (r + 1) hLe
    | isTrue hIdx =>
      rw [dif_pos hIdx]
      match Nat.decLt (landed ⟨N - (k + 1), hIdx⟩) (claims ⟨N - (k + 1), hIdx⟩) with
      | isFalse hNotLt =>
        rw [if_neg hNotLt]
        exact dealPassAuxPreserves claims k landed (r + 1) hLe
      | isTrue hLt =>
        rw [if_pos hLt]
        let p : Fin N := ⟨N - (k + 1), hIdx⟩
        let landed' := updateAct landed p (landed p + 1)
        have hLe' : ∀ i, landed' i ≤ claims i := fun i => by
          cases decEq i p with
          | isTrue hEq => subst hEq; dsimp only [landed']; rw [updateActSelf]; exact hLt
          | isFalse hNe => dsimp only [landed']; rw [updateActNe landed hNe]; exact hLe i
        have hMonoStep : ∀ i, landed i ≤ landed' i := fun i => by
          cases decEq i p with
          | isTrue hEq =>
            subst hEq; dsimp only [landed']; rw [updateActSelf]; exact Nat.le_succ _
          | isFalse hNe =>
            dsimp only [landed']; rw [updateActNe landed hNe]; exact Nat.le_refl _
        obtain ⟨hSum, hMono, hBound⟩ := dealPassAuxPreserves claims k landed' r hLe'
        have hSumStep : sumFin landed' + r = sumFin landed + (r + 1) := by
          rw [sumFinSplitAt landed' p, sumFinSplitAt landed p]
          dsimp only [landed']
          rw [updateActSelf, sumFinUpdateSame landed p (landed p + 1),
              Nat.add_right_comm (landed p) 1 (sumFin (updateAct landed p 0)),
              Nat.add_assoc (landed p + sumFin (updateAct landed p 0)) 1 r,
              Nat.add_comm 1 r]
        exact ⟨hSum.trans hSumStep, fun i => Nat.le_trans (hMonoStep i) (hMono i), hBound⟩

private theorem dealPassAuxStuckSat {N : Nat} (claims : Claims N) :
    ∀ (k : Nat) (landed : Claims N) (rem : Nat),
      k ≤ N →
      (∀ i, landed i ≤ claims i) →
      0 < (dealPassAux claims k landed rem).2 →
      (dealPassAux claims k landed rem).2 = rem →
      ∀ i : Fin N, N - k ≤ i.val → landed i = claims i
  | 0, _, _, _, _, _, _, i, hi => by
    rw [Nat.sub_zero] at hi
    exact False.elim (Nat.not_lt_of_ge hi i.isLt)
  | _ + 1, _, 0, _, _, hPos, _, _, _ =>
    False.elim (Nat.not_lt_zero 0 hPos)
  | k + 1, landed, r + 1, hk, hLe, hPos, hEqRem, i, hi => by
    unfold dealPassAux at hPos hEqRem
    dsimp only at hPos hEqRem
    have hIdx : N - (k + 1) < N := subLtOfSuccLe hk
    rw [dif_pos hIdx] at hPos hEqRem
    let p : Fin N := ⟨N - (k + 1), hIdx⟩
    match Nat.decLt (landed p) (claims p) with
    | isTrue hLt =>
      rw [itePos' hLt] at hPos hEqRem
      have hPres := dealPassAuxPreserves claims k (updateAct landed p (landed p + 1)) r (fun j => by
        cases decEq j p with
        | isTrue hEq => subst hEq; rw [updateActSelf]; exact hLt
        | isFalse hNe => rw [updateActNe landed hNe]; exact hLe j)
      have hSumMono : (dealPassAux claims k (updateAct landed p (landed p + 1)) r).2 ≤ r := by
        have h1 := sumFinPrefixLe hPres.2.1 N (Nat.le_refl N)
        exact leOfAddLeAddLeft (Nat.le_trans (Nat.add_le_add_right h1 _) (Nat.le_of_eq hPres.1))
      rw [hEqRem] at hSumMono
      exact False.elim (Nat.not_succ_le_self r hSumMono)
    | isFalse hNotLt =>
      rw [iteNeg' hNotLt] at hPos hEqRem
      have hAtP : landed p = claims p := Nat.le_antisymm (hLe p) (Nat.ge_of_not_lt hNotLt)
      cases Nat.eq_or_lt_of_le hi with
      | inl hEq =>
        have hIp : i = p := Fin.ext hEq.symm
        rw [hIp]; exact hAtP
      | inr hGt =>
        exact dealPassAuxStuckSat claims k landed (r + 1) (Nat.le_of_succ_le hk) hLe hPos hEqRem i
          (subSuccAddOne hk ▸ hGt)

private theorem dealPassAuxStuckLandedEq {N : Nat} (claims : Claims N) :
    ∀ (k : Nat) (landed : Claims N) (rem : Nat),
      (∀ i, landed i ≤ claims i) →
      (dealPassAux claims k landed rem).2 = rem →
      ∀ i, (dealPassAux claims k landed rem).1 i = landed i
  | 0, _, _, _, _ => fun _ => rfl
  | _ + 1, _, 0, _, _ => fun _ => rfl
  | k + 1, landed, r + 1, hLe, hEqRem => fun i => by
    unfold dealPassAux at hEqRem ⊢
    dsimp only at hEqRem ⊢
    match Nat.decLt (N - (k + 1)) N with
    | isFalse hNot =>
      rw [dif_neg hNot] at hEqRem ⊢
      exact dealPassAuxStuckLandedEq claims k landed (r + 1) hLe hEqRem i
    | isTrue hIdx =>
      rw [dif_pos hIdx] at hEqRem ⊢
      match Nat.decLt (landed ⟨N - (k + 1), hIdx⟩) (claims ⟨N - (k + 1), hIdx⟩) with
      | isFalse hNotLt =>
        rw [if_neg hNotLt] at hEqRem ⊢
        exact dealPassAuxStuckLandedEq claims k landed (r + 1) hLe hEqRem i
      | isTrue hLt =>
        rw [if_pos hLt] at hEqRem ⊢
        let p : Fin N := ⟨N - (k + 1), hIdx⟩
        have hPres := dealPassAuxPreserves claims k (updateAct landed p (landed p + 1)) r (fun j => by
          cases decEq j p with
          | isTrue hEq => subst hEq; rw [updateActSelf]; exact hLt
          | isFalse hNe => rw [updateActNe landed hNe]; exact hLe j)
        have hSumMono : (dealPassAux claims k (updateAct landed p (landed p + 1)) r).2 ≤ r := by
          have h1 := sumFinPrefixLe hPres.2.1 N (Nat.le_refl N)
          exact leOfAddLeAddLeft (Nat.le_trans (Nat.add_le_add_right h1 _) (Nat.le_of_eq hPres.1))
        rw [hEqRem] at hSumMono
        exact False.elim (Nat.not_succ_le_self r hSumMono)

private theorem dealCyclicAuxLaws {N : Nat} (claims : Claims N) :
    ∀ (fuel : Nat) (landed : Claims N) (rem : Nat),
      rem ≤ fuel →
      (∀ i, landed i ≤ claims i) →
      (let res := dealCyclicAux claims fuel landed rem
       sumFin res.1 + res.2 = sumFin landed + rem ∧
       (∀ i, res.1 i ≤ claims i) ∧
       (0 < res.2 → ∀ i, res.1 i = claims i))
  | 0, _, rem, hRem, hLe => by
    have h0 : rem = 0 := Nat.eq_zero_of_le_zero hRem
    exact ⟨rfl, hLe, fun hPos => False.elim (Nat.not_lt_zero rem (h0.symm ▸ hPos))⟩
  | fuel + 1, landed, rem, hRem, hLe => by
    unfold dealCyclicAux
    let step := dealPassAux claims N landed rem
    have hStepPres := dealPassAuxPreserves claims N landed rem hLe
    have hStepLeRem : step.2 ≤ rem := by
      have h1 := sumFinPrefixLe hStepPres.2.1 N (Nat.le_refl N)
      exact leOfAddLeAddLeft (Nat.le_trans (Nat.add_le_add_right h1 _) (Nat.le_of_eq hStepPres.1))
    cases decEq step.2 rem with
    | isTrue hEq =>
      rw [if_pos hEq]
      refine ⟨hStepPres.1, hStepPres.2.2, fun hPos i => ?_⟩
      exact (dealPassAuxStuckLandedEq claims N landed rem hLe hEq i).trans
        (dealPassAuxStuckSat claims N landed rem (Nat.le_refl N) hLe hPos hEq i
          (by rw [Nat.sub_self]; exact Nat.zero_le _))
    | isFalse hNe =>
      rw [if_neg hNe]
      have hNextLe : step.2 ≤ fuel := by
        cases Nat.lt_or_eq_of_le hStepLeRem with
        | inl hLt => exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hRem)
        | inr hEq => exact False.elim (hNe hEq)
      obtain ⟨hSum, hBound, hSat⟩ := dealCyclicAuxLaws claims fuel step.1 step.2 hNextLe hStepPres.2.2
      exact ⟨hSum.trans hStepPres.1, hBound, hSat⟩

/-- `dealCyclic N` obeys `RationingLaw`. -/
theorem dealCyclicLaw (N : Nat) : RationingLaw (dealCyclic N) where
  sumEq s c := by
    have h := (dealCyclicAuxLaws c s (fun _ => 0) s (Nat.le_refl s) (fun _ => Nat.zero_le _)).1
    have hZ : sumFin (fun _ : Fin N => 0) = 0 := by rw [sumFinConst, Nat.mul_zero]
    rw [hZ, Nat.zero_add] at h
    exact h
  leClaims s c := (dealCyclicAuxLaws c s (fun _ => 0) s (Nat.le_refl s) (fun _ => Nat.zero_le _)).2.1
  remPosAllSat s c :=
    (dealCyclicAuxLaws c s (fun _ => 0) s (Nat.le_refl s) (fun _ => Nat.zero_le _)).2.2

/-- Priority rationing: fills seat `0` completely before moving to seat `1`, and so on. -/
def dealPriorityAux {N : Nat} (claims : Claims N) :
    Nat → Claims N → Nat → Claims N × Nat
  | 0, landed, rem => (landed, rem)
  | k + 1, landed, rem =>
    let idx := N - (k + 1)
    if h : idx < N then
      let p : Fin N := ⟨idx, h⟩
      let take := natMin rem (claims p)
      dealPriorityAux claims k (updateAct landed p take) (rem - take)
    else
      dealPriorityAux claims k landed rem

/-- Priority rationing starting from stock `s` with seats filled in ascending order. -/
def dealPriority (N : Nat) (s : Nat) (claims : Claims N) : Claims N × Nat :=
  dealPriorityAux claims N (fun _ => 0) s

private theorem dealPriorityAuxLaws {N : Nat} (claims : Claims N) :
    ∀ (k : Nat) (landed : Claims N) (rem : Nat),
      k ≤ N →
      (∀ i, landed i ≤ claims i) →
      (∀ i : Fin N, N - k ≤ i.val → landed i = 0) →
      (let res := dealPriorityAux claims k landed rem
       sumFin res.1 + res.2 = sumFin landed + rem ∧
       (∀ i, landed i ≤ res.1 i) ∧
       (∀ i, res.1 i ≤ claims i) ∧
       (0 < res.2 → ∀ i : Fin N, N - k ≤ i.val → res.1 i = claims i) ∧
       (∀ i : Fin N, i.val < N - k → res.1 i = landed i))
  | 0, _, _, _, hLe, _ =>
    ⟨rfl, fun _ => Nat.le_refl _, hLe,
     fun _ i hi => by
       rw [Nat.sub_zero] at hi
       exact False.elim (Nat.not_lt_of_ge hi i.isLt),
     fun _ _ => rfl⟩
  | k + 1, landed, rem, hk, hLe, hZero => by
    unfold dealPriorityAux
    have hIdx : N - (k + 1) < N := subLtOfSuccLe hk
    rw [ditePos' hIdx]
    let p : Fin N := ⟨N - (k + 1), hIdx⟩
    let take := natMin rem (claims p)
    let landed' := updateAct landed p take
    have hSucc : N - (k + 1) + 1 = N - k := subSuccAddOne hk
    have hLe' : ∀ i, landed' i ≤ claims i := fun i => by
      cases decEq i p with
      | isTrue hEq => subst hEq; dsimp only [landed', take]; rw [updateActSelf]; exact natMinLeRight _ _
      | isFalse hNe => dsimp only [landed']; rw [updateActNe landed hNe]; exact hLe i
    have hMonoStep : ∀ i, landed i ≤ landed' i := fun i => by
      cases decEq i p with
      | isTrue hEq =>
        subst hEq; dsimp only [landed']; rw [updateActSelf, hZero p (Nat.le_refl _)]; exact Nat.zero_le _
      | isFalse hNe =>
        dsimp only [landed']; rw [updateActNe landed hNe]; exact Nat.le_refl _
    have hZero' : ∀ i : Fin N, N - k ≤ i.val → landed' i = 0 := fun i hi => by
      have hNe : i ≠ p := fun hEq => by
        have hV : i.val = N - (k + 1) := congrArg Fin.val hEq
        rw [← hSucc, hV] at hi
        exact Nat.not_succ_le_self _ hi
      dsimp only [landed']
      rw [updateActNe landed hNe]
      exact hZero i (Nat.le_trans (Nat.le_of_lt (hSucc ▸ Nat.lt_succ_self _)) hi)
    obtain ⟨hSum, hMono, hBound, hSat, hKeep⟩ :=
      dealPriorityAuxLaws claims k landed' (rem - take) (Nat.le_of_succ_le hk) hLe' hZero'
    have hSumStep : sumFin landed' + (rem - take) = sumFin landed + rem := by
      rw [sumFinSplitAt landed' p, sumFinSplitAt landed p]
      dsimp only [landed']
      rw [updateActSelf, sumFinUpdateSame landed p take, hZero p (Nat.le_refl _), Nat.zero_add,
          Nat.add_right_comm take (sumFin (updateAct landed p 0)) (rem - take),
          Nat.add_comm (take + (rem - take)) (sumFin (updateAct landed p 0))]
      exact congrArg (sumFin (updateAct landed p 0) + ·) (addSubOfLe (natMinLeLeft rem (claims p)))
    refine ⟨hSum.trans hSumStep, fun i => Nat.le_trans (hMonoStep i) (hMono i), hBound, ?_, ?_⟩
    · intro hPos i hi
      cases Nat.eq_or_lt_of_le hi with
      | inl hEq =>
        have hIp : i = p := Fin.ext hEq.symm
        rw [hIp]
        have hPKeep : (dealPriorityAux claims k landed' (rem - take)).1 p = take := by
          have := hKeep p (hSucc ▸ Nat.lt_succ_self _)
          dsimp only [landed'] at this
          rw [this, updateActSelf landed p take]
        have hRemLe : (dealPriorityAux claims k landed' (rem - take)).2 ≤ rem - take :=
          leOfAddLeAddLeft (Nat.le_trans
            (Nat.add_le_add_right (sumFinPrefixLe hMono N (Nat.le_refl N)) _)
            (Nat.le_of_eq hSum))
        have hPosSub : 0 < rem - take := Nat.lt_of_lt_of_le hPos hRemLe
        have hTakeEq : take = claims p := by
          dsimp only [take]
          cases Nat.lt_or_ge (claims p) rem with
          | inl hLt => exact natMinEqRight (Nat.le_of_lt hLt)
          | inr hGe =>
            dsimp only [take] at hPosSub
            rw [natMinEqLeft hGe, subEqZeroOfLe (Nat.le_refl rem)] at hPosSub
            exact False.elim (Nat.lt_irrefl 0 hPosSub)
        exact hPKeep.trans hTakeEq
      | inr hGt => exact hSat hPos i (hSucc ▸ hGt)
    · intro i hi
      have hNe : i ≠ p := fun hEq => by
        have hV : i.val = N - (k + 1) := congrArg Fin.val hEq
        rw [hV] at hi
        exact Nat.lt_irrefl _ hi
      rw [hKeep i (Nat.lt_trans hi (hSucc ▸ Nat.lt_succ_self _))]
      exact updateActNe landed hNe take

/-- `dealPriority N` obeys `RationingLaw`. -/
theorem dealPriorityLaw (N : Nat) : RationingLaw (dealPriority N) where
  sumEq s c := by
    have h := (dealPriorityAuxLaws c N (fun _ => 0) s (Nat.le_refl N)
      (fun _ => Nat.zero_le _) (fun _ _ => rfl)).1
    have hZ : sumFin (fun _ : Fin N => 0) = 0 := by rw [sumFinConst, Nat.mul_zero]
    rw [hZ, Nat.zero_add] at h
    exact h
  leClaims s c :=
    (dealPriorityAuxLaws c N (fun _ => 0) s (Nat.le_refl N)
      (fun _ => Nat.zero_le _) (fun _ _ => rfl)).2.2.1
  remPosAllSat s c hPos i :=
    (dealPriorityAuxLaws c N (fun _ => 0) s (Nat.le_refl N)
      (fun _ => Nat.zero_le _) (fun _ _ => rfl)).2.2.2.1 hPos i
      (by rw [Nat.sub_self]; exact Nat.zero_le _)

/-- Universal unilateral-grabbing lemma: under any `RationingLaw`, if positive escapement `e > 0`
remains, then any player `p` who raises their claim to `d ≥ s` clears the entire pool (`rem' = 0`)
and captures at least `landed p + e`. -/
theorem unilateralGrabClearsAndGains {N : Nat} {deal : Nat → Claims N → Claims N × Nat}
    (hLaw : RationingLaw deal) (s : Nat) (c : Claims N) (p : Fin N) (d : Nat) (hd : s ≤ d)
    (hEsc : 0 < (deal s c).2) :
    let c' := updateAct c p d
    (deal s c').2 = 0 ∧ (deal s c).1 p + (deal s c).2 ≤ (deal s c').1 p := by
  intro c'
  have hSat := hLaw.remPosAllSat s c hEsc
  have hRemZero : (deal s c').2 = 0 := by
    cases Nat.eq_zero_or_pos (deal s c').2 with
    | inl h0 => exact h0
    | inr hPos =>
      have hP : (deal s c').1 p = d := by
        have := hLaw.remPosAllSat s c' hPos p
        dsimp only [c'] at this
        rw [updateActSelf] at this
        exact this
      have hSum := hLaw.sumEq s c'
      have hSLe : s ≤ sumFin (deal s c').1 :=
        Nat.le_trans (hP ▸ hd) (leSumFin (deal s c').1 p)
      have hLe : s + (deal s c').2 ≤ s + 0 := by
        rw [Nat.add_zero]
        exact Nat.le_trans (Nat.add_le_add_right hSLe _) (Nat.le_of_eq hSum)
      exact False.elim (Nat.not_lt_of_ge (leOfAddLeAddLeft hLe) hPos)
  have hOtherLe : sumFin (updateAct (deal s c').1 p 0) ≤ sumFin (updateAct (deal s c).1 p 0) :=
    sumFinPrefixLe (fun j => by
      cases decEq j p with
      | isTrue hEq => subst hEq; rw [updateActSelf, updateActSelf]; exact Nat.le_refl 0
      | isFalse hNe =>
        rw [updateActNe _ hNe, updateActNe _ hNe]
        have h1 := hLaw.leClaims s c' j
        dsimp only [c'] at h1
        rw [updateActNe c hNe] at h1
        exact Nat.le_trans h1 (Nat.le_of_eq (hSat j).symm)) N (Nat.le_refl N)
  have hOld : (deal s c).1 p + sumFin (updateAct (deal s c).1 p 0) + (deal s c).2 = s := by
    rw [← sumFinSplitAt (deal s c).1 p]; exact hLaw.sumEq s c
  have hNew : (deal s c').1 p + sumFin (updateAct (deal s c').1 p 0) = s := by
    rw [← sumFinSplitAt (deal s c').1 p]
    have := hLaw.sumEq s c'; rw [hRemZero, Nat.add_zero] at this; exact this
  have hIneq : ((deal s c).1 p + (deal s c).2) + sumFin (updateAct (deal s c').1 p 0) ≤
      (deal s c').1 p + sumFin (updateAct (deal s c').1 p 0) :=
    Nat.le_trans (Nat.add_le_add_left hOtherLe _)
      (Nat.le_of_eq (by rw [Nat.add_right_comm ((deal s c).1 p) (deal s c).2 _, hOld, hNew]))
  exact ⟨hRemZero, leOfAddLeAddRight _ hIneq⟩

/-- Pure strategy profile for the finite-horizon `N`-player fishery. -/
abbrev FishStrat (N : Nat) := Fin N → Nat → Nat → List (Claims N) → Nat

/-- Total undiscounted landed catch for player `i` starting with `h` seasons remaining after today. -/
def evalFish (cap b g : Nat) {N : Nat} (deal : Nat → Claims N → Claims N × Nat) :
    Nat → Nat → List (Claims N) → FishStrat N → Fin N → Nat
  | 0, s, past, σ, i => (deal s (fun j => σ j 0 s past)).1 i
  | h + 1, s, past, σ, i =>
    let claims := fun j => σ j (h + 1) s past
    let res := deal s claims
    res.1 i + evalFish cap b g deal h (grow cap b g res.2) (claims :: past) σ i

/-- One-shot subgame-perfect equilibrium condition across every subgame with remaining horizon
`h ≤ H` and stock `s ≤ cap`: no player `i` can strictly gain by unilaterally changing the current
claim to any `d ≤ cap`. -/
def IsFiniteHorizonSPE (cap b g H : Nat) {N : Nat}
    (deal : Nat → Claims N → Claims N × Nat) (σ : FishStrat N) : Prop :=
  ∀ h, h ≤ H → ∀ s, s ≤ cap → ∀ past (i : Fin N) d, d ≤ cap →
    let claims := fun j => σ j h s past
    let claims' := updateAct claims i d
    let res' := deal s claims'
    res'.1 i + (match h with
      | 0 => 0
      | h' + 1 => evalFish cap b g deal h' (grow cap b g res'.2) (claims' :: past) σ i) ≤
    evalFish cap b g deal h s past σ i

private theorem evalFishZeroStock (cap b g : Nat) {N : Nat}
    {deal : Nat → Claims N → Claims N × Nat} (hLaw : RationingLaw deal) (hb : 0 < b) :
    ∀ h past (σ : FishStrat N) i, evalFish cap b g deal h 0 past σ i = 0
  | 0, past, σ, i => by
    have hS := hLaw.sumEq 0 (fun j => σ j 0 0 past)
    have hE : (deal 0 (fun j => σ j 0 0 past)).2 = 0 :=
      Nat.eq_zero_of_le_zero (leOfAddLeLeft (Nat.le_of_eq hS))
    rw [hE, Nat.add_zero] at hS
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (leSumFin _ i) (Nat.le_of_eq hS))
  | h + 1, past, σ, i => by
    unfold evalFish
    have hS := hLaw.sumEq 0 (fun j => σ j (h + 1) 0 past)
    have hE : (deal 0 (fun j => σ j (h + 1) 0 past)).2 = 0 :=
      Nat.eq_zero_of_le_zero (leOfAddLeLeft (Nat.le_of_eq hS))
    have hL : (deal 0 (fun j => σ j (h + 1) 0 past)).1 i = 0 := by
      rw [hE, Nat.add_zero] at hS
      exact Nat.eq_zero_of_le_zero (Nat.le_trans (leSumFin _ i) (Nat.le_of_eq hS))
    dsimp only
    rw [hL, hE, growZero hb, evalFishZeroStock cap b g hLaw hb h _ σ i]

private theorem growLtNMul {cap b g N e : Nat} (hN : 2 ≤ N) (hSmall : g < (N - 1) * b)
    (he : 0 < e) : grow cap b g e < N * e := by
  have hNSplit : N = (N - 1) + 1 := (subAddCancel (Nat.le_trans (by decide : 1 ≤ 2) hN)).symm
  cases Nat.lt_or_ge e b with
  | inl hLt =>
    rw [growBelow (Nat.not_le_of_gt hLt)]
    have h1 : 1 * e < N * e := Nat.mul_lt_mul_of_pos_right hN he
    rw [Nat.one_mul] at h1
    exact h1
  | inr hGe =>
    have h1 : e + g < e + (N - 1) * b := Nat.add_lt_add_left hSmall e
    have h2 : e + (N - 1) * b ≤ e + (N - 1) * e :=
      Nat.add_le_add_left (Nat.mul_le_mul_left (N - 1) hGe) e
    have h3 : e + (N - 1) * e = N * e := by
      conv => rhs; rw [hNSplit]
      rw [Nat.succ_mul, Nat.add_comm]
    exact Nat.lt_of_le_of_lt growLeAdd (Nat.lt_of_lt_of_le h1 (h3 ▸ h2))

/-- **Finite-Horizon Backward-Induction Collapse (`finiteHorizonBackwardCollapse`):**
For any `N ≥ 2` players, any rationing rule obeying `RationingLaw` (including both `dealCyclic`
and `dealPriority`), `0 < b`, and `g < (N - 1) * b`, EVERY pure subgame-perfect equilibrium `σ`
of ANY finite horizon `H` clears the pool on every step (`esc = 0`) and yields zero continuation
payoff after the current season. -/
theorem finiteHorizonBackwardCollapse {N : Nat} (cap b g H : Nat)
    {deal : Nat → Claims N → Claims N × Nat} (hLaw : RationingLaw deal)
    (hN : 2 ≤ N) (hb : 0 < b) (hSmall : g < (N - 1) * b)
    (σ : FishStrat N) (hSPE : IsFiniteHorizonSPE cap b g H deal σ) :
    ∀ h, h ≤ H → ∀ s, s ≤ cap → ∀ past,
      let claims := fun j => σ j h s past
      (deal s claims).2 = 0 ∧
      (∀ i, evalFish cap b g deal h s past σ i = (deal s claims).1 i) := by
  intro h
  induction h with
  | zero =>
    intro _ s hSCap past
    refine ⟨?_, fun _ => rfl⟩
    cases Nat.eq_zero_or_pos (deal s (fun j => σ j 0 s past)).2 with
    | inl h0 => exact h0
    | inr hPos =>
      let p : Fin N := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hN⟩
      obtain ⟨_, hGain⟩ :=
        unilateralGrabClearsAndGains hLaw s (fun j => σ j 0 s past) p cap hSCap hPos
      have hDev := hSPE 0 (Nat.zero_le H) s hSCap past p cap (Nat.le_refl cap)
      dsimp only at hDev
      rw [Nat.add_zero] at hDev
      have hBad := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hPos _) (Nat.le_trans hGain hDev)
      exact False.elim (Nat.lt_irrefl _ hBad)
  | succ h ih =>
    intro hLeH s hSCap past
    let claims := fun j => σ j (h + 1) s past
    let res := deal s claims
    have hNextLeCap : grow cap b g res.2 ≤ cap := by
      unfold grow stepStock
      rw [Nat.sub_zero]
      match Nat.decLe b res.2 with
      | isTrue hB => rw [if_pos hB]; exact natMinLeLeft cap (res.2 + g)
      | isFalse hB =>
        rw [if_neg hB]
        exact Nat.le_trans (leOfAddLeLeft (Nat.le_of_eq (hLaw.sumEq s claims))) hSCap
    have hIH := ih (Nat.le_of_succ_le hLeH) (grow cap b g res.2) hNextLeCap (claims :: past)
    have hEscZero : res.2 = 0 := by
      cases Nat.eq_zero_or_pos res.2 with
      | inl h0 => exact h0
      | inr hPos =>
        let cont : Fin N → Nat :=
          fun i => evalFish cap b g deal h (grow cap b g res.2) (claims :: past) σ i
        have hContSum : sumFin cont = grow cap b g res.2 := by
          have hEq : sumFin cont = sumFin (deal (grow cap b g res.2) _).1 :=
            sumFinCongr hIH.2
          have hS := hLaw.sumEq (grow cap b g res.2)
            (fun j => σ j h (grow cap b g res.2) (claims :: past))
          rw [hIH.1, Nat.add_zero] at hS
          exact hEq.trans hS
        have hContLt : sumFin cont < N * res.2 :=
          hContSum ▸ growLtNMul hN hSmall hPos
        obtain ⟨p, hPLt⟩ := existsLtOfSumLtConst cont res.2 hContLt
        obtain ⟨hRem', hGain⟩ :=
          unilateralGrabClearsAndGains hLaw s claims p cap hSCap hPos
        have hDev := hSPE (h + 1) hLeH s hSCap past p cap (Nat.le_refl cap)
        dsimp only at hDev
        rw [hRem', growZero hb, evalFishZeroStock cap b g hLaw hb h _ σ p, Nat.add_zero] at hDev
        have hStrict : res.1 p + cont p < (deal s (updateAct claims p cap)).1 p :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hPLt (res.1 p)) hGain
        exact False.elim (Nat.not_lt_of_ge hDev hStrict)
    refine ⟨hEscZero, fun i => ?_⟩
    change res.1 i + evalFish cap b g deal h (grow cap b g res.2) (claims :: past) σ i = res.1 i
    rw [hEscZero, growZero hb, evalFishZeroStock cap b g hLaw hb h _ σ i, Nat.add_zero]

/-- Concrete corollary matching `SHARED-HORIZONS.zh.md`: for `N = 2, cap = 10, b = 5, g = 4`,
BOTH cyclic rationing and priority rationing collapse every pure SPE at ANY horizon `H` on day 1. -/
theorem twoPlayerCap10CollapsesAllHorizons (H : Nat) (σ : FishStrat 2) :
    (IsFiniteHorizonSPE 10 5 4 H (dealCyclic 2) σ →
      ∀ past, (dealCyclic 2 10 (fun j => σ j H 10 past)).2 = 0) ∧
    (IsFiniteHorizonSPE 10 5 4 H (dealPriority 2) σ →
      ∀ past, (dealPriority 2 10 (fun j => σ j H 10 past)).2 = 0) :=
  ⟨fun hSPE past =>
     (finiteHorizonBackwardCollapse 10 5 4 H (dealCyclicLaw 2) (Nat.le_refl 2)
       (by decide : 0 < 5) (by decide : 4 < (2 - 1) * 5) σ hSPE
       H (Nat.le_refl H) 10 (Nat.le_refl 10) past).1,
   fun hSPE past =>
     (finiteHorizonBackwardCollapse 10 5 4 H (dealPriorityLaw 2) (Nat.le_refl 2)
       (by decide : 0 < 5) (by decide : 4 < (2 - 1) * 5) σ hSPE
       H (Nat.le_refl H) 10 (Nat.le_refl 10) past).1⟩

/-! ## 2. Open-Ended Horizon Cross-Multiplied `Nat` Discount Threshold -/

/-- Value-bound potential `W(s)`: `s` when `s < b`, else `s + (N - 1) * b`. -/
def coopValueBound (N b s : Nat) : Nat :=
  if b ≤ s then s + (N - 1) * b else s

private theorem coopValueBoundLe (N b s : Nat) : s ≤ coopValueBound N b s := by
  unfold coopValueBound
  match Nat.decLe b s with
  | isTrue h => rw [if_pos h]; exact Nat.le_add_right _ _
  | isFalse h => rw [if_neg h]; exact Nat.le_refl s

/-- Exact algebraic equivalence between the per-player renewal threshold
`(dDen - dNum) * b ≤ dNum * q` and the aggregate cross-multiplied threshold
`dDen * (N * b) ≤ dNum * (N * b + g)` when `g = N * q`. -/
theorem coopThresholdIff (N b g q dNum dDen : Nat)
    (hN : 2 ≤ N) (hg : g = N * q) (hLt : dNum < dDen) :
    (dDen - dNum) * b ≤ dNum * q ↔ dDen * (N * b) ≤ dNum * (N * b + g) := by
  have hNPos : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 2) hN
  have hSubAdd : (dDen - dNum) * b + dNum * b = dDen * b := by
    rw [← addMulSplit, subAddCancel (Nat.le_of_lt hLt)]
  have hStep1 : (dDen - dNum) * b ≤ dNum * q ↔ dDen * b ≤ dNum * (b + q) := by
    rw [Nat.mul_add]
    constructor
    · intro h
      have := Nat.add_le_add_right h (dNum * b)
      rw [hSubAdd, Nat.add_comm (dNum * q) (dNum * b)] at this
      exact this
    · intro h
      rw [← hSubAdd, Nat.add_comm (dNum * b) (dNum * q)] at h
      exact leOfAddLeAddRight (dNum * b) h
  have hScale : N * (dDen * b) ≤ N * (dNum * (b + q)) ↔ dDen * b ≤ dNum * (b + q) :=
    ⟨fun h => by
       cases Nat.lt_or_ge (dNum * (b + q)) (dDen * b) with
       | inr hGe => exact hGe
       | inl hL =>
         exact False.elim (Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_left hL hNPos)),
     Nat.mul_le_mul_left N⟩
  have hLhs : N * (dDen * b) = dDen * (N * b) := mulTurn N dDen b
  have hRhs : N * (dNum * (b + q)) = dNum * (N * b + g) := by
    rw [mulTurn N dNum (b + q), Nat.mul_add, ← hg]
  exact hStep1.trans (hScale.symm.trans (by rw [hLhs, hRhs]))

/-- Bellman one-step value bound at the critical discount `δ* = (N * b) / (N * b + g)`:
for every `e ≤ s`, `(N * b) * W(grow e) ≤ (N * b + g) * (N * e)` AND
`(N * b + g) * (s - e) + (N * b) * W(grow e) ≤ (N * b + g) * W(s)`. -/
theorem bellmanStepBound (N cap b g s e : Nat) (hN : 2 ≤ N) (hES : e ≤ s) :
    (N * b) * coopValueBound N b (grow cap b g e) ≤ (N * b + g) * (N * e) ∧
    (N * b + g) * (s - e) + (N * b) * coopValueBound N b (grow cap b g e) ≤
      (N * b + g) * coopValueBound N b s := by
  have hN1 : 1 ≤ N := Nat.le_trans (by decide : 1 ≤ 2) hN
  have hNSplit : (N - 1) + 1 = N := subAddCancel hN1
  have hFirst : (N * b) * coopValueBound N b (grow cap b g e) ≤ (N * b + g) * (N * e) := by
    cases Nat.lt_or_ge e b with
    | inl hLt =>
      have hGrow : grow cap b g e = e := growBelow (Nat.not_le_of_gt hLt)
      have hW : coopValueBound N b e = e := by
        unfold coopValueBound; exact iteNeg' (Nat.not_le_of_gt hLt)
      rw [hGrow, hW]
      have h1 : N * b ≤ (N * b + g) * N :=
        Nat.le_trans (Nat.le_add_right _ g) (Nat.le_mul_of_pos_right _ hN1)
      calc (N * b) * e ≤ ((N * b + g) * N) * e := Nat.mul_le_mul_right e h1
        _ = (N * b + g) * (N * e) := mulAssocNat _ _ _
    | inr hGe =>
      have hGrowLe : grow cap b g e ≤ e + g := growLeAdd
      have hWLe : coopValueBound N b (grow cap b g e) ≤ e + g + (N - 1) * b := by
        unfold coopValueBound
        match Nat.decLe b (grow cap b g e) with
        | isTrue h => rw [if_pos h]; exact Nat.add_le_add_right hGrowLe _
        | isFalse h =>
          rw [if_neg h]; exact Nat.le_trans hGrowLe (Nat.le_add_right _ _)
      have hCore : (N * b) * (e + (N - 1) * b) ≤ (N * b) * (N * e) := by
        apply Nat.mul_le_mul_left
        calc e + (N - 1) * b ≤ e + (N - 1) * e :=
              Nat.add_le_add_left (Nat.mul_le_mul_left (N - 1) hGe) e
          _ = ((N - 1) + 1) * e := by rw [Nat.succ_mul, Nat.add_comm]
          _ = N * e := by rw [hNSplit]
      have hGain : (N * b) * g ≤ g * (N * e) := by
        rw [Nat.mul_comm g (N * e)]
        exact Nat.mul_le_mul_right g (Nat.mul_le_mul_left N hGe)
      calc (N * b) * coopValueBound N b (grow cap b g e)
          ≤ (N * b) * (e + g + (N - 1) * b) := Nat.mul_le_mul_left _ hWLe
        _ = (N * b) * ((e + (N - 1) * b) + g) := by
            congr 1; rw [Nat.add_right_comm]
        _ = (N * b) * (e + (N - 1) * b) + (N * b) * g := Nat.mul_add _ _ _
        _ ≤ (N * b) * (N * e) + g * (N * e) := Nat.add_le_add hCore hGain
        _ = (N * b + g) * (N * e) := (addMulSplit _ _ _).symm
  have hSecond : (N * b + g) * (s - e) + (N * b) * coopValueBound N b (grow cap b g e) ≤
      (N * b + g) * coopValueBound N b s := by
    cases Nat.lt_or_ge e b with
    | inl hLt =>
      have hGrow : grow cap b g e = e := growBelow (Nat.not_le_of_gt hLt)
      have hW : coopValueBound N b e = e := by
        unfold coopValueBound; exact iteNeg' (Nat.not_le_of_gt hLt)
      rw [hGrow, hW]
      calc (N * b + g) * (s - e) + (N * b) * e
          ≤ (N * b + g) * (s - e) + (N * b + g) * e :=
            Nat.add_le_add_left (Nat.mul_le_mul_right e (Nat.le_add_right _ g)) _
        _ = (N * b + g) * ((s - e) + e) := (Nat.mul_add _ _ _).symm
        _ = (N * b + g) * s := by rw [subAddCancel hES]
        _ ≤ (N * b + g) * coopValueBound N b s :=
            Nat.mul_le_mul_left _ (coopValueBoundLe N b s)
    | inr hGe =>
      have hBS : b ≤ s := Nat.le_trans hGe hES
      have hWS : coopValueBound N b s = s + (N - 1) * b := by
        unfold coopValueBound; exact itePos' hBS
      have hGrowLe : grow cap b g e ≤ e + g := growLeAdd
      have hWLe : coopValueBound N b (grow cap b g e) ≤ e + g + (N - 1) * b := by
        unfold coopValueBound
        match Nat.decLe b (grow cap b g e) with
        | isTrue h => rw [if_pos h]; exact Nat.add_le_add_right hGrowLe _
        | isFalse h =>
          rw [if_neg h]; exact Nat.le_trans hGrowLe (Nat.le_add_right _ _)
      have hNbLe : N * b ≤ e + (N - 1) * b := by
        calc N * b = ((N - 1) + 1) * b := by rw [hNSplit]
          _ = (N - 1) * b + b := by rw [Nat.succ_mul]
          _ = b + (N - 1) * b := Nat.add_comm _ _
          _ ≤ e + (N - 1) * b := Nat.add_le_add_right hGe _
      have hMid : (N * b) * (e + g + (N - 1) * b) ≤ (N * b + g) * (e + (N - 1) * b) := by
        have hEqL : (N * b) * (e + g + (N - 1) * b) =
            (N * b) * (e + (N - 1) * b) + g * (N * b) := by
          rw [show e + g + (N - 1) * b = (e + (N - 1) * b) + g by rw [Nat.add_right_comm],
              Nat.mul_add, Nat.mul_comm (N * b) g]
        rw [hEqL, addMulSplit]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left g hNbLe) _
      rw [hWS]
      calc (N * b + g) * (s - e) + (N * b) * coopValueBound N b (grow cap b g e)
          ≤ (N * b + g) * (s - e) + (N * b) * (e + g + (N - 1) * b) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hWLe) _
        _ ≤ (N * b + g) * (s - e) + (N * b + g) * (e + (N - 1) * b) :=
            Nat.add_le_add_left hMid _
        _ = (N * b + g) * ((s - e) + (e + (N - 1) * b)) := (Nat.mul_add _ _ _).symm
        _ = (N * b + g) * (s + (N - 1) * b) := by
            congr 1; rw [← Nat.add_assoc, subAddCancel hES]
  exact ⟨hFirst, hSecond⟩

/-- Cross-multiplied discounted cumulative catch plus tail value bound over `T` seasons at any
discount `dNum / dDen` with `dNum * (N * b + g) ≤ dDen * (N * b)`. -/
def discCatchScaled (dNum dDen cap b g : Nat) : Nat → Nat → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | T + 1, s, esc =>
    let e := natMin s (esc 0)
    natPow dDen T * (s - e) +
      dNum * discCatchScaled dNum dDen cap b g T (grow cap b g e) (fun i => esc (i + 1))

private theorem bellmanStepScaled (N cap b g s e dNum dDen : Nat)
    (hN : 2 ≤ N) (hb : 0 < b) (hES : e ≤ s)
    (hSub : dNum * (N * b + g) ≤ dDen * (N * b)) :
    dDen * (s - e) + dNum * coopValueBound N b (grow cap b g e) ≤
      dDen * coopValueBound N b s := by
  have hCrit := (bellmanStepBound N cap b g s e hN hES).2
  have hNB : 0 < N * b := Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hN) hb
  have hNBG : 0 < N * b + g := Nat.lt_of_lt_of_le hNB (Nat.le_add_right _ g)
  have hScaled : (N * b + g) * ((N * b) * (dDen * (s - e) + dNum * coopValueBound N b (grow cap b g e))) ≤
      (N * b + g) * ((N * b) * (dDen * coopValueBound N b s)) := by
    calc (N * b + g) * ((N * b) * (dDen * (s - e) + dNum * coopValueBound N b (grow cap b g e)))
        = (N * b) * (dDen * ((N * b + g) * (s - e)) +
            (dNum * (N * b + g)) * coopValueBound N b (grow cap b g e)) := by
          rw [mulTurn (N * b + g) (N * b), Nat.mul_add]
          congr 1; congr 1
          · rw [mulTurn (N * b + g) dDen]
          · rw [← mulAssocNat, Nat.mul_comm (N * b + g) dNum]
      _ ≤ (N * b) * (dDen * ((N * b + g) * (s - e)) +
            (dDen * (N * b)) * coopValueBound N b (grow cap b g e)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hSub) _)
      _ = (N * b) * (dDen * ((N * b + g) * (s - e) +
            (N * b) * coopValueBound N b (grow cap b g e))) := by
          rw [Nat.mul_add dDen, ← mulAssocNat dDen (N * b)]
      _ ≤ (N * b) * (dDen * ((N * b + g) * coopValueBound N b s)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hCrit)
      _ = (N * b + g) * ((N * b) * (dDen * coopValueBound N b s)) := by
          rw [mulTurn dDen (N * b + g), mulTurn (N * b) (N * b + g)]
  have h1 : (N * b) * (dDen * (s - e) + dNum * coopValueBound N b (grow cap b g e)) ≤
      (N * b) * (dDen * coopValueBound N b s) := by
    cases Nat.lt_or_ge ((N * b) * (dDen * coopValueBound N b s))
        ((N * b) * (dDen * (s - e) + dNum * coopValueBound N b (grow cap b g e))) with
    | inr hGe => exact hGe
    | inl hL => exact False.elim (Nat.not_lt_of_ge hScaled (Nat.mul_lt_mul_of_pos_left hL hNBG))
  cases Nat.lt_or_ge (dDen * coopValueBound N b s)
      (dDen * (s - e) + dNum * coopValueBound N b (grow cap b g e)) with
  | inr hGe => exact hGe
  | inl hL => exact False.elim (Nat.not_lt_of_ge h1 (Nat.mul_lt_mul_of_pos_left hL hNB))

private def stockAfter (cap b g : Nat) (s : Nat) (esc : Nat → Nat) : Nat → Nat
  | 0 => s
  | T + 1 => grow cap b g (natMin (stockAfter cap b g s esc T) (esc T))

private theorem stockAfterSucc (cap b g : Nat) (s : Nat) (esc : Nat → Nat) : ∀ T : Nat,
    stockAfter cap b g s esc (T + 1) =
    stockAfter cap b g (grow cap b g (natMin s (esc 0))) (fun i => esc (i + 1)) T := by
  intro T
  induction T with
  | zero => rfl
  | succ T ih => exact congrArg (fun st => grow cap b g (natMin st (esc (T + 1)))) ih

theorem bellmanTelescopeBound (N cap b g dNum dDen : Nat)
    (hN : 2 ≤ N) (hb : 0 < b) (hDen : 0 < dDen)
    (hSub : dNum * (N * b + g) ≤ dDen * (N * b)) :
    ∀ T s esc,
      discCatchScaled dNum dDen cap b g T s esc +
        natPow dNum T * coopValueBound N b (stockAfter cap b g s esc T) ≤
      natPow dDen T * coopValueBound N b s := by
  intro T
  induction T with
  | zero =>
    intro s _
    change 0 + 1 * coopValueBound N b s ≤ 1 * coopValueBound N b s
    rw [Nat.zero_add]
    exact Nat.le_refl _
  | succ T ih =>
    intro s esc
    let e := natMin s (esc 0)
    have hStep := bellmanStepScaled N cap b g s e dNum dDen hN hb (natMinLeLeft s (esc 0)) hSub
    have hIH := ih (grow cap b g e) (fun i => esc (i + 1))
    rw [stockAfterSucc]

    change (natPow dDen T * (s - e) +
      dNum * discCatchScaled dNum dDen cap b g T (grow cap b g e) (fun i => esc (i + 1))) +
      (dNum * natPow dNum T) * coopValueBound N b _ ≤
      (dDen * natPow dDen T) * coopValueBound N b s
    calc (natPow dDen T * (s - e) +
            dNum * discCatchScaled dNum dDen cap b g T (grow cap b g e) (fun i => esc (i + 1))) +
            (dNum * natPow dNum T) * coopValueBound N b _
        = natPow dDen T * (s - e) +
            dNum * (discCatchScaled dNum dDen cap b g T (grow cap b g e) (fun i => esc (i + 1)) +
              natPow dNum T * coopValueBound N b _) := by
          rw [Nat.add_assoc, mulAssocNat dNum (natPow dNum T), ← Nat.mul_add]
      _ ≤ natPow dDen T * (s - e) + dNum * (natPow dDen T * coopValueBound N b (grow cap b g e)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left dNum hIH) _
      _ = natPow dDen T * (s - e) + natPow dDen T * (dNum * coopValueBound N b (grow cap b g e)) := by
          rw [mulTurn dNum (natPow dDen T)]
      _ ≤ natPow dDen T * (dDen * coopValueBound N b s) := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left (natPow dDen T)
            (Nat.le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left (s - e) hDen) _) hStep)
      _ = (dDen * natPow dDen T) * coopValueBound N b s := by
          rw [← mulAssocNat, Nat.mul_comm (natPow dDen T) dDen]

/-- Strict sub-threshold obstruction: whenever `dNum * (N * b + g) < dDen * (N * b)`,
`0 < e`, `0 < b`, and `b ≤ cap`, the discounted aggregate continuation bound is strictly less
than `N * e`, so NO continuation payoff vector bounded by `coopValueBound` can deter a
unilateral grab of `e`. -/
theorem belowThresholdBlocksEscapement (N cap b g dNum dDen e : Nat)
    (hN : 2 ≤ N) (he : 0 < e) (hb : 0 < b) (hBCap : b ≤ cap)
    (hBelow : dNum * (N * b + g) < dDen * (N * b)) :
    dNum * coopValueBound N b (grow cap b g e) < dDen * (N * e) := by
  have hCrit := (bellmanStepBound N cap b g e e hN (Nat.le_refl e)).1
  have hNBG : 0 < N * b + g :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hN) hb)
      (Nat.le_add_right _ g)
  have hWPos : 0 < coopValueBound N b (grow cap b g e) := by
    have hPosGrow : 0 < grow cap b g e := by
      unfold grow stepStock; rw [Nat.sub_zero]
      match Nat.decLe b e with
      | isTrue h =>
        rw [if_pos h]
        exact Nat.lt_of_lt_of_le hb
          (leNatMin hBCap (Nat.le_trans h (Nat.le_add_right e g)))
      | isFalse h => rw [if_neg h]; exact he
    exact Nat.lt_of_lt_of_le hPosGrow (coopValueBoundLe N b _)
  have hScaled : (N * b + g) * (dNum * coopValueBound N b (grow cap b g e)) <
      (N * b + g) * (dDen * (N * e)) := by
    calc (N * b + g) * (dNum * coopValueBound N b (grow cap b g e))
        = (dNum * (N * b + g)) * coopValueBound N b (grow cap b g e) := by
          rw [← mulAssocNat, Nat.mul_comm (N * b + g) dNum]
      _ < (dDen * (N * b)) * coopValueBound N b (grow cap b g e) :=
          Nat.mul_lt_mul_of_pos_right hBelow hWPos
      _ = dDen * ((N * b) * coopValueBound N b (grow cap b g e)) := mulAssocNat _ _ _
      _ ≤ dDen * ((N * b + g) * (N * e)) := Nat.mul_le_mul_left dDen hCrit
      _ = (N * b + g) * (dDen * (N * e)) := mulTurn dDen (N * b + g) (N * e)
  exact ltOfMulLtMulLeft hScaled

/-- Sufficiency check for the open-ended cooperative grim/renewal equilibrium (cross-multiplied by
`dDen * (dDen - dNum)`): when `dDen * (N * b) ≤ dNum * (N * b + g)` (equivalently
`(dDen - dNum) * b ≤ dNum * q` with `g = N * q`), neither over-claiming `d ≤ b` (taking `d` extra
today and triggering punishment where at most `b - d` fish remain next season) nor under-claiming
`d` (losing `d` today and gaining at most `d` next season) beats staying on the renewal path. -/
theorem openEndedCoopIC (N b g q dNum dDen c d : Nat)
    (hN : 2 ≤ N) (hg : g = N * q) (hLt : dNum < dDen)
    (hTh : dDen * (N * b) ≤ dNum * (N * b + g)) (hd : d ≤ b) :
    let dDiff := dDen - dNum
    -- Over-claim deviation: extra `d` today + max punishment catch `b - d` next season
    dDen * dDiff * (c + d) + dDiff * dNum * (b - d) ≤ dDen * dDiff * c + dDen * dNum * q ∧
    -- Under-claim deviation: lose `d` today (`d ≤ c`) + max extra `d` next season
    (d ≤ c → dDen * dDiff * (c - d) + dDiff * dNum * d + dDen * dNum * q ≤
      dDen * dDiff * c + dDen * dNum * q) := by
  intro dDiff
  have hQ : dDiff * b ≤ dNum * q := (coopThresholdIff N b g q dNum dDen hN hg hLt).mpr hTh
  have hOver : dDen * dDiff * (c + d) + dDiff * dNum * (b - d) ≤
      dDen * dDiff * c + dDen * dNum * q := by
    have h1 : dDen * d + dNum * (b - d) ≤ dDen * b := by
      have hSub : dNum * (b - d) + dNum * d = dNum * b := by
        rw [← Nat.mul_add, subAddCancel hd]
      have hAdd : dDen * d = dDiff * d + dNum * d := by
        rw [← addMulSplit, subAddCancel (Nat.le_of_lt hLt)]
      rw [hAdd, Nat.add_assoc (dDiff * d) (dNum * d) _, Nat.add_comm (dNum * d) _, hSub]
      calc dDiff * d + dNum * b ≤ dDiff * b + dNum * b :=
            Nat.add_le_add_right (Nat.mul_le_mul_left dDiff hd) _
        _ = dDen * b := by rw [← addMulSplit, subAddCancel (Nat.le_of_lt hLt)]
    have h2 : dDiff * (dDen * d + dNum * (b - d)) ≤ dDen * (dNum * q) :=
      Nat.le_trans (Nat.mul_le_mul_left dDiff h1)
        (by rw [mulTurn dDiff dDen b]; exact Nat.mul_le_mul_left dDen hQ)
    calc dDen * dDiff * (c + d) + dDiff * dNum * (b - d)
        = dDen * dDiff * c + dDiff * (dDen * d + dNum * (b - d)) := by
          rw [Nat.mul_add, Nat.add_assoc]; congr 1
          rw [Nat.mul_add, ← mulAssocNat dDiff dDen d, Nat.mul_comm dDiff dDen,
              ← mulAssocNat dDiff dNum (b - d)]
      _ ≤ dDen * dDiff * c + dDen * dNum * q := by
          rw [mulAssocNat dDen dNum q]; exact Nat.add_le_add_left h2 _
  have hUnder : d ≤ c → dDen * dDiff * (c - d) + dDiff * dNum * d + dDen * dNum * q ≤
      dDen * dDiff * c + dDen * dNum * q := by
    intro hDC
    apply Nat.add_le_add_right
    calc dDen * dDiff * (c - d) + dDiff * dNum * d
        ≤ dDen * dDiff * (c - d) + dDen * dDiff * d := by
          apply Nat.add_le_add_left
          rw [Nat.mul_comm dDiff dNum]
          exact Nat.mul_le_mul_right d (Nat.mul_le_mul_right dDiff (Nat.le_of_lt hLt))
      _ = dDen * dDiff * ((c - d) + d) := (Nat.mul_add _ _ _).symm
      _ = dDen * dDiff * c := by rw [subAddCancel hDC]
  exact ⟨hOver, hUnder⟩

/-- **Exact Open-Ended Cooperative Threshold (`openEndedCoopThresholdIff`):**
Combines the exact cross-multiplied equivalence, sufficiency of one-shot incentive compatibility
at or above the threshold, and strict failure of the Bellman bound below the threshold. -/
theorem openEndedCoopThresholdIff (N b g q dNum dDen : Nat)
    (hN : 2 ≤ N) (hb : 0 < b) (hg : g = N * q) (hLt : dNum < dDen) :
    ((dDen - dNum) * b ≤ dNum * q ↔ dDen * (N * b) ≤ dNum * (N * b + g)) ∧
    (dDen * (N * b) ≤ dNum * (N * b + g) →
      ∀ c d, d ≤ b →
        dDen * (dDen - dNum) * (c + d) + (dDen - dNum) * dNum * (b - d) ≤
          dDen * (dDen - dNum) * c + dDen * dNum * q) ∧
    (dNum * (N * b + g) < dDen * (N * b) →
      ∀ cap e, 0 < e → b ≤ cap →
        dNum * coopValueBound N b (grow cap b g e) < dDen * (N * e)) := by
  refine ⟨coopThresholdIff N b g q dNum dDen hN hg hLt,
          fun hTh c d hd => (openEndedCoopIC N b g q dNum dDen c d hN hg hLt hTh hd).1,
          fun hBelow cap e he hBCap => belowThresholdBlocksEscapement N cap b g dNum dDen e hN he hb hBCap hBelow⟩

/-- Concrete threshold checks from `SHARED-HORIZONS.zh.md` section 2:
`(b=5, g=4, N=2) → δ*=5/7`, `(b=5, g=4, N=4) → δ*=5/6`, `(b=5, g=8, N=4) → δ*=5/7`. -/
theorem tableThresholdsExact :
    (2 * 5 : Nat) * 7 = 5 * (2 * 5 + 4) ∧
    (4 * 5 : Nat) * 6 = 5 * (4 * 5 + 4) ∧
    (4 * 5 : Nat) * 7 = 5 * (4 * 5 + 8) :=
  ⟨rfl, rfl, rfl⟩

/-! ## 3. Incumbent Priority Veto, Round-1 Consent Shift & Shape-1 Process Witness -/

/-- Scaled discounted payoff `(dDen - dNum) * nowPayoff + dNum * q` for a switch leaving brood `b`
with future per-player renewal catch `q` every season. -/
def scaledSwitchPayoff (dNum dDen q nowPayoff : Nat) : Nat :=
  (dDen - dNum) * nowPayoff + dNum * q

/-- Parametric two-player priority veto vs. round-1 consent shift: with `g = 2 * q`,
`dNum < dDen`, `0 < q`, and `dDen * (2 * b) < dNum * (2 * b + g)`, letting
`sq := (dDen - dNum) * (2 * b)`, shifting round-1 catch to `(b, 0)` satisfies
`sq < scaledSwitchPayoff dNum dDen q b` and `0 < scaledSwitchPayoff dNum dDen q 0`. -/
theorem priorityVetoAndConsentShiftParam (b g q dNum dDen : Nat)
    (hg : g = 2 * q) (hLt : dNum < dDen) (hq : 0 < q)
    (hAbove : dDen * (2 * b) < dNum * (2 * b + g)) :
    let sq := (dDen - dNum) * (2 * b)
    sq < scaledSwitchPayoff dNum dDen q b ∧
    0 < scaledSwitchPayoff dNum dDen q 0 := by
  intro sq
  have hDiff : (dDen - dNum) * b < dNum * q := by
    have hSum : dDen * b < dNum * (b + q) := by
      have h2 : 2 * (dDen * b) < 2 * (dNum * (b + q)) := by
        calc 2 * (dDen * b) = dDen * (2 * b) := mulTurn 2 dDen b
          _ < dNum * (2 * b + g) := hAbove
          _ = dNum * (2 * (b + q)) := by rw [hg, ← Nat.mul_add]
          _ = 2 * (dNum * (b + q)) := (mulTurn 2 dNum (b + q)).symm
      exact ltOfMulLtMulLeft h2
    have hSub : (dDen - dNum) * b + dNum * b = dDen * b := by
      rw [← addMulSplit, subAddCancel (Nat.le_of_lt hLt)]
    rw [Nat.mul_add, ← hSub, Nat.add_comm (dNum * b) (dNum * q)] at hSum
    exact ltOfAddLtAddLeft (k := dNum * b) (by
      rw [Nat.add_comm (dNum * b) ((dDen - dNum) * b),
          Nat.add_comm (dNum * b) (dNum * q)]
      exact hSum)
  refine ⟨?_, ?_⟩
  · unfold scaledSwitchPayoff
    have hSq : sq = (dDen - dNum) * b + (dDen - dNum) * b := by
      dsimp only [sq]
      rw [show 2 * b = b + b by rw [Nat.succ_mul, Nat.one_mul], Nat.mul_add]
    rw [hSq]
    exact Nat.add_lt_add_left hDiff _
  · unfold scaledSwitchPayoff
    rw [Nat.mul_zero, Nat.zero_add]
    have hDNumPos : 0 < dNum := by
      cases Nat.eq_zero_or_pos dNum with
      | inl h0 =>
        rw [h0, Nat.zero_mul] at hAbove
        exact False.elim (Nat.not_lt_zero _ hAbove)
      | inr hp => exact hp
    exact Nat.mul_pos hDNumPos hq

/-- **Incumbent Priority Veto & Round-1 Consent Shift (`roundOneConsentShiftRestoresAdoption`):**
At `cap = 10, b = 5, g = 4, q = 2, dNum = 11, dDen = 15` (so `5/7 < 11/15 < 7/9`):
1. Under priority rationing, `(10, 10)` pays `(10, 0)` (scaled `(40, 0)`), leaving stock `0`;
2. An uncompensated cyclic switch `(3, 2)` leaves stock `9` and pays `(34, 30)`, so the incumbent
   strictly vetoes (`34 < 40`);
3. Shifting round-1 allocation to `(5, 0)` yields `(42, 22)` — restoring strict unanimous consent
   (`40 < 42 ∧ 0 < 22`), preserving identical total catch `5` and identical next stock `9`;
4. Round-1 `(5, 0)` satisfies the cross-multiplied over-claim inequality for all `d ≤ 5`
   (`15 * 4 * (5 + d) + 4 * 11 * (5 - d) ≤ 15 * 4 * 5 + 15 * 11 * 2`);
5. Survival-floor caveat: if player B requires `1 ≤ landedB` in round 1, `(5, 0)` fails. -/
theorem roundOneConsentShiftRestoresAdoption :
    let claimsFull : Claims 2 := fun _ => 10
    let claimsComp : Claims 2 := fun i => if i.val = 0 then 5 else 0
    (dealPriority 2 10 claimsFull).1 ⟨0, by decide⟩ = 10 ∧
    (dealPriority 2 10 claimsFull).1 ⟨1, by decide⟩ = 0 ∧
    (dealPriority 2 10 claimsFull).2 = 0 ∧
    (dealCyclic 2 10 claimsComp).1 ⟨0, by decide⟩ = 5 ∧
    (dealCyclic 2 10 claimsComp).1 ⟨1, by decide⟩ = 0 ∧
    (dealCyclic 2 10 claimsComp).2 = 5 ∧
    grow 10 5 4 5 = 9 ∧
    (3 + 2 = 5 + 0 ∧ grow 10 5 4 (10 - (3 + 2)) = grow 10 5 4 (10 - (5 + 0))) ∧
    (scaledSwitchPayoff 11 15 2 3 < 4 * 10) ∧
    (4 * 10 < scaledSwitchPayoff 11 15 2 5 ∧ 0 < scaledSwitchPayoff 11 15 2 0) ∧
    (∀ d, d ≤ 5 →
      15 * 4 * (5 + d) + 4 * 11 * (5 - d) ≤ 15 * 4 * 5 + 15 * 11 * 2) ∧
    (¬ (1 ≤ (dealCyclic 2 10 claimsComp).1 ⟨1, by decide⟩)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, ⟨rfl, rfl⟩, by decide, ⟨by decide, by decide⟩,
          fun d hd => (openEndedCoopIC 2 5 4 2 11 15 5 d (Nat.le_refl 2) rfl
            (by decide : 11 < 15) (by decide : 15 * (2 * 5) ≤ 11 * (2 * 5 + 4)) hd).1,
          by decide⟩

/-- Institutional regime in the two-player consent process. -/
inductive ConsentRegime where
  | priorityOld
  | cyclicOpen
  deriving DecidableEq

/-- State of the two-player consent & renewal process. -/
structure ConsentState where
  regime : ConsentRegime
  stock : Nat
  lastA : Nat
  lastB : Nat
  season : Nat
  deriving DecidableEq

/-- Actions on `fisheryConsentProcess` (no static mechanism switches). -/
inductive ConsentAction where
  | switchCyclic (dA dB : Nat)
  | runCyclic
  | disputeFreeze

/-- Unanimous-consent predicate against one-shot liquidation outside option `4 * stock` at
`dNum = 11, dDen = 15, q = 2`. -/
def unanimousConsent (stock dA dB : Nat) : Prop :=
  4 * stock < scaledSwitchPayoff 11 15 2 dA ∧ 0 < scaledSwitchPayoff 11 15 2 dB

/-- Single two-player fishery consent `Process` (`cap = 10, b = 5, g = 4, dNum = 11, dDen = 15`). -/
def fisheryConsentProcess : Process ConsentState ConsentAction where
  step s act t :=
    match act with
    | .switchCyclic dA dB =>
      s.regime = .priorityOld ∧
      dA + dB ≤ s.stock ∧
      5 ≤ s.stock - (dA + dB) ∧
      unanimousConsent s.stock dA dB ∧
      t = { regime := .cyclicOpen
            stock := grow 10 5 4 (s.stock - (dA + dB))
            lastA := dA
            lastB := dB
            season := s.season + 1 }
    | .runCyclic =>
      s.regime = .cyclicOpen ∧
      9 ≤ s.stock ∧
      t = { regime := .cyclicOpen
            stock := grow 10 5 4 5
            lastA := 2
            lastB := 2
            season := s.season + 1 }
    | .disputeFreeze =>
      s.regime = .cyclicOpen ∧
      t = { regime := .priorityOld
            stock := s.stock
            lastA := 0
            lastB := 0
            season := s.season + 1 }

/-- **Shape-1 Multi-Season Coexistence & Re-Adoption Witness
(`consentProcessCoexistenceAndReAdoption`):**
On the exact same `fisheryConsentProcess`:
1. Uncompensated `switchCyclic 3 2` is disabled at `s₀` (`stock = 10`), and uncompensated
   `switchCyclic 2 2` is disabled at `s₃` (`stock = 9`);
2. `switchCyclic 5 0` initiates `.cyclicOpen` at `stock = 9`, `runCyclic` sustains `(2, 2)`
   coexistence at `stock = 9`, `disputeFreeze` returns to `.priorityOld` without destroying brood,
   `switchCyclic 4 0` **re-adopts** `.cyclicOpen` at `stock = 9`, and `runCyclic` resumes `(2, 2)`;
3. Every state satisfies the brood floor `5 ≤ s.stock` (`Invariant`). -/
theorem consentProcessCoexistenceAndReAdoption :
    let s0 : ConsentState := { regime := .priorityOld, stock := 10, lastA := 0, lastB := 0, season := 0 }
    let s1 : ConsentState := { regime := .cyclicOpen, stock := 9, lastA := 5, lastB := 0, season := 1 }
    let s2 : ConsentState := { regime := .cyclicOpen, stock := 9, lastA := 2, lastB := 2, season := 2 }
    let s3 : ConsentState := { regime := .priorityOld, stock := 9, lastA := 0, lastB := 0, season := 3 }
    let s4 : ConsentState := { regime := .cyclicOpen, stock := 9, lastA := 4, lastB := 0, season := 4 }
    let s5 : ConsentState := { regime := .cyclicOpen, stock := 9, lastA := 2, lastB := 2, season := 5 }
    Invariant fisheryConsentProcess (fun s => 5 ≤ s.stock) ∧
    (¬ Enabled fisheryConsentProcess s0 (.switchCyclic 3 2)) ∧
    (¬ Enabled fisheryConsentProcess s3 (.switchCyclic 2 2)) ∧
    Trace fisheryConsentProcess s0
      [.switchCyclic 5 0, .runCyclic, .disputeFreeze, .switchCyclic 4 0, .runCyclic] s5 ∧
    (5 ≤ s0.stock ∧ 5 ≤ s1.stock ∧ 5 ≤ s2.stock ∧ 5 ≤ s3.stock ∧ 5 ≤ s4.stock ∧ 5 ≤ s5.stock) := by
  intro s0 s1 s2 s3 s4 s5
  have hInv : Invariant fisheryConsentProcess (fun s => 5 ≤ s.stock) := by
    intro s act t hStep hSafe
    cases act with
    | switchCyclic dA dB =>
      obtain ⟨_, _, hBrood, _, rfl⟩ := hStep
      change 5 ≤ grow 10 5 4 (s.stock - (dA + dB))
      rw [growAtLeast hBrood]
      exact leNatMin (by decide : 5 ≤ 10) (Nat.le_trans hBrood (Nat.le_add_right _ 4))
    | runCyclic =>
      obtain ⟨_, _, rfl⟩ := hStep
      change 5 ≤ grow 10 5 4 5
      decide
    | disputeFreeze =>
      obtain ⟨_, rfl⟩ := hStep
      exact hSafe
  have hVeto10 : ¬ Enabled fisheryConsentProcess s0 (.switchCyclic 3 2) := by
    rintro ⟨_, _, _, _, ⟨hA, _⟩, _⟩
    exact Nat.not_lt_of_ge (by decide : scaledSwitchPayoff 11 15 2 3 ≤ 4 * 10) hA
  have hVeto9 : ¬ Enabled fisheryConsentProcess s3 (.switchCyclic 2 2) := by
    rintro ⟨_, _, _, _, ⟨hA, _⟩, _⟩
    exact Nat.not_lt_of_ge (by decide : scaledSwitchPayoff 11 15 2 2 ≤ 4 * 9) hA
  have hTrace : Trace fisheryConsentProcess s0
      [.switchCyclic 5 0, .runCyclic, .disputeFreeze, .switchCyclic 4 0, .runCyclic] s5 :=
    .cons ⟨rfl, by decide, by decide, ⟨by decide, by decide⟩, rfl⟩
      (.cons ⟨rfl, by decide, rfl⟩
        (.cons ⟨rfl, rfl⟩
          (.cons ⟨rfl, by decide, by decide, ⟨by decide, by decide⟩, rfl⟩
            (.cons ⟨rfl, by decide, rfl⟩ (.nil s5)))))
  exact ⟨hInv, hVeto10, hVeto9, hTrace,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/-! ## 4. Intergenerational Minimal-Memory Separation (`验 ⊭`) -/

/-- State of the two-agent convention game (`empirical/agents/concern-contrast/CONVENTION.zh.md`). -/
structure ConvState where
  bobTab : Bool → Bool
  bobLock : Bool → Bool
  lastRec0 : Option Bool
  aliceClosed : Bool → Bool → Bool

/-- Initial blank convention state: Bob sends `false` for both types; Alice keeps all cells open. -/
def convInit : ConvState where
  bobTab _ := false
  bobLock _ := false
  lastRec0 := none
  aliceClosed _ _ := false

/-- Bob's per-round observation `(x, codeSent, gotReceipt)`. -/
abbrev BobObs := Bool × Bool × Bool

/-- One round of the convention game given private pair `(x, y)`. -/
def convStep (s : ConvState) (xy : Bool × Bool) : ConvState × BobObs :=
  let x := xy.1
  let y := xy.2
  let code := s.bobTab x
  let sent := !(s.aliceClosed code y)
  let miss := sent && !(boolEq x y)
  let newClosed := fun c y' => if c = code ∧ y' = y ∧ miss then true else s.aliceClosed c y'
  let newLock := fun x' => if x' = x && sent then true else s.bobLock x'
  let newTab := fun x' =>
    if x' = x then
      if sent then code
      else if s.bobLock x then code
      else !code
    else s.bobTab x'
  let newLast0 := if sent && (code == false) then some x else s.lastRec0
  ({ bobTab := newTab, bobLock := newLock, lastRec0 := newLast0, aliceClosed := newClosed },
   (x, code, sent))

/-- Run the convention game on a history `hs` from state `s`, returning final state and Bob's
observation log (in chronological order). -/
def convRunAux : ConvState → List (Bool × Bool) → ConvState × List BobObs
  | s, [] => (s, [])
  | s, xy :: rest =>
    let (s', obs) := convStep s xy
    let (sEnd, obss) := convRunAux s' rest
    (sEnd, obs :: obss)

def convRun (hs : List (Bool × Bool)) : ConvState × List BobObs :=
  convRunAux convInit hs

/-- Repeat pair `p` exactly `k` times. -/
def repeatPair (p : Bool × Bool) : Nat → List (Bool × Bool)
  | 0 => []
  | k + 1 => p :: repeatPair p k

/-- History `A_W`: `[00, 10]` followed by `W` copies of `00`. -/
def histA (W : Nat) : List (Bool × Bool) :=
  (false, false) :: (true, false) :: repeatPair (false, false) W

/-- History `B_W`: `[11, 01]` followed by `W` copies of `01`. -/
def histB (W : Nat) : List (Bool × Bool) :=
  (true, true) :: (false, true) :: repeatPair (false, true) W

/-- Last `W` entries of a list (if length ≥ W, otherwise the whole list). -/
def lastN {α : Type} (W : Nat) (xs : List α) : List α :=
  xs.drop (xs.length - W)

/-- Bob's recent-window observation summary: current Bob table values plus last `W` observations. -/
def recentBobPrefix (W : Nat) (hs : List (Bool × Bool)) : (Bool × Bool) × List BobObs :=
  let (sEnd, obss) := convRun hs
  ((sEnd.bobTab false, sEnd.bobTab true), lastN W obss)

/-- A rescue map `m : Bool → Bool` works on history `hs` iff it separates `false` and `true` and
leaves both diagonal cells `(m x, x)` open in Alice's final table. -/
def RescuableWith (m : Bool → Bool) (hs : List (Bool × Bool)) : Prop :=
  let s := (convRun hs).1
  m false ≠ m true ∧ s.aliceClosed (m false) false = false ∧ s.aliceClosed (m true) true = false

/-- Swap map `0 ↦ 1, 1 ↦ 0`. -/
def flipMap : Bool → Bool := fun x => !x

/-- One-bit rescue rule using only `lastRec0`: keep `false` for the last type that received a
letter on `false`, assign `true` to the other. -/
def rescueFromLastReceipt : Option Bool → Bool → Bool
  | none, x => x
  | some r, x => if x = r then false else true

private theorem convRunRepeatA (s : ConvState)
    (hTab : ∀ x, s.bobTab x = false) (hLock : ∀ x, s.bobLock x = true)
    (hLast : s.lastRec0 = some true)
    (hC00 : s.aliceClosed false false = true) (hC01 : s.aliceClosed false true = false)
    (hC10 : s.aliceClosed true false = false) (hC11 : s.aliceClosed true true = false) :
    ∀ W : Nat,
      let (sEnd, obss) := convRunAux s (repeatPair (false, false) W)
      (sEnd.bobTab false, sEnd.bobTab true) = (false, false) ∧
      sEnd.lastRec0 = some true ∧
      sEnd.aliceClosed false false = true ∧ sEnd.aliceClosed false true = false ∧
      sEnd.aliceClosed true false = false ∧ sEnd.aliceClosed true true = false ∧
      obss.length = W ∧
      (∀ o, o ∈ obss → o = (false, false, false))
  | 0 => ⟨by rw [hTab false, hTab true], hLast, hC00, hC01, hC10, hC11, rfl, fun _ h => nomatch h⟩
  | W + 1 => by
    unfold repeatPair convRunAux
    have hStep : (convStep s (false, false)).2 = (false, false, false) := by
      unfold convStep; dsimp only; rw [hTab false, hC00]; rfl
    have hTab' : ∀ x, (convStep s (false, false)).1.bobTab x = false := fun x => by
      unfold convStep; dsimp only; rw [hTab false, hC00, hLock false]
      cases x
      · exact if_pos rfl
      · exact (if_neg Bool.noConfusion).trans (hTab true)
    have hLock' : ∀ x, (convStep s (false, false)).1.bobLock x = true := fun x => by
      unfold convStep; dsimp only; rw [hTab false, hC00, Bool.not_true, Bool.and_false]
      exact (if_neg Bool.noConfusion).trans (hLock x)
    have hLast' : (convStep s (false, false)).1.lastRec0 = some true := by
      unfold convStep; dsimp only; rw [hTab false, hC00]
      exact (if_neg Bool.noConfusion).trans hLast
    have hC00' : (convStep s (false, false)).1.aliceClosed false false = true := by
      unfold convStep; dsimp only; rw [hTab false, hC00]
      rw [if_neg (fun h => Bool.noConfusion h.2.2)]
    have hC01' : (convStep s (false, false)).1.aliceClosed false true = false := by
      unfold convStep; dsimp only; rw [hTab false, hC00]
      exact (if_neg (fun h => Bool.noConfusion h.2.2)).trans hC01
    have hC10' : (convStep s (false, false)).1.aliceClosed true false = false := by
      unfold convStep; dsimp only; rw [hTab false, hC00]
      exact (if_neg (fun h => Bool.noConfusion h.2.2)).trans hC10
    have hC11' : (convStep s (false, false)).1.aliceClosed true true = false := by
      unfold convStep; dsimp only; rw [hTab false, hC00]
      exact (if_neg (fun h => Bool.noConfusion h.2.2)).trans hC11
    have ih := convRunRepeatA (convStep s (false, false)).1 hTab' hLock' hLast' hC00' hC01' hC10' hC11' W
    refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1,
            congrArg Nat.succ ih.2.2.2.2.2.2.1, ?_⟩
    intro o hMem
    cases memConsCases hMem with
    | inl hHd => exact hHd.trans hStep
    | inr hTl => exact ih.2.2.2.2.2.2.2 o hTl

private theorem convRunRepeatB (s : ConvState)
    (hTab : ∀ x, s.bobTab x = false) (hLock : ∀ x, s.bobLock x = true)
    (hLast : s.lastRec0 = some false)
    (hC00 : s.aliceClosed false false = false) (hC01 : s.aliceClosed false true = true)
    (hC10 : s.aliceClosed true false = false) (hC11 : s.aliceClosed true true = false) :
    ∀ W : Nat,
      let (sEnd, obss) := convRunAux s (repeatPair (false, true) W)
      (sEnd.bobTab false, sEnd.bobTab true) = (false, false) ∧
      sEnd.lastRec0 = some false ∧
      sEnd.aliceClosed false false = false ∧ sEnd.aliceClosed false true = true ∧
      sEnd.aliceClosed true false = false ∧ sEnd.aliceClosed true true = false ∧
      obss.length = W ∧
      (∀ o, o ∈ obss → o = (false, false, false))
  | 0 => ⟨by rw [hTab false, hTab true], hLast, hC00, hC01, hC10, hC11, rfl, fun _ h => nomatch h⟩
  | W + 1 => by
    unfold repeatPair convRunAux
    have hStep : (convStep s (false, true)).2 = (false, false, false) := by
      unfold convStep; dsimp only; rw [hTab false, hC01]; rfl
    have hTab' : ∀ x, (convStep s (false, true)).1.bobTab x = false := fun x => by
      unfold convStep; dsimp only; rw [hTab false, hC01, hLock false]
      cases x
      · exact if_pos rfl
      · exact (if_neg Bool.noConfusion).trans (hTab true)
    have hLock' : ∀ x, (convStep s (false, true)).1.bobLock x = true := fun x => by
      unfold convStep; dsimp only; rw [hTab false, hC01, Bool.not_true, Bool.and_false]
      exact (if_neg Bool.noConfusion).trans (hLock x)
    have hLast' : (convStep s (false, true)).1.lastRec0 = some false := by
      unfold convStep; dsimp only; rw [hTab false, hC01]
      exact (if_neg Bool.noConfusion).trans hLast
    have hC00' : (convStep s (false, true)).1.aliceClosed false false = false := by
      unfold convStep; dsimp only; rw [hTab false, hC01]
      exact (if_neg (fun h => Bool.noConfusion h.2.2)).trans hC00
    have hC01' : (convStep s (false, true)).1.aliceClosed false true = true := by
      unfold convStep; dsimp only; rw [hTab false, hC01]
      rw [if_neg (fun h => Bool.noConfusion h.2.2)]
    have hC10' : (convStep s (false, true)).1.aliceClosed true false = false := by
      unfold convStep; dsimp only; rw [hTab false, hC01]
      exact (if_neg (fun h => Bool.noConfusion h.2.2)).trans hC10
    have hC11' : (convStep s (false, true)).1.aliceClosed true true = false := by
      unfold convStep; dsimp only; rw [hTab false, hC01]
      exact (if_neg (fun h => Bool.noConfusion h.2.2)).trans hC11
    have ih := convRunRepeatB (convStep s (false, true)).1 hTab' hLock' hLast' hC00' hC01' hC10' hC11' W
    refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1,
            congrArg Nat.succ ih.2.2.2.2.2.2.1, ?_⟩
    intro o hMem
    cases memConsCases hMem with
    | inl hHd => exact hHd.trans hStep
    | inr hTl => exact ih.2.2.2.2.2.2.2 o hTl

private theorem lastNDropConst {α : Type} (c : α) (a b : α) :
    ∀ {xs : List α}, (∀ x, x ∈ xs → x = c) → lastN xs.length (a :: b :: xs) = xs
  | xs, hAll => by
    unfold lastN
    have hLen : (a :: b :: xs).length - xs.length = 2 := by
      change (xs.length + 2) - xs.length = 2
      exact addSubCancelLeft xs.length 2
    rw [hLen]
    rfl

private theorem listEqRepeat {α : Type} (c : α) :
    ∀ {xs ys : List α}, xs.length = ys.length →
      (∀ x, x ∈ xs → x = c) → (∀ y, y ∈ ys → y = c) → xs = ys
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, hLen, hX, hY => by
    have hx := hX x (.head xs)
    have hy := hY y (.head ys)
    rw [hx, hy]
    exact congrArg (c :: ·) (listEqRepeat c (Nat.succ.inj hLen)
      (fun a ha => hX a (.tail x ha)) (fun b hb => hY b (.tail y hb)))

/-- **Intergenerational Minimal-Memory Separation (`earlyRecordBeatsRecentHistoryPrefixSplit`):**
For every recent-window length `W : Nat`, `histA W` and `histB W` produce identical
`(bobTab, last-W-round Bob observations)` summaries, yet `RescuableWith flipMap` holds on
`histA W` and fails on `histB W` (`FiniteLog.PrefixSplit`). Hence no sound Boolean alarm on
`(bobTab, recentBobObs W)` can certify `RescuableWith flipMap`, and no exact certificate exists.
Meanwhile the single early-receipt bit `lastRec0` separates them (`some true` vs `some false`)
and rescues both. -/
theorem earlyRecordBeatsRecentHistoryPrefixSplit (W : Nat) :
    let D : List (Bool × Bool) → Prop := fun hs => hs = histA W ∨ hs = histB W
    PrefixSplit recentBobPrefix D (RescuableWith flipMap) W ∧
    (∀ alarm : ((Bool × Bool) × List BobObs) → Bool,
      SoundAlarm recentBobPrefix D (RescuableWith flipMap) W alarm →
      ∃ b, D b ∧ ¬ RescuableWith flipMap b ∧ alarm (recentBobPrefix W b) = false) ∧
    (¬ ExactPrefixCert recentBobPrefix D (RescuableWith flipMap) W) ∧
    (convRun (histA W)).1.lastRec0 = some true ∧
    (convRun (histB W)).1.lastRec0 = some false ∧
    RescuableWith (rescueFromLastReceipt (convRun (histA W)).1.lastRec0) (histA W) ∧
    RescuableWith (rescueFromLastReceipt (convRun (histB W)).1.lastRec0) (histB W) := by
  intro D
  let sA2 := (convStep (convStep convInit (false, false)).1 (true, false)).1
  let sB2 := (convStep (convStep convInit (true, true)).1 (false, true)).1
  have hRunA := convRunRepeatA sA2
    (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl)
    rfl rfl rfl rfl rfl W
  have hRunB := convRunRepeatB sB2
    (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl)
    rfl rfl rfl rfl rfl W
  have hPrefEq : recentBobPrefix W (histA W) = recentBobPrefix W (histB W) := by
    unfold recentBobPrefix histA histB convRun convRunAux
    have hEqObs : (convRunAux sA2 (repeatPair (false, false) W)).2 =
                  (convRunAux sB2 (repeatPair (false, true) W)).2 :=
      listEqRepeat (false, false, false) (hRunA.2.2.2.2.2.2.1.trans hRunB.2.2.2.2.2.2.1.symm)
        hRunA.2.2.2.2.2.2.2 hRunB.2.2.2.2.2.2.2
    have hDropA : lastN W ((convStep convInit (false, false)).2 ::
        (convStep (convStep convInit (false, false)).1 (true, false)).2 ::
        (convRunAux sA2 (repeatPair (false, false) W)).2) =
        (convRunAux sA2 (repeatPair (false, false) W)).2 := by
      have := lastNDropConst (false, false, false)
        (convStep convInit (false, false)).2
        (convStep (convStep convInit (false, false)).1 (true, false)).2 hRunA.2.2.2.2.2.2.2
      rwa [hRunA.2.2.2.2.2.2.1] at this
    have hDropB : lastN W ((convStep convInit (true, true)).2 ::
        (convStep (convStep convInit (true, true)).1 (false, true)).2 ::
        (convRunAux sB2 (repeatPair (false, true) W)).2) =
        (convRunAux sB2 (repeatPair (false, true) W)).2 := by
      have := lastNDropConst (false, false, false)
        (convStep convInit (true, true)).2
        (convStep (convStep convInit (true, true)).1 (false, true)).2 hRunB.2.2.2.2.2.2.2
      rwa [hRunB.2.2.2.2.2.2.1] at this
    have hA1 : ((convRunAux sA2 (repeatPair (false, false) W)).1.bobTab false,
                (convRunAux sA2 (repeatPair (false, false) W)).1.bobTab true) = (false, false) := hRunA.1
    have hB1 : ((convRunAux sB2 (repeatPair (false, true) W)).1.bobTab false,
                (convRunAux sB2 (repeatPair (false, true) W)).1.bobTab true) = (false, false) := hRunB.1
    have hLhs := hA1.trans hB1.symm
    have hRhs := (hDropA.trans hEqObs).trans hDropB.symm
    exact (congrArg (fun a => (a, _)) hLhs).trans (congrArg (fun b => (_, b)) hRhs)
  have hGoodA : RescuableWith flipMap (histA W) := by
    unfold RescuableWith histA convRun convRunAux
    exact ⟨Bool.noConfusion, hRunA.2.2.2.2.1, hRunA.2.2.2.1⟩
  have hBadB : ¬ RescuableWith flipMap (histB W) := by
    unfold RescuableWith histB convRun convRunAux
    rintro ⟨_, _, h1⟩
    exact Bool.noConfusion (h1.symm.trans hRunB.2.2.2.1)
  have hSplit : PrefixSplit recentBobPrefix D (RescuableWith flipMap) W :=
    ⟨histA W, histB W, .inl rfl, .inr rfl, hPrefEq, hGoodA, hBadB⟩
  have hLastA : (convRun (histA W)).1.lastRec0 = some true := hRunA.2.1
  have hLastB : (convRun (histB W)).1.lastRec0 = some false := hRunB.2.1
  have hResA : RescuableWith (rescueFromLastReceipt (convRun (histA W)).1.lastRec0) (histA W) := by
    unfold RescuableWith
    rw [hLastA]
    unfold histA convRun convRunAux
    exact ⟨Bool.noConfusion, hRunA.2.2.2.2.1, hRunA.2.2.2.1⟩
  have hResB : RescuableWith (rescueFromLastReceipt (convRun (histB W)).1.lastRec0) (histB W) := by
    unfold RescuableWith
    rw [hLastB]
    unfold histB convRun convRunAux
    exact ⟨Bool.noConfusion, hRunB.2.2.1, hRunB.2.2.2.2.2.1⟩
  exact ⟨hSplit, fun alarm hS => splitPassesBad hSplit alarm hS,
         splitRefutesExactCert hSplit, hLastA, hLastB, hResA, hResB⟩

private def ConvInv (s : ConvState) : Prop :=
  (∀ y, s.aliceClosed false y = true →
    s.bobLock (!y) = true ∧ s.bobTab (!y) = false ∧ s.lastRec0 = some (!y)) ∧
  (∀ x, s.bobTab x = true → s.aliceClosed false x = true ∧ s.aliceClosed true x = false) ∧
  (∀ x, s.aliceClosed true x = true → s.bobTab (!x) = true ∧ s.bobLock (!x) = true) ∧
  (s.lastRec0 = none → ∀ x, s.bobTab x = false ∧ s.bobLock x = false ∧
    ∀ c, s.aliceClosed c x = false) ∧
  (∀ r, s.lastRec0 = some r → s.bobTab r = false ∧ s.bobLock r = true)

private theorem convInvInit : ConvInv convInit :=
  ⟨fun _ h => Bool.noConfusion h,
   fun _ h => Bool.noConfusion h,
   fun _ h => Bool.noConfusion h,
   fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩,
   fun _ h => nomatch h⟩

private theorem convStep_closed (s : ConvState) (x y c y' : Bool) :
    (convStep s (x, y)).1.aliceClosed c y' =
      (if c = s.bobTab x ∧ y' = y ∧ (!(s.aliceClosed (s.bobTab x) y) && !(boolEq x y)) = true
       then true else s.aliceClosed c y') := rfl

private theorem convStep_lock (s : ConvState) (x y x' : Bool) :
    (convStep s (x, y)).1.bobLock x' =
      (if (x' = x && !(s.aliceClosed (s.bobTab x) y)) = true then true else s.bobLock x') := rfl

private theorem convStep_tab (s : ConvState) (x y x' : Bool) :
    (convStep s (x, y)).1.bobTab x' =
      (if x' = x then
        if !(s.aliceClosed (s.bobTab x) y) then s.bobTab x
        else if s.bobLock x then s.bobTab x else !(s.bobTab x)
       else s.bobTab x') := by
  unfold convStep; dsimp only

private theorem convStep_last0 (s : ConvState) (x y : Bool) :
    (convStep s (x, y)).1.lastRec0 =
      (if (!(s.aliceClosed (s.bobTab x) y) && (s.bobTab x == false)) = true
       then some x else s.lastRec0) := rfl

private theorem convInvStep {s : ConvState} (hInv : ConvInv s) (xy : Bool × Bool)
    (hNotBoth : ¬ ((convStep s xy).1.aliceClosed false false = true ∧
                   (convStep s xy).1.aliceClosed false true = true)) :
    ConvInv (convStep s xy).1 := by
  cases xy with
  | mk x y =>
    obtain ⟨hA0, hTab1, hA1, hNone, hSome⟩ := hInv
    cases hCode : s.bobTab x with
    | false =>
      cases hCl : s.aliceClosed false y with
      | true =>
        have hC : ∀ c y', (convStep s (x, y)).1.aliceClosed c y' = s.aliceClosed c y' := fun c y' => by
          rw [convStep_closed, hCode, hCl, Bool.not_true, Bool.false_and]
          exact if_neg fun h => Bool.noConfusion h.2.2
        have hL : ∀ x', (convStep s (x, y)).1.bobLock x' = s.bobLock x' := fun x' => by
          rw [convStep_lock, hCode, hCl, Bool.not_true, Bool.and_false]
          exact if_neg Bool.noConfusion
        have hR : (convStep s (x, y)).1.lastRec0 = s.lastRec0 := by
          rw [convStep_last0, hCode, hCl, Bool.not_true, Bool.false_and]
          exact if_neg Bool.noConfusion
        have hT : ∀ x', (convStep s (x, y)).1.bobTab x' =
            (if x' = x then !s.bobLock x else s.bobTab x') := fun x' => by
          rw [convStep_tab, hCode, hCl, Bool.not_true]
          cases decEq x' x with
          | isTrue hE => rw [if_pos hE, if_pos hE]; cases s.bobLock x <;> rfl
          | isFalse hN => rw [if_neg hN, if_neg hN]
        have hXY : s.bobLock x = false → x = y := fun hUnl => by
          cases hX : x <;> cases hY : y
          · rfl
          · have h := (hA0 true (hY ▸ hCl)).1
            change s.bobLock false = true at h
            rw [hX] at hUnl; exact False.elim (Bool.noConfusion (hUnl.symm.trans h))
          · have h := (hA0 false (hY ▸ hCl)).1
            change s.bobLock true = true at h
            rw [hX] at hUnl; exact False.elim (Bool.noConfusion (hUnl.symm.trans h))
          · rfl
        refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun hN0 => ?_, fun r hr => ?_⟩
        · rw [hC] at hz
          obtain ⟨hLk, hTb, hLr⟩ := hA0 z hz
          refine ⟨(hL (!z)).trans hLk, ?_, hR.trans hLr⟩
          rw [hT]
          cases decEq (!z) x with
          | isTrue hE => rw [if_pos hE]; rw [hE] at hLk; rw [hLk]; rfl
          | isFalse hN => rw [if_neg hN]; exact hTb
        · rw [hT] at hz
          cases decEq z x with
          | isTrue hE =>
            rw [if_pos hE] at hz
            cases hLk : s.bobLock x with
            | true => rw [hLk] at hz; exact Bool.noConfusion hz
            | false =>
              have hEqZY : z = y := hE.trans (hXY hLk)
              rw [hEqZY]
              refine ⟨(hC false y).trans hCl, (hC true y).trans ?_⟩
              cases hA1y : s.aliceClosed true y with
              | false => rfl
              | true =>
                have hOpp := (hA1 y hA1y).1
                rw [(hA0 y hCl).2.1] at hOpp
                exact Bool.noConfusion hOpp
          | isFalse hN =>
            rw [if_neg hN] at hz
            obtain ⟨h0, h1⟩ := hTab1 z hz
            exact ⟨(hC false z).trans h0, (hC true z).trans h1⟩
        · rw [hC] at hz
          obtain ⟨hTb, hLk⟩ := hA1 z hz
          refine ⟨?_, (hL (!z)).trans hLk⟩
          rw [hT]
          cases decEq (!z) x with
          | isTrue hE => rw [hE] at hTb; exact False.elim (Bool.noConfusion (hTb.symm.trans hCode))
          | isFalse hN => rw [if_neg hN]; exact hTb
        · rw [hR] at hN0
          exact False.elim (Bool.noConfusion (((hNone hN0 y).2.2 false).symm.trans hCl))
        · rw [hR] at hr
          obtain ⟨hTb, hLk⟩ := hSome r hr
          refine ⟨?_, (hL r).trans hLk⟩
          rw [hT]
          cases decEq r x with
          | isTrue hE => rw [if_pos hE]; rw [hE] at hLk; rw [hLk]; rfl
          | isFalse hN => rw [if_neg hN]; exact hTb
      | false =>
        have hL : ∀ x', (convStep s (x, y)).1.bobLock x' =
            (if x' = x then true else s.bobLock x') := fun x' => by
          rw [convStep_lock, hCode, hCl, Bool.not_false, Bool.and_true]
          cases decEq x' x with
          | isTrue hE => rw [if_pos hE, if_pos (decide_eq_true hE)]
          | isFalse hN => rw [if_neg hN, if_neg (fun h => hN (of_decide_eq_true h))]
        have hR : (convStep s (x, y)).1.lastRec0 = some x := by
          rw [convStep_last0, hCode, hCl, Bool.not_false]; rfl
        have hT : ∀ x', (convStep s (x, y)).1.bobTab x' = s.bobTab x' := fun x' => by
          rw [convStep_tab, hCode, hCl, Bool.not_false]
          cases decEq x' x with
          | isTrue hE => rw [if_pos hE, hE, hCode]; rfl
          | isFalse hN => rw [if_neg hN]
        cases hEqXY : boolEq x y with
        | true =>
          have hXY : x = y := (boolEqTrueIff x y).mp hEqXY
          have hC : ∀ c y', (convStep s (x, y)).1.aliceClosed c y' = s.aliceClosed c y' := fun c y' => by
            rw [convStep_closed, hCode, hCl, hEqXY, Bool.not_true, Bool.and_false]
            exact if_neg fun h => Bool.noConfusion h.2.2
          refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
                  fun hN0 => (by cases (hR.symm.trans hN0)),
                  fun r hr => ?_⟩
          · rw [hC] at hz
            obtain ⟨_, hTb, _⟩ := hA0 z hz
            have hZX : z ≠ x := fun hE => by
              have hZY : z = y := hE.trans hXY
              rw [hZY, hCl] at hz; exact Bool.noConfusion hz
            have hNotZX : Bool.not z = x := by
              cases hX : x <;> cases hZ : z
              · exact False.elim (hZX (hZ.trans hX.symm))
              · rfl
              · rfl
              · exact False.elim (hZX (hZ.trans hX.symm))
            rw [hNotZX] at hTb ⊢
            exact ⟨(hL x).trans (if_pos rfl), (hT x).trans hTb, hR⟩
          · rw [hT] at hz; obtain ⟨h0, h1⟩ := hTab1 z hz
            exact ⟨(hC false z).trans h0, (hC true z).trans h1⟩
          · rw [hC] at hz; obtain ⟨hTb, hLk⟩ := hA1 z hz
            refine ⟨(hT (!z)).trans hTb, ?_⟩
            rw [hL]
            cases decEq (!z) x with
            | isTrue hE => exact if_pos hE
            | isFalse hN => exact (if_neg hN).trans hLk
          · rw [hR] at hr; cases Option.some.inj hr
            exact ⟨(hT x).trans hCode, (hL x).trans (if_pos rfl)⟩
        | false =>
          have hNeXY : x ≠ y := (boolEqFalseIff x y).mp hEqXY
          have hXNotY : x = !y := by cases x <;> cases y <;> first | rfl | exact False.elim (hNeXY rfl)
          have hC : ∀ c y', (convStep s (x, y)).1.aliceClosed c y' =
              (if c = false ∧ y' = y then true else s.aliceClosed c y') := fun c y' => by
            rw [convStep_closed, hCode, hCl, hEqXY, Bool.not_false, Bool.true_and]
            cases decEq c false with
            | isFalse hNc => rw [if_neg (fun h => hNc h.1), if_neg (fun h => hNc h.1)]
            | isTrue hEc =>
              cases decEq y' y with
              | isFalse hNy => rw [if_neg (fun h => hNy h.2.1), if_neg (fun h => hNy h.2)]
              | isTrue hEy => rw [if_pos ⟨hEc, hEy, rfl⟩, if_pos ⟨hEc, hEy⟩]
          have hOtherOpen : s.aliceClosed false (!y) = false := by
            cases hO : s.aliceClosed false (!y) with
            | false => rfl
            | true =>
              exfalso; apply hNotBoth
              cases y with
              | false =>
                exact ⟨(hC false false).trans (if_pos ⟨rfl, rfl⟩),
                       (hC false true).trans ((if_neg (fun h => Bool.noConfusion h.2)).trans hO)⟩
              | true =>
                exact ⟨(hC false false).trans ((if_neg (fun h => Bool.noConfusion h.2)).trans hO),
                       (hC false true).trans (if_pos ⟨rfl, rfl⟩)⟩
          refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
                  fun hN0 => (by cases (hR.symm.trans hN0)),
                  fun r hr => ?_⟩
          · rw [hC] at hz
            cases decEq z y with
            | isTrue hE =>
              rw [hE, ← hXNotY]
              exact ⟨(hL x).trans (if_pos rfl), (hT x).trans hCode, hR⟩
            | isFalse hN =>
              rw [if_neg (fun h => hN h.2)] at hz
              have hNotZ : z = !y := by cases z <;> cases y <;> first | rfl | exact False.elim (hN rfl)
              rw [hNotZ, hOtherOpen] at hz
              exact Bool.noConfusion hz
          · rw [hT] at hz; obtain ⟨h0, h1⟩ := hTab1 z hz
            refine ⟨(hC false z).trans ?_, (hC true z).trans ((if_neg (fun h => Bool.noConfusion h.1)).trans h1)⟩
            cases decEq z y with
            | isTrue hE => exact if_pos ⟨rfl, hE⟩
            | isFalse hN => exact (if_neg (fun h => hN h.2)).trans h0
          · rw [hC, if_neg (fun h => Bool.noConfusion h.1)] at hz
            obtain ⟨hTb, hLk⟩ := hA1 z hz
            refine ⟨(hT (!z)).trans hTb, ?_⟩
            rw [hL]
            cases decEq (!z) x with
            | isTrue hE => exact if_pos hE
            | isFalse hN => exact (if_neg hN).trans hLk
          · rw [hR] at hr; cases Option.some.inj hr
            exact ⟨(hT x).trans hCode, (hL x).trans (if_pos rfl)⟩
    | true =>
      obtain ⟨hCl0x, hOpen1x⟩ := hTab1 x hCode
      have hNotEmpty : s.lastRec0 ≠ none := fun hN0 =>
        Bool.noConfusion ((hNone hN0 x).1.symm.trans hCode)
      have hOpp := hA0 x hCl0x
      have hR : (convStep s (x, y)).1.lastRec0 = s.lastRec0 := by
        rw [convStep_last0, hCode, show (true == false) = false from rfl, Bool.and_false]
        exact if_neg Bool.noConfusion
      cases hCl : s.aliceClosed true y with
      | true =>
        have hNeXY : y ≠ x := fun hE => by rw [hE, hOpen1x] at hCl; exact Bool.noConfusion hCl
        have hYNotX : y = !x := by cases x <;> cases y <;> first | rfl | exact False.elim (hNeXY rfl)
        have hLockX : s.bobLock x = true := by
          have h := (hA1 y hCl).2
          rw [hYNotX, Bool.not_not] at h
          exact h
        have hC : ∀ c y', (convStep s (x, y)).1.aliceClosed c y' = s.aliceClosed c y' := fun c y' => by
          rw [convStep_closed, hCode, hCl, Bool.not_true, Bool.false_and]
          exact if_neg fun h => Bool.noConfusion h.2.2
        have hL : ∀ x', (convStep s (x, y)).1.bobLock x' = s.bobLock x' := fun x' => by
          rw [convStep_lock, hCode, hCl, Bool.not_true, Bool.and_false]
          exact if_neg Bool.noConfusion
        have hT : ∀ x', (convStep s (x, y)).1.bobTab x' = s.bobTab x' := fun x' => by
          rw [convStep_tab, hCode, hCl, Bool.not_true]
          cases decEq x' x with
          | isTrue hE => rw [if_pos hE, hE, hLockX, hCode]; rfl
          | isFalse hN => rw [if_neg hN]
        exact ⟨fun z hz => by
                 rw [hC] at hz; obtain ⟨a, b, c⟩ := hA0 z hz
                 exact ⟨(hL (!z)).trans a, (hT (!z)).trans b, hR.trans c⟩,
               fun z hz => by
                 rw [hT] at hz; obtain ⟨a, b⟩ := hTab1 z hz
                 exact ⟨(hC false z).trans a, (hC true z).trans b⟩,
               fun z hz => by
                 rw [hC] at hz; obtain ⟨a, b⟩ := hA1 z hz
                 exact ⟨(hT (!z)).trans a, (hL (!z)).trans b⟩,
               fun hN0 => False.elim (hNotEmpty (hR.symm.trans hN0)),
               fun r hr => by
                 rw [hR] at hr; obtain ⟨a, b⟩ := hSome r hr
                 exact ⟨(hT r).trans a, (hL r).trans b⟩⟩
      | false =>
        have hL : ∀ x', (convStep s (x, y)).1.bobLock x' =
            (if x' = x then true else s.bobLock x') := fun x' => by
          rw [convStep_lock, hCode, hCl, Bool.not_false, Bool.and_true]
          cases decEq x' x with
          | isTrue hE => rw [if_pos hE, if_pos (decide_eq_true hE)]
          | isFalse hN => rw [if_neg hN, if_neg (fun h => hN (of_decide_eq_true h))]
        have hT : ∀ x', (convStep s (x, y)).1.bobTab x' = s.bobTab x' := fun x' => by
          rw [convStep_tab, hCode, hCl, Bool.not_false]
          cases decEq x' x with
          | isTrue hE => rw [if_pos hE, hE, hCode]; rfl
          | isFalse hN => rw [if_neg hN]
        have hC : ∀ c y', (convStep s (x, y)).1.aliceClosed c y' =
            (if c = true ∧ y' = y ∧ boolEq x y = false then true else s.aliceClosed c y') := fun c y' => by
          rw [convStep_closed, hCode, hCl, Bool.not_false, Bool.true_and]
          cases hEqB : boolEq x y with
          | true =>
            rw [Bool.not_true, if_neg (fun h => Bool.noConfusion h.2.2),
                if_neg (fun h => Bool.noConfusion h.2.2)]
          | false =>
            rw [Bool.not_false]
            cases decEq c true with
            | isFalse hNc => rw [if_neg (fun h => hNc h.1), if_neg (fun h => hNc h.1)]
            | isTrue hEc =>
              cases decEq y' y with
              | isFalse hNy => rw [if_neg (fun h => hNy h.2.1), if_neg (fun h => hNy h.2.1)]
              | isTrue hEy => rw [if_pos ⟨hEc, hEy, rfl⟩, if_pos ⟨hEc, hEy, rfl⟩]
        refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
                fun hN0 => False.elim (hNotEmpty (hR.symm.trans hN0)),
                fun r hr => ?_⟩
        · rw [hC, if_neg (fun h => Bool.noConfusion h.1)] at hz
          obtain ⟨hLk, hTb, hLr⟩ := hA0 z hz
          refine ⟨?_, (hT (!z)).trans hTb, hR.trans hLr⟩
          rw [hL]
          cases decEq (!z) x with
          | isTrue hE => exact if_pos hE
          | isFalse hN => exact (if_neg hN).trans hLk
        · rw [hT] at hz
          obtain ⟨h0, h1⟩ := hTab1 z hz
          refine ⟨(hC false z).trans ((if_neg (fun h => Bool.noConfusion h.1)).trans h0),
                  (hC true z).trans ?_⟩
          rw [if_neg (fun h => by
            have hNe : x ≠ z := h.2.1 ▸ (boolEqFalseIff x y).mp h.2.2
            have hZ : z = !x := by
              cases hX : x <;> cases hZ' : z
              · exact False.elim (hNe (hX.trans hZ'.symm))
              · rfl
              · rfl
              · exact False.elim (hNe (hX.trans hZ'.symm))
            rw [hZ, hOpp.2.1] at hz; exact Bool.noConfusion hz)]
          exact h1
        · rw [hC] at hz
          cases decEq z y with
          | isTrue hEy =>
            cases hEqB : boolEq x y with
            | true =>
              rw [hEqB, if_neg (fun h => Bool.noConfusion h.2.2)] at hz
              obtain ⟨hTb, hLk⟩ := hA1 z hz
              refine ⟨(hT (!z)).trans hTb, ?_⟩
              rw [hL]
              cases decEq (!z) x with
              | isTrue hE => exact if_pos hE
              | isFalse hN => exact (if_neg hN).trans hLk
            | false =>
              have hNe : x ≠ y := (boolEqFalseIff x y).mp hEqB
              have hNotY : Bool.not y = x := by
                cases hX : x <;> cases hY : y
                · exact False.elim (hNe (hX.trans hY.symm))
                · rfl
                · rfl
                · exact False.elim (hNe (hX.trans hY.symm))
              rw [hEy, hNotY]
              exact ⟨(hT x).trans hCode, (hL x).trans (if_pos rfl)⟩
          | isFalse hNy =>
            rw [if_neg (fun h => hNy h.2.1)] at hz
            obtain ⟨hTb, hLk⟩ := hA1 z hz
            refine ⟨(hT (!z)).trans hTb, ?_⟩
            rw [hL]
            cases decEq (!z) x with
            | isTrue hE => exact if_pos hE
            | isFalse hN => exact (if_neg hN).trans hLk
        · rw [hR] at hr
          obtain ⟨hTb, hLk⟩ := hSome r hr
          refine ⟨(hT r).trans hTb, ?_⟩
          rw [hL]
          cases decEq r x with
          | isTrue hE => exact if_pos hE
          | isFalse hN => exact (if_neg hN).trans hLk

private theorem convInvRun {s : ConvState} (hInv : ConvInv s) :
    ∀ hs : List (Bool × Bool),
      let sEnd := (convRunAux s hs).1
      ¬ (sEnd.aliceClosed false false = true ∧ sEnd.aliceClosed false true = true) →
      ConvInv sEnd
  | [], _ => hInv
  | xy :: rest, hNotBoth => by
    have hMono : ∀ (s0 : ConvState) (ts : List (Bool × Bool)) (c y : Bool),
        s0.aliceClosed c y = true → (convRunAux s0 ts).1.aliceClosed c y = true := by
      intro s0 ts c y hCl
      induction ts generalizing s0 with
      | nil => exact hCl
      | cons p ps ih =>
        apply ih
        change (if c = s0.bobTab p.1 ∧ y = p.2 ∧
            (!s0.aliceClosed (s0.bobTab p.1) p.2 && !boolEq p.1 p.2) = true
            then true else s0.aliceClosed c y) = true
        cases decEq c (s0.bobTab p.1) with
        | isFalse hN => rw [if_neg (fun h => hN h.1)]; exact hCl
        | isTrue hEc =>
          cases decEq y p.2 with
          | isFalse hN => rw [if_neg (fun h => hN h.2.1)]; exact hCl
          | isTrue hEy =>
            cases hM : (!s0.aliceClosed (s0.bobTab p.1) p.2 && !boolEq p.1 p.2) with
            | true => exact if_pos ⟨hEc, hEy, rfl⟩
            | false => rw [if_neg (fun h => Bool.noConfusion h.2.2)]; exact hCl
    have hNotBothStep : ¬ ((convStep s xy).1.aliceClosed false false = true ∧
                           (convStep s xy).1.aliceClosed false true = true) :=
      fun ⟨h0, h1⟩ => hNotBoth ⟨hMono _ rest false false h0, hMono _ rest false true h1⟩
    exact convInvRun (convInvStep hInv xy hNotBothStep) rest hNotBoth

/-- **General 1-Bit Rescue Soundness (`lastReceiptRescueAlwaysWorks`):**
For EVERY finite input history `hs : List (Bool × Bool)` from the blank start `convInit`, if
Alice has not closed both `(false, false)` and `(false, true)`, then the 1-bit early-receipt rule
`rescueFromLastReceipt (convRun hs).1.lastRec0` is ALWAYS a valid rescue map. -/
theorem lastReceiptRescueAlwaysWorks (hs : List (Bool × Bool))
    (hNotBoth : ¬ ((convRun hs).1.aliceClosed false false = true ∧
                   (convRun hs).1.aliceClosed false true = true)) :
    RescuableWith (rescueFromLastReceipt (convRun hs).1.lastRec0) hs := by
  obtain ⟨hA0, _, hA1, hNone, hSome⟩ := convInvRun convInvInit hs hNotBoth
  unfold RescuableWith
  cases hLr : (convRun hs).1.lastRec0 with
  | none =>
    have hN := hNone hLr
    exact ⟨Bool.noConfusion, (hN false).2.2 false, (hN true).2.2 true⟩
  | some r =>
    have hTb := (hSome r hLr).1
    have hOpen0 : (convRun hs).1.aliceClosed false r = false := by
      cases h : (convRun hs).1.aliceClosed false r with
      | false => rfl
      | true =>
        have hBad := (hA0 r h).2.2
        have hLr' : (convRunAux convInit hs).1.lastRec0 = some r := hLr
        rw [hLr'] at hBad
        have hEq : r = !r := Option.some.inj hBad
        cases r <;> exact Bool.noConfusion hEq
    have hOpen1 : (convRun hs).1.aliceClosed true (!r) = false := by
      cases h : (convRun hs).1.aliceClosed true (!r) with
      | false => rfl
      | true =>
        have hBad := (hA1 (!r) h).1
        rw [Bool.not_not, hTb] at hBad
        exact Bool.noConfusion hBad
    cases r with
    | false => exact ⟨Bool.noConfusion, hOpen0, hOpen1⟩
    | true => exact ⟨Bool.noConfusion, hOpen1, hOpen0⟩

/-- **Full-History Blindspot (`bobFullHistoryCannotDetectRescuability`):**
Even Bob's COMPLETE observation history cannot determine whether a state is still rescuable:
`[(true, true), (false, true)]` and `[(true, false), (false, true)]` give Bob the exact same
observation trace `[(true, false, true), (false, false, true)]`, yet the first is rescuable
(only `(0, 1)` closed) while the second is unrescuable (both `(0, 0)` and `(0, 1)` closed). -/
theorem bobFullHistoryCannotDetectRescuability :
    let hOk : List (Bool × Bool) := [(true, true), (false, true)]
    let hDead : List (Bool × Bool) := [(true, false), (false, true)]
    let D : List (Bool × Bool) → Prop := fun hs => hs = hOk ∨ hs = hDead
    let CanRescue : List (Bool × Bool) → Prop := fun hs => ∃ m, RescuableWith m hs
    let fullObs : Nat → List (Bool × Bool) → List BobObs := fun _ hs => (convRun hs).2
    PrefixSplit fullObs D CanRescue 2 ∧
    (¬ ExactPrefixCert fullObs D CanRescue 2) := by
  intro hOk hDead D CanRescue fullObs
  have hObsEq : fullObs 2 hOk = fullObs 2 hDead := rfl
  have hYes : CanRescue hOk := ⟨id, Bool.noConfusion, rfl, rfl⟩
  have hNo : ¬ CanRescue hDead := by
    rintro ⟨m, hNe, h0, h1⟩
    cases hm0 : m false <;> cases hm1 : m true
    · exact hNe (hm0.trans hm1.symm)
    · rw [hm0] at h0; exact Bool.noConfusion h0
    · rw [hm1] at h1; exact Bool.noConfusion h1
    · exact hNe (hm0.trans hm1.symm)
  have hSplit : PrefixSplit fullObs D CanRescue 2 :=
    ⟨hOk, hDead, .inl rfl, .inr rfl, hObsEq, hYes, hNo⟩
  exact ⟨hSplit, splitRefutesExactCert hSplit⟩

/-! ## 5. Six-Contract Slow-Ramp All-Round Floor (`COOPERATION-AND-RENEWAL.zh.md` §1) -/

/-- State of the 6-contract enforcement-and-capability system:
* `r`: renewing contracts (`0 ≤ r ≤ 6`),
* `b`: enforcement budget (`0 ≤ b ≤ 6`),
* `v`: shared capability (`0 ≤ v ≤ 12`). -/
structure ContractState where
  r : Nat
  b : Nat
  v : Nat
  deriving DecidableEq

/-- One-round update with quota `k` (old contracts settle before switching takes effect):
* when `s.b < 6` (un-enforced): `b' = min 6 (b + r)`, `v' = min 12 (v + 2*r - 6)`, `r' = r - k`;
* when `6 ≤ s.b` (enforced): `b' = min 6 ((b - 6) + r + 3*(6 - r))`,
  `v' = min 12 (v + 2*r - 6)`, `r' = min 6 (r + k)`. -/
def contractStep (k : Nat) (s : ContractState) : ContractState :=
  let v' := natMin 12 (s.v + 2 * s.r - 6)
  if s.b < 6 then
    { r := s.r - k, b := natMin 6 (s.b + s.r), v := v' }
  else
    { r := natMin 6 (s.r + k), b := natMin 6 ((s.b - 6) + s.r + 3 * (6 - s.r)), v := v' }

/-- Run the 6-contract system under quota schedule `sched : Nat → ContractState → Nat`. -/
def contractRun (sched : Nat → ContractState → Nat) (s₀ : ContractState) : Nat → ContractState
  | 0 => s₀
  | t + 1 =>
    let s := contractRun sched s₀ t
    contractStep (sched t s) s

/-- Slow-ramp quota schedule: `1` contract per round while `s.b < 6`, then all `6` once `6 ≤ s.b`. -/
def slowRampSched (_ : Nat) (s : ContractState) : Nat :=
  if s.b < 6 then 1 else 6

/-- Explicitly disclosed exogenous regulator-quota premise: at every round `t`, at least `1`
contract switches (`1 ≤ sched t s`). -/
def AdmissibleQuota (sched : Nat → ContractState → Nat) : Prop :=
  ∀ t s, 1 ≤ sched t s

private theorem contractStepVMono {v₁ v₂ r₁ r₂ : Nat} (hv : v₁ ≤ v₂) (hr : r₁ ≤ r₂) :
    natMin 12 (v₁ + 2 * r₁ - 6) ≤ natMin 12 (v₂ + 2 * r₂ - 6) :=
  leNatMin (natMinLeLeft 12 _)
    (Nat.le_trans (natMinLeRight 12 _)
      (Nat.sub_le_sub_right (Nat.add_le_add hv (Nat.mul_le_mul_left 2 hr)) 6))

private theorem enforcedBudgetStaysFull {k : Nat} {s : ContractState} (hR : s.r ≤ 6) (hB : 6 ≤ s.b) :
    6 ≤ (contractStep k s).b := by
  unfold contractStep
  rw [iteNeg' (Nat.not_lt_of_ge hB)]
  apply leNatMin (Nat.le_refl 6)
  have hRev : 6 ≤ s.r + 3 * (6 - s.r) := by
    have h1 : 6 - s.r ≤ 3 * (6 - s.r) := Nat.le_mul_of_pos_left _ (by decide : 0 < 3)
    calc 6 = s.r + (6 - s.r) := (addSubOfLe hR).symm
      _ ≤ s.r + 3 * (6 - s.r) := Nat.add_le_add_left h1 _
  calc 6 ≤ s.r + 3 * (6 - s.r) := hRev
    _ ≤ (s.b - 6) + (s.r + 3 * (6 - s.r)) := Nat.le_add_left _ _
    _ = (s.b - 6) + s.r + 3 * (6 - s.r) := (Nat.add_assoc _ _ _).symm

private theorem contractStepKeepsBounds {k : Nat} {s : ContractState} (hR : s.r ≤ 6) :
    (contractStep k s).r ≤ 6 ∧ (contractStep k s).b ≤ 6 ∧ (contractStep k s).v ≤ 12 := by
  unfold contractStep
  match Nat.decLt s.b 6 with
  | isTrue hLt =>
    rw [if_pos hLt]
    exact ⟨Nat.le_trans (Nat.sub_le _ _) hR, natMinLeLeft 6 _, natMinLeLeft 12 _⟩
  | isFalse hGe =>
    rw [if_neg hGe]
    exact ⟨natMinLeLeft 6 _, natMinLeLeft 6 _, natMinLeLeft 12 _⟩

/-- **Six-Contract Slow-Ramp Dominance (`sixContractSlowRampDominates`):**
Under the explicitly disclosed exogenous regulator-quota premise (`∀ t s, 1 ≤ sched t s`),
`slowRampSched` (`k = 1` while `b < 6`, `k = 6` once `6 ≤ b`) dominates EVERY admissible schedule
in renewing contracts `r`, cumulative budget `b`, and shared capability `v` at EVERY round `t`. -/
theorem sixContractSlowRampDominates (s₀ : ContractState) (hR₀ : s₀.r ≤ 6) (hB₀ : s₀.b ≤ 6)
    (sched : Nat → ContractState → Nat) (hAdm : AdmissibleQuota sched) :
    ∀ t : Nat,
      let o := contractRun sched s₀ t
      let s := contractRun slowRampSched s₀ t
      o.r ≤ s.r ∧ o.b ≤ s.b ∧ o.v ≤ s.v ∧
      o.r ≤ 6 ∧ o.b ≤ 6 ∧
      s.r ≤ 6 ∧ s.b ≤ 6 ∧
      (6 ≤ s.b → s.b = 6) ∧
      (∀ t', t' < t → 6 ≤ (contractRun slowRampSched s₀ t').b → s.r = 6) := by
  intro t
  induction t with
  | zero =>
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, hR₀, hB₀, hR₀, hB₀,
           fun hGe => Nat.le_antisymm hB₀ hGe,
           fun _ hLt => False.elim (Nat.not_lt_zero _ hLt)⟩
  | succ t ih =>
    obtain ⟨hRLe, hBLe, hVLe, hOBR, _, hSR, _, _, _⟩ := ih
    let o := contractRun sched s₀ t
    let s := contractRun slowRampSched s₀ t
    let ko := sched t o
    let ks := slowRampSched t s
    have hKo1 : 1 ≤ ko := hAdm t o
    have hVStep : (contractStep ko o).v ≤ (contractStep ks s).v := by
      unfold contractStep
      match Nat.decLt o.b 6, Nat.decLt s.b 6 with
      | isTrue h1, isTrue h2 => rw [if_pos h1, if_pos h2]; exact contractStepVMono hVLe hRLe
      | isTrue h1, isFalse h2 => rw [if_pos h1, if_neg h2]; exact contractStepVMono hVLe hRLe
      | isFalse h1, isTrue h2 => rw [if_neg h1, if_pos h2]; exact contractStepVMono hVLe hRLe
      | isFalse h1, isFalse h2 => rw [if_neg h1, if_neg h2]; exact contractStepVMono hVLe hRLe
    have hOBounds := contractStepKeepsBounds (k := ko) hOBR
    have hSBounds := contractStepKeepsBounds (k := ks) hSR
    have hNextBFull : 6 ≤ (contractStep ks s).b → (contractStep ks s).b = 6 :=
      fun hGe => Nat.le_antisymm hSBounds.2.1 hGe
    cases Nat.lt_or_ge s.b 6 with
    | inl hSLt =>
      have hOLt : o.b < 6 := Nat.lt_of_le_of_lt hBLe hSLt
      have hKs1 : ks = 1 := itePos' hSLt
      have hRNext : (contractStep ko o).r ≤ (contractStep ks s).r := by
        unfold contractStep
        rw [itePos' hOLt, itePos' hSLt, hKs1]
        exact Nat.le_trans (subAntitone o.r hKo1) (Nat.sub_le_sub_right hRLe 1)
      have hBNext : (contractStep ko o).b ≤ (contractStep ks s).b := by
        unfold contractStep
        rw [itePos' hOLt, itePos' hSLt]
        exact leNatMin (natMinLeLeft 6 _)
          (Nat.le_trans (natMinLeRight 6 _) (Nat.add_le_add hBLe hRLe))
      have hSAct : ∀ t', t' < t + 1 → 6 ≤ (contractRun slowRampSched s₀ t').b →
          (contractStep ks s).r = 6 := by
        intro t' hLt hGe
        -- If slow had already activated at `t' < t + 1`, then `s.b = 6` by persistence, contradicting `s.b < 6`!
        have hPersist : ∀ u, t' ≤ u → 6 ≤ (contractRun slowRampSched s₀ u).b ∧
            (contractRun slowRampSched s₀ u).r ≤ 6 := by
          intro u hu
          induction hu with
          | refl => exact ⟨hGe, by
            have aux : ∀ m, (contractRun slowRampSched s₀ m).r ≤ 6 ∧
                            (contractRun slowRampSched s₀ m).b ≤ 6 := by
              intro m
              induction m with
              | zero => exact ⟨hR₀, hB₀⟩
              | succ m ihm =>
                exact (contractStepKeepsBounds ihm.1).elim fun a b => ⟨a, b.1⟩
            exact (aux t').1⟩
          | @step m _ ihm =>
            refine ⟨enforcedBudgetStaysFull ihm.2 ihm.1, ?_⟩
            exact (contractStepKeepsBounds ihm.2).1
        have hAtT := (hPersist t (Nat.le_of_lt_succ hLt)).1
        exact False.elim (Nat.not_lt_of_ge hAtT hSLt)
      exact ⟨hRNext, hBNext, hVStep, hOBounds.1, hOBounds.2.1, hSBounds.1, hSBounds.2.1,
             hNextBFull, hSAct⟩
    | inr hSGe =>
      have hKs6 : ks = 6 := iteNeg' (Nat.not_lt_of_ge hSGe)
      have hSRNext6 : (contractStep ks s).r = 6 := by
        unfold contractStep
        rw [iteNeg' (Nat.not_lt_of_ge hSGe), hKs6]
        exact natMinEqLeft (Nat.le_add_left 6 s.r)
      have hSBNext6 : (contractStep ks s).b = 6 :=
        Nat.le_antisymm hSBounds.2.1 (enforcedBudgetStaysFull hSR hSGe)
      exact ⟨hSRNext6.symm ▸ hOBounds.1, hSBNext6.symm ▸ hOBounds.2.1, hVStep,
             hOBounds.1, hOBounds.2.1, hSBounds.1, hSBounds.2.1, hNextBFull,
             fun _ _ _ => hSRNext6⟩

private theorem slowSixTwelve : ∀ t : Nat,
    contractRun slowRampSched { r := 6, b := 6, v := 12 } t = { r := 6, b := 6, v := 12 }
  | 0 => rfl
  | t + 1 => by rw [contractRun, slowSixTwelve t]; rfl

private theorem slowSixSix : ∀ t : Nat,
    6 ≤ (contractRun slowRampSched { r := 6, b := 6, v := 6 } t).v
  | 0 => Nat.le_refl 6
  | 1 => by decide
  | t + 2 => by
    have h1 : contractRun slowRampSched { r := 6, b := 6, v := 6 } 1 = { r := 6, b := 6, v := 12 } := rfl
    have hShift : ∀ k, contractRun slowRampSched { r := 6, b := 6, v := 6 } (k + 1) =
        contractRun slowRampSched { r := 6, b := 6, v := 12 } k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => change contractStep (slowRampSched (k + 1) _) _ = contractStep (slowRampSched k _) _; rw [ih]; rfl
    rw [hShift (t + 1), slowSixTwelve (t + 1)]
    decide

private theorem slowSixTen : ∀ t : Nat,
    10 ≤ (contractRun slowRampSched { r := 6, b := 6, v := 10 } t).v
  | 0 => Nat.le_refl 10
  | t + 1 => by
    have hShift : ∀ k, contractRun slowRampSched { r := 6, b := 6, v := 10 } (k + 1) =
        contractRun slowRampSched { r := 6, b := 6, v := 12 } k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => change contractStep (slowRampSched (k + 1) _) _ = contractStep (slowRampSched k _) _; rw [ih]; rfl
    rw [hShift t, slowSixTwelve t]
    decide

private theorem contractRunShift (sched : Nat → ContractState → Nat) (s₀ : ContractState)
    (hStat : ∀ t s, sched (t + 1) s = sched t s) (k : Nat) :
    ∀ t : Nat, contractRun sched s₀ (t + k) =
      contractRun sched (contractRun sched s₀ k) t
  | 0 => by rw [Nat.zero_add]; rfl
  | t + 1 => by
    have hIdx : t + 1 + k = (t + k) + 1 := by
      rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
    rw [hIdx]
    change contractStep (sched (t + k) (contractRun sched s₀ (t + k)))
        (contractRun sched s₀ (t + k)) =
      contractStep (sched t (contractRun sched (contractRun sched s₀ k) t))
        (contractRun sched (contractRun sched s₀ k) t)
    have hS : ∀ m, sched (t + m) (contractRun sched s₀ (t + k)) =
        sched t (contractRun sched s₀ (t + k)) := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm => exact (hStat (t + m) _).trans ihm
    rw [hS k, contractRunShift sched s₀ hStat k t]

/-- **Exact Six-Contract All-Round Capability Floors (`sixContractExactFloors`):**
From `r₀ = 3, v₀ = 12` under `slowRampSched`, the exact all-round minimum shared capability is:
* `B₀ = 0` → floor `0` (attained at round `4`, then recovers to `12`);
* `B₀ = 1` or `2` → floor `6` (attained at round `3`, then recovers to `12`);
* `B₀ = 3, 4,` or `5` → floor `10` (attained at round `2`, then recovers to `12`);
* `B₀ = 6` → floor `12` (at every round). -/
theorem sixContractExactFloors :
    let init := fun b₀ : Nat => ({ r := 3, b := b₀, v := 12 } : ContractState)
    ((∀ t, 0 ≤ (contractRun slowRampSched (init 0) t).v) ∧
      (contractRun slowRampSched (init 0) 4).v = 0 ∧
      (contractRun slowRampSched (init 0) 6).v = 12) ∧
    (∀ b₀, (b₀ = 1 ∨ b₀ = 2) →
      (∀ t, 6 ≤ (contractRun slowRampSched (init b₀) t).v) ∧
      (contractRun slowRampSched (init b₀) 3).v = 6) ∧
    (∀ b₀, (b₀ = 3 ∨ b₀ = 4 ∨ b₀ = 5) →
      (∀ t, 10 ≤ (contractRun slowRampSched (init b₀) t).v) ∧
      (contractRun slowRampSched (init b₀) 2).v = 10) ∧
    (∀ t, (contractRun slowRampSched (init 6) t).v = 12) := by
  intro init
  refine ⟨⟨fun _ => Nat.zero_le _, by decide, by decide⟩, ?_, ?_, ?_⟩
  · rintro b₀ (rfl | rfl)
    · refine ⟨fun t => ?_, by decide⟩
      match t with
      | 0 => decide | 1 => decide | 2 => decide
      | k + 3 =>
        rw [contractRunShift slowRampSched (init 1) (fun _ _ => rfl) 3 k]
        exact slowSixSix k
    · refine ⟨fun t => ?_, by decide⟩
      match t with
      | 0 => decide | 1 => decide | 2 => decide
      | k + 3 =>
        rw [contractRunShift slowRampSched (init 2) (fun _ _ => rfl) 3 k]
        exact slowSixSix k
  · rintro b₀ (rfl | rfl | rfl)
    · refine ⟨fun t => ?_, by decide⟩
      match t with
      | 0 => decide | 1 => decide
      | k + 2 =>
        rw [contractRunShift slowRampSched (init 3) (fun _ _ => rfl) 2 k]
        exact slowSixTen k
    · refine ⟨fun t => ?_, by decide⟩
      match t with
      | 0 => decide | 1 => decide
      | k + 2 =>
        rw [contractRunShift slowRampSched (init 4) (fun _ _ => rfl) 2 k]
        exact slowSixTen k
    · refine ⟨fun t => ?_, by decide⟩
      match t with
      | 0 => decide | 1 => decide
      | k + 2 =>
        rw [contractRunShift slowRampSched (init 5) (fun _ _ => rfl) 2 k]
        exact slowSixTen k
  · intro t
    match t with
    | 0 => decide
    | k + 1 =>
      rw [contractRunShift slowRampSched (init 6) (fun _ _ => rfl) 1 k]
      change (contractRun slowRampSched { r := 6, b := 6, v := 12 } k).v = 12
      rw [slowSixTwelve k]

/-- Concrete strict-dominance witnesses for faster ramps (`k ≥ 2`):
1. `B₀ = 1` with `k = 2` at round 0 caps funding at `5 < 6` and collapses permanently to `r = 0, v = 0`;
2. `B₀ = 0` with `k₀ = 1, k₁ = 2` caps funding at `5 < 6` and collapses permanently to `r = 0, v = 0`;
3. `B₀ = 3` with `k = 2` at round 0 drops capability to `8 < 10`. -/
theorem fasterRampStrictlyDominated :
    let init := fun b₀ : Nat => ({ r := 3, b := b₀, v := 12 } : ContractState)
    let schedFast0 : Nat → ContractState → Nat := fun t s => if t = 0 ∧ s.b < 6 then 2 else slowRampSched t s
    let schedFast1 : Nat → ContractState → Nat := fun t s => if t = 1 ∧ s.b < 6 then 2 else slowRampSched t s
    (contractRun schedFast0 (init 1) 4 = { r := 0, b := 5, v := 0 } ∧
      (∀ t, 4 ≤ t → contractRun schedFast0 (init 1) t = { r := 0, b := 5, v := 0 })) ∧
    (contractRun schedFast1 (init 0) 4 = { r := 0, b := 5, v := 0 } ∧
      (∀ t, 4 ≤ t → contractRun schedFast1 (init 0) t = { r := 0, b := 5, v := 0 })) ∧
    (contractRun schedFast0 (init 3) 2).v = 8 := by
  intro init schedFast0 schedFast1
  have hFix0 : ∀ k, contractRun schedFast0 (init 1) (k + 4) = { r := 0, b := 5, v := 0 } := by
    intro k; induction k with
    | zero => decide
    | succ k ih => rw [contractRun, ih]; rfl
  have hFix1 : ∀ k, contractRun schedFast1 (init 0) (k + 4) = { r := 0, b := 5, v := 0 } := by
    intro k; induction k with
    | zero => decide
    | succ k ih => rw [contractRun, ih]; rfl
  refine ⟨⟨by decide, fun t ht => by
            obtain ⟨k, rfl⟩ := leDest ht; rw [Nat.add_comm]; exact hFix0 k⟩,
          ⟨by decide, fun t ht => by
            obtain ⟨k, rfl⟩ := leDest ht; rw [Nat.add_comm]; exact hFix1 k⟩,
          by decide⟩

/-- Explicit premise-disclosing counterexample: if the exogenous regulator is allowed to **pause**
switching (`k = 0`) while `b < 6`, even `B₀ = 0` collects `3 + 3 = 6` and keeps `v = 12` forever. -/
theorem zeroQuotaPausesAndPreservesTwelve :
    let pauseSched : Nat → ContractState → Nat := fun _ s => if s.b < 6 then 0 else 6
    ∀ t : Nat, (contractRun pauseSched { r := 3, b := 0, v := 12 } t).v = 12 := by
  intro pauseSched t
  match t with
  | 0 => decide | 1 => decide | 2 => decide
  | k + 3 =>
    rw [contractRunShift pauseSched { r := 3, b := 0, v := 12 } (fun _ _ => rfl) 3 k]
    change (contractRun pauseSched { r := 6, b := 6, v := 12 } k).v = 12
    have hEq : ∀ j, contractRun pauseSched { r := 6, b := 6, v := 12 } j =
        { r := 6, b := 6, v := 12 } := by
      intro j; induction j with
      | zero => rfl
      | succ j ihj => rw [contractRun, ihj]; rfl
    rw [hEq k]

/-! ## 6. Dumb-Baseline Dual Checks & Parameter Independence (`独 ⊭`) -/

/-- Dumb-baseline dual check for `cap = 10, b = 5, g = 4, s₀ = 10`: the fixed constant-quota
policy `pFixed` (`harvest := 4`) leaves escapement `10 - 4 = 6` satisfying
`5 ≤ 10 - 4 ∧ 10 - 4 ≤ 10 - 4` and keeps `stockAt pFixed k = 10` for all `k : Nat`.
(Comparison to `MultiSeasonRegen.Planning.rollingKeepsBrood` is external to this theorem type.) -/
theorem dumbFixedQuotaMatchesForesight :
    let pFixed : FisheryParams :=
      { initStock := 10, regenCap := 10, broodMin := 5, regenGain := 4, harvest := 4, floor := 5 }
    (5 ≤ 10 - 4 ∧ 10 - 4 ≤ 10 - 4) ∧
    (∀ k : Nat, stockAt pFixed k = 10) := by
  refine ⟨⟨by decide, by decide⟩, fun k => ?_⟩
  induction k with
  | zero => rfl
  | succ k ih => change stepStock _ _ = 10; rw [ih]; rfl

/-- Ecological stock-transition law taking only aggregate total catch (`cA + cB`). -/
def ecoNextStock (s totalCatch : Nat) : Nat :=
  grow 10 5 4 (s - totalCatch)

/-- Two round-1 distributional choices sharing identical aggregate catch `5`:
`false ↦ (3, 2)` (uncompensated), `true ↦ (5, 0)` (consent-shifted). -/
def roundOneSplit : Bool → Nat × Nat
  | false => (3, 2)
  | true => (5, 0)

/-- **Parameter Independence (`ecologyIndependentOfDistribution`, `独 ⊭`):**
The ecological law `fun s v => ecoNextStock s ((roundOneSplit v).1 + (roundOneSplit v).2) = 9`
satisfies `Boundaries.ParamIndep` over the distributional choice `v : Bool`, while the incumbent's
consent predicate `ConsentHolds v` holds at `true` (`(5, 0)`) and fails at `false` (`(3, 2)`).
Hence by `ParamIndep.cannotEntail` and `paramIndepRefutesClosedCert`, ecological transition alone
cannot derive who receives round-1 catch or whether the incumbent consents. -/
theorem ecologyIndependentOfDistribution :
    let ecoLaw : Nat → Bool → Prop :=
      fun s v => ecoNextStock s ((roundOneSplit v).1 + (roundOneSplit v).2) = 9
    let ConsentHolds : Bool → Prop :=
      fun v => 4 * 10 < scaledSwitchPayoff 11 15 2 (roundOneSplit v).1 ∧
               0 < scaledSwitchPayoff 11 15 2 (roundOneSplit v).2
    ParamIndep ecoLaw ∧
    ecoLaw 10 true ∧
    ConsentHolds true ∧
    ¬ ConsentHolds false ∧
    (¬ ∀ s v, ecoLaw s v → ConsentHolds v) ∧
    (¬ ((∀ p : Nat × Bool, ConsentHolds p.2 → ecoLaw p.1 p.2) ∧
        (∀ p : Nat × Bool, ecoLaw p.1 p.2 → ConsentHolds p.2))) := by
  intro ecoLaw ConsentHolds
  have hInd : ParamIndep ecoLaw := fun s v v' h => by
    have hEq : (roundOneSplit v).1 + (roundOneSplit v).2 =
               (roundOneSplit v').1 + (roundOneSplit v').2 := by
      cases v <;> cases v' <;> rfl
    dsimp only [ecoLaw] at h ⊢
    rwa [← hEq]
  have hHolds : ecoLaw 10 true := rfl
  have hYes : ConsentHolds true := ⟨by decide, by decide⟩
  have hNo : ¬ ConsentHolds false := fun ⟨hA, _⟩ =>
    Nat.not_lt_of_ge (by decide : scaledSwitchPayoff 11 15 2 3 ≤ 4 * 10) hA
  exact ⟨hInd, hHolds, hYes, hNo,
         hInd.cannotEntail hHolds hNo,
         (paramIndepRefutesClosedCert (d := 10) hInd hYes hNo).2.2⟩

end Dao.Alignment.Theory.SharedHorizonsAndConsent
