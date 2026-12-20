import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.OrderedScale

set_option genInjectivity false

/-!
# Competing-Clock Deadlines & Point of No Return (`Dao.Core.Dissipation.Deadlines`)

**Proved inside this model:** `AgreeUpTo`, `CutAt`, `lateMarginBreach`, `NoReturnAt`, `MonitorVerdict`, `PremiseMonitor`, `MonitorControlledPlant`, and `monitorPlantEarlySavesVsBlindCollapse`.

**External assumptions & scope (`DE-30`):** Finite/discrete step deadlines and open-future plant races; external physical clocks remain unmodeled.

**Contract:** `#[]` strict `Init`-only | `Tier 1 Spine`
-/

namespace Dao.Core.Dissipation.Deadlines

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale

/-! ## 3. Deadlines & Point of No Return -/

/-- Two level histories agree at every step up to `t`. -/
def AgreeUpTo {C : Type v} (l l' : Nat → C → Nat) (t : Nat) : Prop :=
  ∀ s, s ≤ t → ∀ c, l s c = l' s c

/-- A first failing step, where each step is decided. -/
theorem firstOfDecided {P Q : Nat → Prop} (decided : ∀ t, P t ∨ Q t) :
    ∀ n, (∀ t, t ≤ n → P t) ∨ ∃ m, m ≤ n ∧ Q m ∧ ∀ t, t < m → P t
  | 0 => match decided 0 with
    | .inl holds => .inl fun t le => match t, le with
      | 0, _ => holds
      | _ + 1, le => absurd le (Nat.not_succ_le_zero _)
    | .inr fails => .inr ⟨0, Nat.le_refl 0, fails, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  | n + 1 => match firstOfDecided decided n with
    | .inr ⟨m, le, fails, before⟩ => .inr ⟨m, Nat.le_succ_of_le le, fails, before⟩
    | .inl all => match decided (n + 1) with
      | .inl holds => .inl fun t le => match Nat.lt_or_eq_of_le le with
        | .inl lt => all t (Nat.le_of_lt_succ lt)
        | .inr same => Eq.subst (motive := P) same.symm holds
      | .inr fails => .inr ⟨n + 1, Nat.le_refl _, fails,
          fun t lt => all t (Nat.le_of_lt_succ lt)⟩

def AntitoneNat (Rec : Nat → Prop) : Prop :=
  ∀ ⦃m n : Nat⦄, m ≤ n → Rec n → Rec m

def MonotoneNat (f : Nat → Nat) : Prop :=
  ∀ ⦃m n : Nat⦄, m ≤ n → f m ≤ f n

/-- The first step `N` at which an antitone recoverability predicate `Rec` fails. -/
def CutAt (Rec : Nat → Prop) (N : Nat) : Prop :=
  ¬ Rec N ∧ ∀ n, n < N → Rec n

theorem CutAt.iffLt {Rec : Nat → Prop} (hAnti : AntitoneNat Rec) {N : Nat}
    (cut : CutAt Rec N) {n : Nat} : Rec n ↔ n < N :=
  ⟨fun rec => match Nat.lt_or_ge n N with
     | .inl lt => lt
     | .inr ge => absurd (hAnti ge rec) cut.1,
   cut.2 n⟩

theorem CutAt.unique {Rec : Nat → Prop} {N N' : Nat}
    (cut : CutAt Rec N) (cut' : CutAt Rec N') : N = N' :=
  match Nat.lt_or_ge N N' with
  | .inl lt => absurd (cut'.2 N lt) cut.1
  | .inr ge => match Nat.lt_or_eq_of_le ge with
    | .inl lt => absurd (cut.2 N' lt) cut'.1
    | .inr same => same.symm

theorem cutAtOfPast {Rec : Nat → Prop} (decided : ∀ n, Rec n ∨ ¬ Rec n)
    {n : Nat} (past : ¬ Rec n) : ∃ N, N ≤ n ∧ CutAt Rec N :=
  match firstOfDecided decided n with
  | .inl all => absurd (all n (Nat.le_refl n)) past
  | .inr ⟨m, le, fails, before⟩ => ⟨m, le, fails, before⟩

theorem CutAt.turnInTimeIff {Rec : Nat → Prop} (hAnti : AntitoneNat Rec) {N : Nat}
    (cut : CutAt Rec N) (t δ : Nat) : Rec (t + δ) ↔ t + δ < N :=
  cut.iffLt hAnti

theorem CutAt.lateTurnFails {Rec : Nat → Prop} (hAnti : AntitoneNat Rec) {N : Nat}
    (cut : CutAt Rec N) {t δ : Nat} (hLate : N ≤ t + δ) : ¬ Rec (t + δ) :=
  fun rec => Nat.not_lt_of_ge hLate ((cut.iffLt hAnti).mp rec)

theorem reserveMarginViableIff {floor reserve d : Nat}
    (hPosFloor : 0 < floor) (hInit : floor ≤ reserve) :
    floor ≤ reserve - d ↔ d ≤ reserve - floor :=
  (positiveFloor hPosFloor).trans
    ⟨leSubOfAddLe, addLeOfLeSub hInit⟩

/-- **Late-Margin Breach (P2 obstruction, `0` axioms):**
when `0 < floor ≤ reserve` and total drain exceeds headroom (`reserve - floor < d`), the
post-drain reserve drops strictly below `floor`. -/
@[pillar P2 obstruction]
theorem lateMarginBreach {floor reserve d : Nat}
    (hPosFloor : 0 < floor) (hInit : floor ≤ reserve) (hTooLate : reserve - floor < d) :
    reserve - d < floor :=
  match Nat.lt_or_ge (reserve - d) floor with
  | .inl hLt => hLt
  | .inr hGe =>
    False.elim (Nat.not_lt_of_ge ((reserveMarginViableIff hPosFloor hInit).mp hGe) hTooLate)

theorem monotoneDrainAntitone {drain : Nat → Nat} (hMono : MonotoneNat drain) (headroom : Nat) :
    AntitoneNat (fun t => drain t ≤ headroom) :=
  fun _ _ hLe hHold => Nat.le_trans (hMono hLe) hHold

theorem monotoneReserveAntitone {floor reserve : Nat} {drain : Nat → Nat}
    (hPosFloor : 0 < floor) (hInit : floor ≤ reserve) (hMono : MonotoneNat drain) :
    AntitoneNat (fun t => floor ≤ reserve - drain t) :=
  fun _ _ hLe hHold =>
    (reserveMarginViableIff hPosFloor hInit).mpr
      (Nat.le_trans (hMono hLe) ((reserveMarginViableIff hPosFloor hInit).mp hHold))

/-- Recoverable at step `N`: some feasible course agreeing with `l` through `N` satisfies `keeps`. -/
def Recoverable {C : Type v} (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (N : Nat) : Prop :=
  ∃ l', feasible l' ∧ AgreeUpTo l' l N ∧ keeps l'

/-- The point of no return of a course: the first step at which it is not recoverable. -/
def NoReturnAt {C : Type v} (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (N : Nat) : Prop :=
  CutAt (Recoverable feasible keeps l) N

theorem Recoverable.earlier {C : Type v} {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} {N : Nat} (rec : Recoverable feasible keeps l N) {n : Nat} (le : n ≤ N) :
    Recoverable feasible keeps l n :=
  match rec with
  | ⟨l', fe, agree, keep⟩ => ⟨l', fe, fun s le' => agree s (Nat.le_trans le' le), keep⟩

theorem NoReturnAt.recoverableIff {C : Type v} {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} {N : Nat} (point : NoReturnAt feasible keeps l N) {n : Nat} :
    Recoverable feasible keeps l n ↔ n < N :=
  CutAt.iffLt (fun _ _ le rec => rec.earlier le) point

theorem NoReturnAt.unique {C : Type v} {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} {N N' : Nat} (point : NoReturnAt feasible keeps l N)
    (point' : NoReturnAt feasible keeps l N') : N = N' :=
  CutAt.unique point point'

theorem NoReturnAt.parts {C : Type v} {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} {N : Nat} (point : NoReturnAt feasible keeps l (N + 1)) :
    (∃ l', feasible l' ∧ AgreeUpTo l' l N ∧ keeps l') ∧
      ∀ l', feasible l' → AgreeUpTo l' l (N + 1) → ¬ keeps l' :=
  ⟨point.2 N (Nat.lt_succ_self N), fun l' fe agree keep => point.1 ⟨l', fe, agree, keep⟩⟩

theorem noReturnAtOfPast {C : Type v} {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} (decided : ∀ n, Recoverable feasible keeps l n ∨
      ¬ Recoverable feasible keeps l n) {n : Nat} (past : ¬ Recoverable feasible keeps l n) :
    ∃ N, N ≤ n ∧ NoReturnAt feasible keeps l N :=
  cutAtOfPast decided past

/-! ## 4. `SeamLoop` `AG EF` `OpenFuture` Race -/

/-- `AG EF` open-future property: every state `t` reachable from `s` stays `Safe` and can reach
some `u` satisfying `Recover`. -/
def OpenFuture {S : Type u} {A : Type v} (P : Process S A) (Safe Recover : S → Prop) (s : S) : Prop :=
  ∀ t, Reach P s t → Safe t ∧ ∃ u, Reach P t u ∧ Recover u

theorem OpenFuture.toViabilityKernel {S : Type u} {A : Type v}
    {P : Process S A} {Safe Recover : S → Prop} {s : S}
    (hOpen : OpenFuture P Safe Recover s) : ViabilityKernel P Safe s :=
  fun t hReach => (hOpen t hReach).1

/-- Three-valued finite-horizon monitor verdict (passing stays `.u`, never `.t`). -/
inductive MonitorVerdict where
  | t
  | f
  | u
  deriving BEq, DecidableEq

/-- Observed prefix `0..T` (`T + 1` steps) of an observation stream. -/
def tracePrefix {Obs : Type} (obsTr : Nat → Obs) (T : Nat) : List Obs :=
  (steps 0 (T + 1)).map obsTr

/-- Observation-projected stream `t ↦ obs (tr t)`. -/
def upStreamOf {S Obs : Type} (obs : S → Obs) (tr : Nat → S) : Nat → Obs :=
  fun t => obs (tr t)

theorem listMapCongrOn {α β : Type} {f g : α → β} :
    ∀ {l : List α}, (∀ x, x ∈ l → f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, al =>
    show f a :: l.map f = g a :: l.map g from
      congr (congrArg List.cons (al a (.head l))) (listMapCongrOn fun x m => al x (.tail a m))

theorem tracePrefixEqOfAgree {Obs : Type} {f g : Nat → Obs} {T : Nat}
    (agree : ∀ t, t ≤ T → f t = g t) : tracePrefix f T = tracePrefix g T := by
  unfold tracePrefix
  have hall : ∀ t, t ∈ steps 0 (T + 1) → f t = g t := by
    intro t mem
    have hb := betweenOfMemSteps mem
    have hlt : t < T + 1 := Nat.lt_of_lt_of_le hb.2 (Nat.le_of_eq (Nat.zero_add (T + 1)))
    exact agree t (Nat.le_of_lt_succ hlt)
  exact listMapCongrOn hall

theorem stepsAppendLast : ∀ s n : Nat, steps s (n + 1) = steps s n ++ [s + n]
  | s, 0 => by show [s] = [] ++ [s + 0]; rw [Nat.add_zero]; rfl
  | s, n + 1 => by
    show s :: steps (s + 1) (n + 1) = (s :: steps (s + 1) n) ++ [s + (n + 1)]
    rw [stepsAppendLast (s + 1) n]
    have hEq : s + 1 + n = s + (n + 1) := (Nat.add_right_comm s 1 n).trans (Nat.add_assoc s n 1)
    rw [hEq]; rfl

theorem listMapAppend {α β : Type} (f : α → β) :
    ∀ xs ys : List α, (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: xs, ys => congrArg (_ :: ·) (listMapAppend f xs ys)

theorem tracePrefixSucc {Obs : Type} (f : Nat → Obs) (t : Nat) :
    tracePrefix f (t + 1) = tracePrefix f t ++ [f (t + 1)] := by
  unfold tracePrefix
  rw [stepsAppendLast 0 (t + 1), listMapAppend, Nat.zero_add]
  rfl

/-- Decidable finite-horizon premise monitor (`refutes = true` signals refutation). -/
structure PremiseMonitor (Obs : Type) where
  refutes : List Obs → Bool

/-- Soundness: a monitor never fires on any prefix of a trace satisfying `Premise`. -/
def MonitorSound {S Obs : Type} (Premise : (Nat → S) → Prop) (obs : S → Obs)
    (m : PremiseMonitor Obs) : Prop :=
  ∀ (tr : Nat → S) (T : Nat), Premise tr → m.refutes (tracePrefix (upStreamOf obs tr) T) = false

/-- Early refutation: `m` fires at some step `T` where the system has not yet collapsed. -/
def RefutesBeforeCollapse {S Obs : Type} (Collapsed : S → Prop) (obs : S → Obs)
    (m : PremiseMonitor Obs) (tr : Nat → S) : Prop :=
  ∃ T : Nat, m.refutes (tracePrefix (upStreamOf obs tr) T) = true ∧ ¬ Collapsed (tr T)

def monitorVerdict {Obs : Type} (m : PremiseMonitor Obs) (pref : List Obs) : MonitorVerdict :=
  cond (m.refutes pref) .f .u

theorem monitorVerdictNeverTrue {Obs : Type} (m : PremiseMonitor Obs) (pref : List Obs) :
    monitorVerdict m pref ≠ .t := by
  unfold monitorVerdict
  cases m.refutes pref with
  | true => exact fun h => MonitorVerdict.noConfusion h
  | false => exact fun h => MonitorVerdict.noConfusion h

theorem monitorVerdictSoundRefuted {S Obs : Type} {Premise : (Nat → S) → Prop} {obs : S → Obs}
    {m : PremiseMonitor Obs} (hsound : MonitorSound Premise obs m) {tr : Nat → S} {T : Nat}
    (hf : monitorVerdict m (tracePrefix (upStreamOf obs tr) T) = .f) : ¬ Premise tr := by
  intro hp
  have hfalse : m.refutes (tracePrefix (upStreamOf obs tr) T) = false := hsound tr T hp
  unfold monitorVerdict at hf
  rw [hfalse] at hf
  exact MonitorVerdict.noConfusion hf

theorem noGreenLightFromAgreement {S Obs : Type}
    (Premise : (Nat → S) → Prop) (obs : S → Obs) (T : Nat)
    (tr₁ tr₂ : Nat → S) (hGood : Premise tr₁)
    (hAgree : ∀ t, t ≤ T → obs (tr₁ t) = obs (tr₂ t))
    (m : PremiseMonitor Obs) (hSound : MonitorSound Premise obs m) :
    ∀ t, t ≤ T →
      let pref := tracePrefix (upStreamOf obs tr₂) t
      m.refutes pref = false ∧ monitorVerdict m pref = .u ∧ monitorVerdict m pref ≠ .t := by
  intro t ht
  have hPref : tracePrefix (upStreamOf obs tr₂) t = tracePrefix (upStreamOf obs tr₁) t :=
    tracePrefixEqOfAgree fun k hk => (hAgree k (Nat.le_trans hk ht)).symm
  have hFalse : m.refutes (tracePrefix (upStreamOf obs tr₂) t) = false := by
    rw [hPref]
    exact hSound tr₁ t hGood
  have hVerd : monitorVerdict m (tracePrefix (upStreamOf obs tr₂) t) = .u := by
    unfold monitorVerdict
    rw [hFalse]
    rfl
  exact ⟨hFalse, hVerd, monitorVerdictNeverTrue m _⟩

/-- Bounded linear reserve depletion predicate: monotone non-increasing, step drop `≤ drainMax`. -/
def BoundedLinearReserve (drainMax : Nat) (tr : Nat → Nat) : Prop :=
  ∀ t, tr (t + 1) ≤ tr t ∧ tr t - tr (t + 1) ≤ drainMax

/-- 1-step violation detector over reserve traces: fires if any adjacent drop exceeds `drainMax`. -/
def hasStepDropAbove (drainMax : Nat) : List Nat → Bool
  | [] => false
  | _ :: [] => false
  | a :: b :: rest => Nat.blt drainMax (a - b) || hasStepDropAbove drainMax (b :: rest)

def stepViolationMonitor (drainMax : Nat) : PremiseMonitor Nat :=
  ⟨hasStepDropAbove drainMax⟩

theorem hasStepDropAboveFalseOfBounded (drainMax : Nat) (tr : Nat → Nat)
    (hb : BoundedLinearReserve drainMax tr) :
    ∀ S len : Nat, hasStepDropAbove drainMax ((steps S len).map tr) = false
  | _, 0 => rfl
  | _, 1 => rfl
  | S, k + 2 => by
    have hunfold : hasStepDropAbove drainMax ((steps S (k + 2)).map tr) =
        (Nat.blt drainMax (tr S - tr (S + 1)) ||
          hasStepDropAbove drainMax ((steps (S + 1) (k + 1)).map tr)) := rfl
    rw [hunfold]
    have hdrop : Nat.blt drainMax (tr S - tr (S + 1)) = false :=
      natBltFalseIff.mpr (hb S).2
    have hrest := hasStepDropAboveFalseOfBounded drainMax tr hb (S + 1) (k + 1)
    rw [hdrop, hrest]
    rfl

theorem stepViolationMonitorSound (drainMax : Nat) :
    MonitorSound (BoundedLinearReserve drainMax) id (stepViolationMonitor drainMax) :=
  fun tr T hb => hasStepDropAboveFalseOfBounded drainMax tr hb 0 (T + 1)

theorem hasStepDropAboveTrueOfDrop (drainMax : Nat) (tr : Nat → Nat) :
    ∀ S n t : Nat, S ≤ t → t ≤ S + n → drainMax < tr t - tr (t + 1) →
      hasStepDropAbove drainMax ((steps S (n + 2)).map tr) = true
  | S, 0, t, hS, hEnd, hlt => by
    have heq : t = S := Nat.le_antisymm hEnd hS
    subst heq
    have hunfold : hasStepDropAbove drainMax ((steps t 2).map tr) =
        (Nat.blt drainMax (tr t - tr (t + 1)) || false) := rfl
    rw [hunfold, natBltTrueIff.mpr hlt]
    rfl
  | S, n + 1, t, hS, hEnd, hlt => by
    have hunfold : hasStepDropAbove drainMax ((steps S (n + 1 + 2)).map tr) =
        (Nat.blt drainMax (tr S - tr (S + 1)) ||
          hasStepDropAbove drainMax ((steps (S + 1) (n + 2)).map tr)) := rfl
    rw [hunfold]
    match Nat.eq_or_lt_of_le hS with
    | .inl same =>
      subst same
      rw [natBltTrueIff.mpr hlt]
      rfl
    | .inr gt =>
      have hEnd' : t ≤ (S + 1) + n :=
        Nat.le_trans hEnd (Nat.le_of_eq (Nat.add_right_comm S n 1))
      have ih := hasStepDropAboveTrueOfDrop drainMax tr (S + 1) n t gt hEnd' hlt
      rw [ih]
      cases Nat.blt drainMax (tr S - tr (S + 1)) <;> rfl

/-- Closed-loop plant dynamics: reserve readout, draining step, switchover transition, safe step. -/
structure MonitorControlledPlant (S : Type) where
  res : S → Nat
  drainStep : Nat → S → S
  switchStep : S → S
  safeStep : S → S

/-- Unswitched raw draining orbit of `P` starting from `s₀`. -/
def rawDrainOrbit {S : Type} (P : MonitorControlledPlant S) (s₀ : S) : Nat → S
  | 0 => s₀
  | t + 1 => P.drainStep t (rawDrainOrbit P s₀ t)

/-- Closed-loop state `(actualPlantState, switchedFlag, observedHistory)`. -/
abbrev LoopState (S Obs : Type) := S × Bool × List Obs

/-- Single closed-loop step driven by a `PremiseMonitor Obs`. -/
def monitorLoopStep {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) (t : Nat) (ls : LoopState S Obs) : LoopState S Obs :=
  if ls.2.1 then
    let s' := P.safeStep ls.1
    (s', true, ls.2.2 ++ [obs s'])
  else if m.refutes ls.2.2 then
    let s' := P.switchStep ls.1
    (s', true, ls.2.2 ++ [obs s'])
  else
    let s' := P.drainStep t ls.1
    (s', false, ls.2.2 ++ [obs s'])

/-- Actual closed-loop monitor-controlled orbit of `P` under `(obs, m)` from `s₀`. -/
def monitorControlledOrbit {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) (s₀ : S) : Nat → LoopState S Obs
  | 0 => (s₀, false, [obs s₀])
  | t + 1 => monitorLoopStep P obs m t (monitorControlledOrbit P obs m s₀ t)

theorem monitorControlledOrbitBeforeRefute {S Obs : Type} (P : MonitorControlledPlant S)
    (obs : S → Obs) (m : PremiseMonitor Obs) (s₀ : S) :
    ∀ t : Nat,
      (∀ k, k < t → m.refutes (tracePrefix (upStreamOf obs (rawDrainOrbit P s₀)) k) = false) →
      monitorControlledOrbit P obs m s₀ t =
        (rawDrainOrbit P s₀ t, false, tracePrefix (upStreamOf obs (rawDrainOrbit P s₀)) t)
  | 0, _ => rfl
  | t + 1, hPrior => by
    have ih := monitorControlledOrbitBeforeRefute P obs m s₀ t
      (fun k hk => hPrior k (Nat.lt_succ_of_lt hk))
    have hFalse := hPrior t (Nat.lt_succ_self t)
    show monitorLoopStep P obs m t (monitorControlledOrbit P obs m s₀ t) = _
    rw [ih]
    unfold monitorLoopStep
    dsimp only
    rw [hFalse, tracePrefixSucc]
    rfl

theorem monitorControlledOrbitPostSafe {S Obs : Type} (P : MonitorControlledPlant S)
    (obs : S → Obs) (m : PremiseMonitor Obs) (s₀ : S) (floor t₀ : Nat)
    (hSafePres : ∀ s, floor ≤ P.res s → floor ≤ P.res (P.safeStep s))
    (hSw : (monitorControlledOrbit P obs m s₀ t₀).2.1 = true)
    (hFloor : floor ≤ P.res (monitorControlledOrbit P obs m s₀ t₀).1) :
    ∀ d : Nat,
      (monitorControlledOrbit P obs m s₀ (t₀ + d)).2.1 = true ∧
      floor ≤ P.res (monitorControlledOrbit P obs m s₀ (t₀ + d)).1
  | 0 => ⟨hSw, hFloor⟩
  | d + 1 => by
    obtain ⟨hSwD, hFlD⟩ := monitorControlledOrbitPostSafe P obs m s₀ floor t₀ hSafePres hSw hFloor d
    show (monitorLoopStep P obs m (t₀ + d) (monitorControlledOrbit P obs m s₀ (t₀ + d))).2.1 = true ∧
      floor ≤ P.res (monitorLoopStep P obs m (t₀ + d) (monitorControlledOrbit P obs m s₀ (t₀ + d))).1
    unfold monitorLoopStep
    rw [hSwD]
    exact ⟨rfl, hSafePres _ hFlD⟩

/-- Autonomous deterministic step process over `(t, ls) : Nat × LoopState S Obs`. -/
def monitorLoopProcess {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) : Process (Nat × LoopState S Obs) Unit :=
  detProcess (fun st => (st.1 + 1, monitorLoopStep P obs m st.1 st.2))

def monitorLoopProcessRun {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) (s₀ : S) : Run (monitorLoopProcess P obs m) where
  state t := (t, monitorControlledOrbit P obs m s₀ t)
  act _ := ()
  step _ := rfl

theorem traceMonitorLoopProcessEq {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) (s₀ : S) :
    ∀ {w : List Unit} {n : Nat} {u : Nat × LoopState S Obs},
      Trace (monitorLoopProcess P obs m) (n, monitorControlledOrbit P obs m s₀ n) w u →
      u = (n + w.length, monitorControlledOrbit P obs m s₀ (n + w.length))
  | [], n, _, hTr => (traceNilIff.mp hTr).symm
  | _ :: ws, n, u, hTr => by
    obtain ⟨mid, hStep, rest⟩ := traceConsIff.mp hTr
    have hNext : mid = (n + 1, monitorControlledOrbit P obs m s₀ (n + 1)) := hStep
    have rest' : Trace (monitorLoopProcess P obs m)
        (n + 1, monitorControlledOrbit P obs m s₀ (n + 1)) ws u :=
      hNext ▸ rest
    have ih := traceMonitorLoopProcessEq P obs m s₀ rest'
    have hIdx : n + 1 + ws.length = n + (ws.length + 1) :=
      (Nat.add_assoc n 1 ws.length).trans (congrArg (n + ·) (Nat.add_comm 1 ws.length))
    exact hIdx ▸ ih

theorem reachMonitorLoopProcess {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) (s₀ : S) (n : Nat) :
    ∀ d : Nat, Reach (monitorLoopProcess P obs m)
      (n, monitorControlledOrbit P obs m s₀ n)
      (n + d, monitorControlledOrbit P obs m s₀ (n + d)) :=
  fun d => (monitorLoopProcessRun P obs m s₀).reach n d

/-- **Closed-Loop `SeamLoop` `AG EF` `OpenFuture` Race (`monitorPlantEarlySavesVsBlindCollapse`):**
Given a `MonitorControlledPlant P` whose unswitched `rawDrainOrbit` hits its `CutAt` deadline at
`tDead` (`res = 0`):
1. An early sound monitor firing at `tRef < tDead` switches the closed-loop orbit before `tDead`,
   entering both `ViabilityKernel` and `AG EF` `OpenFuture` for `floor ≤ res` and recovery into
   the switched safe regime for all time `t : Nat`.
2. Any sound `obs₂`-only monitor matching an honest run `trHon` through `tDead` stays `.u`, fails
   to switch before collapse (`switched = false`, `res = 0` at `tDead`), and fails `ViabilityKernel`
   when `0 < floor`. -/
theorem monitorPlantEarlySavesVsBlindCollapse
    {S Obs₁ Obs₂ : Type} (P : MonitorControlledPlant S) (s₀ : S)
    (tRef tDead floor : Nat) (hFloorPos : 0 < floor) (hBefore : tRef < tDead)
    (hCut : CutAt (fun t => floor ≤ P.res (rawDrainOrbit P s₀ t)) tDead)
    (hSafePres : ∀ s, floor ≤ P.res s → floor ≤ P.res (P.safeStep s))
    (hRawDead : P.res (rawDrainOrbit P s₀ tDead) = 0)
    -- Channel 1: timely sound refutation
    (Premise₁ : (Nat → S) → Prop) (obs₁ : S → Obs₁)
    (m₁ : PremiseMonitor Obs₁) (hSound₁ : MonitorSound Premise₁ obs₁ m₁)
    (hPrior : ∀ k, k < tRef → m₁.refutes (tracePrefix (upStreamOf obs₁ (rawDrainOrbit P s₀)) k) = false)
    (hFire : m₁.refutes (tracePrefix (upStreamOf obs₁ (rawDrainOrbit P s₀)) tRef) = true)
    (hSwitchHeadroom : floor ≤ P.res (P.switchStep (rawDrainOrbit P s₀ tRef)))
    -- Channel 2: blind / gamed facade channel
    (Premise₂ : (Nat → S) → Prop) (obs₂ : S → Obs₂) (trHon : Nat → S)
    (hHon : Premise₂ trHon)
    (hAgree : ∀ t, t ≤ tDead → obs₂ (trHon t) = obs₂ (rawDrainOrbit P s₀ t)) :
    let initSt₁ := (0, monitorControlledOrbit P obs₁ m₁ s₀ 0)
    let Safe : Nat × LoopState S Obs₁ → Prop := fun st => floor ≤ P.res st.2.1
    let Recover : Nat × LoopState S Obs₁ → Prop := fun st => st.2.2.1 = true ∧ floor ≤ P.res st.2.1
    (¬ Premise₁ (rawDrainOrbit P s₀) ∧
      (monitorControlledOrbit P obs₁ m₁ s₀ (tRef + 1)).2.1 = true ∧
      (monitorControlledOrbit P obs₁ m₁ s₀ tDead).2.1 = true ∧
      (∀ t : Nat, floor ≤ P.res (monitorControlledOrbit P obs₁ m₁ s₀ t).1) ∧
      ViabilityKernel (monitorLoopProcess P obs₁ m₁) Safe initSt₁ ∧
      OpenFuture (monitorLoopProcess P obs₁ m₁) Safe Recover initSt₁) ∧
    (∀ m₂ : PremiseMonitor Obs₂, MonitorSound Premise₂ obs₂ m₂ →
      (∀ t, t ≤ tDead → monitorVerdict m₂ (tracePrefix (upStreamOf obs₂ (rawDrainOrbit P s₀)) t) = .u) ∧
      (monitorControlledOrbit P obs₂ m₂ s₀ tDead).2.1 = false ∧
      P.res (monitorControlledOrbit P obs₂ m₂ s₀ tDead).1 = 0 ∧
      ¬ ViabilityKernel (monitorLoopProcess P obs₂ m₂)
          (fun st => floor ≤ P.res st.2.1) (0, monitorControlledOrbit P obs₂ m₂ s₀ 0)) := by
  intro initSt₁ Safe Recover
  have hPreFloor : ∀ t, t ≤ tRef → floor ≤ P.res (rawDrainOrbit P s₀ t) :=
    fun t ht => hCut.2 t (Nat.lt_of_le_of_lt ht hBefore)
  have hNotPrem : ¬ Premise₁ (rawDrainOrbit P s₀) :=
    monitorVerdictSoundRefuted hSound₁ (by unfold monitorVerdict; rw [hFire]; rfl)
  have hAtRef := monitorControlledOrbitBeforeRefute P obs₁ m₁ s₀ tRef hPrior
  have hSwitchedAt :
      (monitorControlledOrbit P obs₁ m₁ s₀ (tRef + 1)).2.1 = true ∧
      floor ≤ P.res (monitorControlledOrbit P obs₁ m₁ s₀ (tRef + 1)).1 := by
    show (monitorLoopStep P obs₁ m₁ tRef (monitorControlledOrbit P obs₁ m₁ s₀ tRef)).2.1 = true ∧
      floor ≤ P.res (monitorLoopStep P obs₁ m₁ tRef (monitorControlledOrbit P obs₁ m₁ s₀ tRef)).1
    rw [hAtRef]; unfold monitorLoopStep; dsimp only; rw [hFire]
    exact ⟨rfl, hSwitchHeadroom⟩
  have hPostAll := monitorControlledOrbitPostSafe P obs₁ m₁ s₀ floor (tRef + 1)
    hSafePres hSwitchedAt.1 hSwitchedAt.2
  have hDeadSw : (monitorControlledOrbit P obs₁ m₁ s₀ tDead).2.1 = true := by
    obtain ⟨d, hd⟩ := leDest hBefore
    rw [hd]; exact (hPostAll d).1
  have hAllFloor : ∀ t : Nat, floor ≤ P.res (monitorControlledOrbit P obs₁ m₁ s₀ t).1 := by
    intro t
    cases Nat.le_or_ge t tRef with
    | inl hle =>
      have hBef := monitorControlledOrbitBeforeRefute P obs₁ m₁ s₀ t
        (fun k hk => hPrior k (Nat.lt_of_lt_of_le hk hle))
      rw [hBef]; exact hPreFloor t hle
    | inr hgt =>
      cases Nat.eq_or_lt_of_le hgt with
      | inl heq => rw [← heq, hAtRef]; exact hPreFloor tRef (Nat.le_refl tRef)
      | inr hstrict =>
        obtain ⟨d, hd⟩ := leDest hstrict
        rw [hd]; exact (hPostAll d).2
  have hOpen : OpenFuture (monitorLoopProcess P obs₁ m₁) Safe Recover initSt₁ := by
    intro st ⟨w, hTr⟩
    have hEq := traceMonitorLoopProcessEq P obs₁ m₁ s₀ (n := 0) hTr
    have hZero : 0 + w.length = w.length := Nat.zero_add w.length
    have hStEq : st = (w.length, monitorControlledOrbit P obs₁ m₁ s₀ w.length) :=
      hEq.trans (congrArg (fun k => (k, monitorControlledOrbit P obs₁ m₁ s₀ k)) hZero)
    subst hStEq
    refine ⟨hAllFloor w.length, ?_⟩
    cases Nat.le_or_ge w.length (tRef + 1) with
    | inl hLe =>
      obtain ⟨d, hd⟩ := leDest hLe
      have hReach := reachMonitorLoopProcess P obs₁ m₁ s₀ w.length d
      rw [← hd] at hReach
      exact ⟨(tRef + 1, monitorControlledOrbit P obs₁ m₁ s₀ (tRef + 1)), hReach, hSwitchedAt⟩
    | inr hGe =>
      obtain ⟨d, hd⟩ := leDest hGe
      have hRec : Recover (w.length, monitorControlledOrbit P obs₁ m₁ s₀ w.length) := by
        rw [hd]; exact hPostAll d
      exact ⟨(w.length, monitorControlledOrbit P obs₁ m₁ s₀ w.length),
        Reach.refl (monitorLoopProcess P obs₁ m₁) _, hRec⟩
  refine ⟨⟨hNotPrem, hSwitchedAt.1, hDeadSw, hAllFloor, hOpen.toViabilityKernel, hOpen⟩,
    fun m₂ hSound₂ => ?_⟩
  have hNoGreen := noGreenLightFromAgreement Premise₂ obs₂ tDead trHon
    (rawDrainOrbit P s₀) hHon hAgree m₂ hSound₂
  have hBlindDead := monitorControlledOrbitBeforeRefute P obs₂ m₂ s₀ tDead
    (fun k hk => (hNoGreen k (Nat.le_of_lt hk)).1)
  have hNotViab : ¬ ViabilityKernel (monitorLoopProcess P obs₂ m₂)
      (fun st => floor ≤ P.res st.2.1) (0, monitorControlledOrbit P obs₂ m₂ s₀ 0) := by
    intro hViab
    have hReach := reachMonitorLoopProcess P obs₂ m₂ s₀ 0 tDead
    rw [Nat.zero_add] at hReach
    have hFloorDead := hViab (tDead, monitorControlledOrbit P obs₂ m₂ s₀ tDead) hReach
    rw [hBlindDead, hRawDead] at hFloorDead
    exact Nat.not_lt_of_ge hFloorDead hFloorPos
  refine ⟨fun t ht => (hNoGreen t ht).2.1, ?_, ?_, hNotViab⟩
  · rw [hBlindDead]
  · rw [hBlindDead]; exact hRawDead

end Dao.Core.Dissipation.Deadlines
