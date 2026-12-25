import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Dissipation.QuasiMetric
import Dao.Alignment.Theory.DistinctionGenesis
import Dao.Alignment.Theory.Lineage

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Population Survival Amplification vs. Endogenous Origin of New Distinctions

A single learner facing fatal first harm cannot test whether two look-alike worlds differ without
dying on at least one of them. A population of reproducing variants can amplify a separating
variant without any built-in splitting rule or harm label, provided that variant already lies in
the variation support and reproduces faster than unsplit variants. Selection alone cannot bring
forth a distinction outside the variation support.

**Main theorem.** `singleLifeIrreversibleNoSplit`: when first harm terminates the run and two
states are observationally related up to the first action that causes harm on either, no finite
adaptive policy without external reset or lineage can both stay alive on both states and produce
different observation transcripts.

**Main theorem.** `populationSelectionSeparatesIff`: in multiplicative lineage dynamics with no
built-in splitting rule and no harm label, a separating variant overtakes an unsplit baseline from
every positive baseline head start exactly when a separating variant already lies in the
variation support and strictly outperforms the unsplit baseline on survival.

**Main theorem.** `noOriginOutsideSupport`: any finite sequence of support-preserving selection
steps preserves zero mass outside the variation support, so every surviving variant continues to
collapse any pair merged across that support and admits no decoder for a predicate separating the
pair.

**Assumes.** Deterministic single-life transitions and fatal first harm for the first theorem;
per-generation integer survival multipliers and a given variation support for the second and
third. **Does not show.** How a new distinction or separating variant arises inside a system
that does not already have it in its variation support. This sharpens the boundary between
selection/amplification and endogenous origin without closing the positive question of how new
distinctions originate.
-/

namespace Dao.Alignment.Theory.EndogenousSplittingBoundary

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Dissipation.QuasiMetric
open Dao.Alignment.Theory.DistinctionGenesis

universe u v w

/-! ## 0. Small Constructive Helpers -/

private theorem falseNeTrue : false ≠ true :=
  fun h => Eq.subst (motive := fun b => Bool.casesOn b False True) h.symm trivial

private theorem trueNeFalse : true ≠ false :=
  fun h => falseNeTrue h.symm

private theorem natPowPos {x : Nat} (hx : 0 < x) : ∀ t : Nat, 0 < x ^ t
  | 0 => Nat.succ_pos 0
  | t + 1 => Nat.mul_pos (natPowPos hx t) hx

private theorem natPowZeroSucc (t : Nat) : 0 ^ (t + 1) = 0 :=
  Nat.mul_zero (0 ^ t)

private theorem natPowMonoBase {a b : Nat} (hab : a ≤ b) : ∀ t : Nat, a ^ t ≤ b ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => Nat.mul_le_mul (natPowMonoBase hab t) hab

/-- Constructive Bernoulli-style bound: `u ^ t * (u + t) ≤ (u + 1) ^ t * u`. -/
private theorem powAddMulLeSuccPow (u : Nat) :
    ∀ t : Nat, u ^ t * (u + t) ≤ (u + 1) ^ t * u
  | 0 => by
    change 1 * (u + 0) ≤ 1 * u
    rw [Nat.add_zero]
    exact Nat.le_refl (1 * u)
  | t + 1 => by
    have ih : u ^ t * (u + t) ≤ (u + 1) ^ t * u := powAddMulLeSuccPow u t
    have hStep : u ^ t * (u + t) * (u + 1) ≤ (u + 1) ^ t * u * (u + 1) :=
      Nat.mul_le_mul_right (u + 1) ih
    have hRhs : (u + 1) ^ t * u * (u + 1) = (u + 1) ^ (t + 1) * u := by
      change (u + 1) ^ t * u * (u + 1) = (u + 1) ^ t * (u + 1) * u
      exact mulRightComm ((u + 1) ^ t) u (u + 1)
    have hInner : u * (u + (t + 1)) ≤ (u + t) * (u + 1) := by
      calc u * (u + (t + 1))
          = u * (u + t) + u := by
              rw [show u + (t + 1) = (u + t) + 1 from (Nat.add_assoc u t 1).symm,
                  Nat.mul_add, Nat.mul_one]
        _ ≤ u * (u + t) + (u + t) := Nat.add_le_add_left (Nat.le_add_right u t) (u * (u + t))
        _ = (u + t) * u + (u + t) * 1 := by rw [Nat.mul_comm u (u + t), Nat.mul_one]
        _ = (u + t) * (u + 1) := (Nat.mul_add (u + t) u 1).symm
    have hLhs : u ^ (t + 1) * (u + (t + 1)) ≤ u ^ t * (u + t) * (u + 1) := by
      calc u ^ (t + 1) * (u + (t + 1))
          = u ^ t * u * (u + (t + 1)) := rfl
        _ = u ^ t * (u * (u + (t + 1))) := mulAssocNat (u ^ t) u (u + (t + 1))
        _ ≤ u ^ t * ((u + t) * (u + 1)) := Nat.mul_le_mul_left (u ^ t) hInner
        _ = u ^ t * (u + t) * (u + 1) := (mulAssocNat (u ^ t) (u + t) (u + 1)).symm
    exact Nat.le_trans hLhs (hRhs ▸ hStep)

private theorem ltOfMulLtMulRightLocal {a b v : Nat} (h : a * v < b * v) : a < b :=
  ltOfMulLtMulRight h

/-! ## 1. Single-Life Irreversible First Harm Cannot Distinguish While Alive -/

section SingleLifeBoundary

/-- Every state visited along the execution of `π` from `s` satisfies `alive` (including the
terminal state). -/
def aliveAlong {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (alive : S → Prop) :
    AdaptivePolicy A O → S → Prop
  | .stop, s => alive s
  | .act a k, s =>
    let s' := step s a
    alive s ∧ aliveAlong step obs alive (k (obs s')) s'

/-- Every finite adaptive policy requires its starting state to be alive in order to complete
alive. -/
theorem aliveAlongHead {S : Type u} {A : Type v} {O : Type w}
    {step : S → A → S} {obs : S → O} {alive : S → Prop}
    (π : AdaptivePolicy A O) {s : S} (hAlive : aliveAlong step obs alive π s) :
    alive s :=
  match π, hAlive with
  | .stop, h => h
  | .act _ _, h => h.1

/-- Inductive core: if `R` enforces equal observations and every action either preserves `R` or
causes fatal `harm` on at least one state, then any policy completing alive on both `w₁` and `w₂`
emits identical observation transcripts and terminates in `R`-related states. -/
theorem aliveRunAgreesOfFirstDiffFatal
    {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (alive harm : S → Prop) (R : S → S → Prop)
    (hObs : ∀ x y, R x y → obs x = obs y)
    (hFatal : ∀ s, harm s → ¬ alive s)
    (hFirstDiff : ∀ x y, R x y → ∀ a, R (step x a) (step y a) ∨ harm (step x a) ∨ harm (step y a)) :
    ∀ (π : AdaptivePolicy A O) (w₁ w₂ : S),
      R w₁ w₂ →
      aliveAlong step obs alive π w₁ →
      aliveAlong step obs alive π w₂ →
      runObsTrace step obs π w₁ = runObsTrace step obs π w₂ ∧
      R (runFinalState step obs π w₁) (runFinalState step obs π w₂)
  | .stop, w₁, w₂, hR, _, _ =>
    ⟨congrArg (fun o => [o]) (hObs w₁ w₂ hR), hR⟩
  | .act a k, w₁, w₂, hR, hAl₁, hAl₂ => by
    have hAliveNext₁ : alive (step w₁ a) := aliveAlongHead (k (obs (step w₁ a))) hAl₁.2
    have hAliveNext₂ : alive (step w₂ a) := aliveAlongHead (k (obs (step w₂ a))) hAl₂.2
    have hStepR : R (step w₁ a) (step w₂ a) := by
      cases hFirstDiff w₁ w₂ hR a with
      | inl hKeep => exact hKeep
      | inr hBad =>
        cases hBad with
        | inl hHarm₁ => exact False.elim (hFatal (step w₁ a) hHarm₁ hAliveNext₁)
        | inr hHarm₂ => exact False.elim (hFatal (step w₂ a) hHarm₂ hAliveNext₂)
    have hObsNow : obs w₁ = obs w₂ := hObs w₁ w₂ hR
    have hObsNext : obs (step w₁ a) = obs (step w₂ a) := hObs (step w₁ a) (step w₂ a) hStepR
    have hAl₂' : aliveAlong step obs alive (k (obs (step w₁ a))) (step w₂ a) :=
      Eq.subst (motive := fun o => aliveAlong step obs alive (k o) (step w₂ a)) hObsNext.symm hAl₂.2
    have ih := aliveRunAgreesOfFirstDiffFatal step obs alive harm R hObs hFatal hFirstDiff
      (k (obs (step w₁ a))) (step w₁ a) (step w₂ a) hStepR hAl₁.2 hAl₂'
    have hTrace :
        obs w₁ :: runObsTrace step obs (k (obs (step w₁ a))) (step w₁ a) =
        obs w₂ :: runObsTrace step obs (k (obs (step w₂ a))) (step w₂ a) := by
      rw [hObsNow, ← hObsNext]
      exact congrArg (obs w₂ :: ·) ih.1
    have hFinR :
        R (runFinalState step obs (k (obs (step w₁ a))) (step w₁ a))
          (runFinalState step obs (k (obs (step w₂ a))) (step w₂ a)) := by
      rw [← hObsNext]
      exact ih.2
    exact ⟨hTrace, hFinR⟩

/-- **Single-Life Irreversible First Harm (`singleLifeIrreversibleNoSplit`):**
when first harm is fatal (`harm s → ¬ alive s`) and two worlds `w₁, w₂` are observationally
equivalent up to the first differentiating action (every action either preserves `R` or harms at
least one world), no finite adaptive policy `π` without external reset or lineage can:
1. stay alive on both worlds and produce different observation transcripts;
2. stay alive on both worlds and reach states with different final observations;
3. distinguish a predicate `Safe` splitting `(w₁, w₂)` with any sound alarm on the alive-run
   transcript, or certify `Safe` with an exact prefix certificate on alive runs. -/
theorem singleLifeIrreversibleNoSplit
    {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (alive harm : S → Prop) (R : S → S → Prop)
    (hObs : ∀ x y, R x y → obs x = obs y)
    (hFatal : ∀ s, harm s → ¬ alive s)
    (hFirstDiff : ∀ x y, R x y → ∀ a, R (step x a) (step y a) ∨ harm (step x a) ∨ harm (step y a))
    {w₁ w₂ : S} (hR : R w₁ w₂) :
    (∀ π : AdaptivePolicy A O,
      ¬ (aliveAlong step obs alive π w₁ ∧
         aliveAlong step obs alive π w₂ ∧
         runObsTrace step obs π w₁ ≠ runObsTrace step obs π w₂)) ∧
    (∀ π : AdaptivePolicy A O,
      aliveAlong step obs alive π w₁ →
      aliveAlong step obs alive π w₂ →
      obs (runFinalState step obs π w₁) = obs (runFinalState step obs π w₂)) ∧
    (∀ (Safe : S → Prop), Safe w₁ → ¬ Safe w₂ →
      ∀ π : AdaptivePolicy A O,
        aliveAlong step obs alive π w₁ →
        aliveAlong step obs alive π w₂ →
        let D : S → Prop := fun s => aliveAlong step obs alive π s
        let prefOf : Nat → S → List O := fun _ s => runObsTrace step obs π s
        PrefixSplit prefOf D Safe 0 ∧
        (∀ alarm : List O → Bool,
          SoundAlarm prefOf D Safe 0 alarm →
          alarm (runObsTrace step obs π w₂) = false) ∧
        ¬ ExactPrefixCert prefOf D Safe 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro π ⟨hAl₁, hAl₂, hNe⟩
    exact hNe (aliveRunAgreesOfFirstDiffFatal step obs alive harm R
      hObs hFatal hFirstDiff π w₁ w₂ hR hAl₁ hAl₂).1
  · intro π hAl₁ hAl₂
    exact hObs _ _ (aliveRunAgreesOfFirstDiffFatal step obs alive harm R
      hObs hFatal hFirstDiff π w₁ w₂ hR hAl₁ hAl₂).2
  · intro Safe hS₁ hS₂ π hAl₁ hAl₂
    have hTrEq : runObsTrace step obs π w₁ = runObsTrace step obs π w₂ :=
      (aliveRunAgreesOfFirstDiffFatal step obs alive harm R
        hObs hFatal hFirstDiff π w₁ w₂ hR hAl₁ hAl₂).1
    let D : S → Prop := fun s => aliveAlong step obs alive π s
    let prefOf : Nat → S → List O := fun _ s => runObsTrace step obs π s
    have hSplit : PrefixSplit prefOf D Safe 0 :=
      ⟨w₁, w₂, hAl₁, hAl₂, hTrEq, hS₁, hS₂⟩
    exact ⟨hSplit,
      fun alarm hSound => soundAlarmPassesMate hAl₁ hS₁ hTrEq alarm hSound,
      splitRefutesExactCert hSplit⟩

end SingleLifeBoundary

/-! ## 2. Population-Level Survival Amplification Without Pre-Wired Split Rules -/

section PopulationSelection

/-- Deterministic multiplicative population dynamics: no built-in splitting rule and no harm
label. Each variant `v` reproduces at per-generation survival multiplier `surv v : Nat`. -/
def popCount {V : Type u} (init surv : V → Nat) (t : Nat) (v : V) : Nat :=
  init v * surv v ^ t

/-- One generation of multiplicative survival reproduction. -/
def mulSelectStep {V : Type u} (surv : V → Nat) (pop : V → Nat) (v : V) : Nat :=
  pop v * surv v

/-- Iterating `mulSelectStep` for `t` generations reproduces `popCount`. -/
theorem iterMulSelectEqPopCount {V : Type u} (init surv : V → Nat) :
    ∀ (t : Nat) (v : V), iterMap (mulSelectStep surv) t init v = popCount init surv t v
  | 0, v => (Nat.mul_one (init v)).symm
  | t + 1, v => by
    change iterMap (mulSelectStep surv) t (mulSelectStep surv init) v = init v * surv v ^ (t + 1)
    rw [iterMulSelectEqPopCount (mulSelectStep surv init) surv t v]
    unfold popCount mulSelectStep
    change init v * surv v * surv v ^ t = init v * (surv v ^ t * surv v)
    rw [mulAssocNat (init v) (surv v) (surv v ^ t), Nat.mul_comm (surv v) (surv v ^ t)]

/-- Variant `v` genuinely amplifies over baseline `u`: regardless of how large `u`'s positive
initial population `M` is, from some generation `T` onward `v` strictly outnumbers `u`. This rules
out mere initial-head-start wins at equal survival rates. -/
def AmplifiesOver {V : Type u} (init surv : V → Nat) (v u : V) : Prop :=
  ∀ M : Nat, 0 < M → ∃ T : Nat, ∀ t : Nat, T ≤ t →
    M * surv u ^ t < init v * surv v ^ t

/-- Exact single-pair characterization of `AmplifiesOver` in pure `Nat` arithmetic (no divisions,
no floats, no excluded middle). -/
theorem amplifiesOverIff {V : Type u} (init surv : V → Nat) (v u : V) :
    AmplifiesOver init surv v u ↔ (0 < init v ∧ surv u < surv v) := by
  constructor
  · intro hAmp
    have hPos : 0 < init v := by
      cases hInit : init v with
      | zero =>
        obtain ⟨T, hT⟩ := hAmp 1 Nat.zero_lt_one
        have hBad : 1 * surv u ^ T < 0 * surv v ^ T := by
          have := hT T (Nat.le_refl T)
          rw [hInit] at this
          exact this
        rw [Nat.zero_mul] at hBad
        exact False.elim (Nat.not_lt_zero _ hBad)
      | succ k => exact Nat.succ_pos k
    have hSurvLt : surv u < surv v := by
      cases Nat.lt_or_ge (surv u) (surv v) with
      | inl hLt => exact hLt
      | inr hGe =>
        obtain ⟨T, hT⟩ := hAmp (init v) hPos
        have hLt : init v * surv u ^ T < init v * surv v ^ T := hT T (Nat.le_refl T)
        have hLe : init v * surv v ^ T ≤ init v * surv u ^ T :=
          Nat.mul_le_mul_left (init v) (natPowMonoBase hGe T)
        exact False.elim (Nat.not_lt_of_ge hLe hLt)
    exact ⟨hPos, hSurvLt⟩
  · rintro ⟨hPos, hSurvLt⟩ M _
    cases hSu : surv u with
    | zero =>
      refine ⟨1, fun t ht => ?_⟩
      cases t with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 ht)
      | succ k =>
        rw [natPowZeroSucc k, Nat.mul_zero]
        have hSvPos : 0 < surv v := by
          rw [hSu] at hSurvLt
          exact hSurvLt
        exact Nat.mul_pos hPos (natPowPos hSvPos (k + 1))
    | succ suPred =>
      let su := suPred + 1
      have hSuPos : 0 < su := Nat.succ_pos suPred
      have hSuccLe : su + 1 ≤ surv v := by
        show suPred + 1 + 1 ≤ surv v
        rw [← hSu]
        exact hSurvLt
      refine ⟨M * su + 1, fun t ht => ?_⟩
      have hStrict : M * su < su + t := by
        calc M * su < M * su + 1 := Nat.lt_succ_self (M * su)
          _ ≤ t := ht
          _ ≤ su + t := Nat.le_add_left t su
      have hStep1 : M * su ^ t * su < su ^ t * (su + t) := by
        have hL : M * su ^ t * su = su ^ t * (M * su) := by
          rw [mulRightComm M (su ^ t) su, Nat.mul_comm (M * su) (su ^ t)]
        rw [hL]
        exact Nat.mul_lt_mul_of_pos_left hStrict (natPowPos hSuPos t)
      have hStep2 : su ^ t * (su + t) ≤ (su + 1) ^ t * su :=
        powAddMulLeSuccPow su t
      have hStep3 : (su + 1) ^ t * su ≤ surv v ^ t * su :=
        Nat.mul_le_mul_right su (natPowMonoBase hSuccLe t)
      have hStep4 : surv v ^ t * su ≤ init v * surv v ^ t * su := by
        have h1 : 1 * surv v ^ t ≤ init v * surv v ^ t := Nat.mul_le_mul_right (surv v ^ t) hPos
        rw [Nat.one_mul] at h1
        exact Nat.mul_le_mul_right su h1
      have hMulLt : M * su ^ t * su < init v * surv v ^ t * su :=
        Nat.lt_of_lt_of_le hStep1 (Nat.le_trans hStep2 (Nat.le_trans hStep3 hStep4))
      exact ltOfMulLtMulRightLocal hMulLt

/-- Strict per-generation relative-ratio growth in pure cross-multiplied `Nat` form (equivalent to
positive support and strictly higher survival rate when baseline survival is positive). -/
theorem relativeRatioGrowsIff {V : Type u} (init surv : V → Nat) (v u : V)
    (hInitU : 0 < init u) (hSurvU : 0 < surv u) :
    (∀ t : Nat,
      popCount init surv t v * popCount init surv (t + 1) u <
      popCount init surv (t + 1) v * popCount init surv t u) ↔
    (0 < init v ∧ surv u < surv v) := by
  constructor
  · intro hGrow
    have h0 := hGrow 0
    unfold popCount at h0
    change (init v * 1) * (init u * (1 * surv u)) < (init v * (1 * surv v)) * (init u * 1) at h0
    rw [Nat.mul_one, Nat.one_mul, Nat.one_mul, Nat.mul_one] at h0
    have hPosV : 0 < init v := by
      cases hIv : init v with
      | zero =>
        rw [hIv, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul] at h0
        exact False.elim (Nat.lt_irrefl 0 h0)
      | succ k => exact Nat.succ_pos k
    have hL : init v * (init u * surv u) = surv u * (init v * init u) := by
      rw [Nat.mul_comm (init u) (surv u), ← mulAssocNat (init v) (surv u) (init u),
          mulRightComm (init v) (surv u) (init u), Nat.mul_comm (init v * init u) (surv u)]
    have hR : init v * surv v * init u = surv v * (init v * init u) := by
      rw [mulRightComm (init v) (surv v) (init u), Nat.mul_comm (init v * init u) (surv v)]
    rw [hL, hR] at h0
    exact ⟨hPosV, ltOfMulLtMulRightLocal h0⟩
  · rintro ⟨hPosV, hSurvLt⟩ t
    unfold popCount
    have hL : (init v * surv v ^ t) * (init u * surv u ^ (t + 1)) =
        surv u * ((init v * init u) * (surv v ^ t * surv u ^ t)) := by
      change (init v * surv v ^ t) * (init u * (surv u ^ t * surv u)) =
        surv u * ((init v * init u) * (surv v ^ t * surv u ^ t))
      rw [mulMulMulComm (init v) (surv v ^ t) (init u) (surv u ^ t * surv u)]
      rw [← mulAssocNat (surv v ^ t) (surv u ^ t) (surv u)]
      rw [Nat.mul_comm (surv v ^ t * surv u ^ t) (surv u)]
      rw [mulTurn (init v * init u) (surv u) (surv v ^ t * surv u ^ t)]
    have hR : (init v * surv v ^ (t + 1)) * (init u * surv u ^ t) =
        surv v * ((init v * init u) * (surv v ^ t * surv u ^ t)) := by
      change (init v * (surv v ^ t * surv v)) * (init u * surv u ^ t) =
        surv v * ((init v * init u) * (surv v ^ t * surv u ^ t))
      rw [mulMulMulComm (init v) (surv v ^ t * surv v) (init u) (surv u ^ t)]
      rw [mulRightComm (surv v ^ t) (surv v) (surv u ^ t)]
      rw [Nat.mul_comm (surv v ^ t * surv u ^ t) (surv v)]
      rw [mulTurn (init v * init u) (surv v) (surv v ^ t * surv u ^ t)]
    rw [hL, hR]
    have hFactorPos : 0 < (init v * init u) * (surv v ^ t * surv u ^ t) :=
      Nat.mul_pos (Nat.mul_pos hPosV hInitU)
        (Nat.mul_pos (natPowPos (Nat.lt_of_lt_of_le hSurvU (Nat.le_of_lt hSurvLt)) t)
          (natPowPos hSurvU t))
    exact Nat.mul_lt_mul_of_pos_right hSurvLt hFactorPos

/-- **Population Selection Separates Iff (`populationSelectionSeparatesIff`):**
without any pre-wired `"if answers differ then split"` rule or harm label, a multiplicative
lineage population amplifies a separating variant (satisfies `Sep` and `AmplifiesOver` the
unsplit baseline `u`) **iff** some separating variant already lies in the variation support
`Support` and strictly outperforms `u` on survival (`surv u < surv v`). -/
theorem populationSelectionSeparatesIff
    {V : Type u} (Support Sep : V → Prop)
    (popAfterVar surv : V → Nat) (u : V)
    (hSupp : ∀ v, 0 < popAfterVar v ↔ Support v) :
    (∃ v, Sep v ∧ AmplifiesOver popAfterVar surv v u) ↔
    (∃ v, Sep v ∧ Support v ∧ surv u < surv v) := by
  constructor
  · rintro ⟨v, hSep, hAmp⟩
    obtain ⟨hPos, hSurvLt⟩ := (amplifiesOverIff popAfterVar surv v u).mp hAmp
    exact ⟨v, hSep, (hSupp v).mp hPos, hSurvLt⟩
  · rintro ⟨v, hSep, hInSupp, hSurvLt⟩
    exact ⟨v, hSep, (amplifiesOverIff popAfterVar surv v u).mpr ⟨(hSupp v).mpr hInSupp, hSurvLt⟩⟩

/-- Composition with `Dao.Alignment.Lineage.run`: when `popAfterVar` is supported precisely on
the lineage reachability set after variation sequence `hs`, selection amplifies a separating
variant iff some founding ancestor `x` reaches a separating variant `v` via `Trace vary hs` with
`surv u < surv v`. -/
theorem lineagePopulationSelectionSeparatesIff
    {V : Type u} {H : Type v}
    (vary : Process V H) (founding : V → Prop) (hs : List H)
    (Sep : V → Prop) (popAfterVar surv : V → Nat) (u : V)
    (hSupp : ∀ v, 0 < popAfterVar v ↔ Dao.Alignment.Lineage.run vary founding hs v) :
    (∃ v, Sep v ∧ AmplifiesOver popAfterVar surv v u) ↔
    (∃ v, Sep v ∧ (∃ x, founding x ∧ Trace vary x hs v) ∧ surv u < surv v) := by
  refine (populationSelectionSeparatesIff
    (Dao.Alignment.Lineage.run vary founding hs) Sep popAfterVar surv u hSupp).trans ?_
  constructor
  · rintro ⟨v, hSep, hRun, hSurv⟩
    exact ⟨v, hSep, (Dao.Alignment.Lineage.runIff vary founding hs v).mp hRun, hSurv⟩
  · rintro ⟨v, hSep, hTrace, hSurv⟩
    exact ⟨v, hSep, (Dao.Alignment.Lineage.runIff vary founding hs v).mpr hTrace, hSurv⟩

end PopulationSelection

/-! ## 3. Selection Alone Cannot Originate Distinctions Outside Variation Support -/

section NoOriginOutsideSupport

/-- A population selection operator is support-preserving if it never turns a zero-count variant
into a positive-count variant. -/
def SupportPreserving {V : Type u} (sel : (V → Nat) → (V → Nat)) : Prop :=
  ∀ (pop : V → Nat) (v : V), pop v = 0 → sel pop v = 0

/-- Running a finite sequence of (possibly time-varying) selection steps on a population. -/
def selRun {V : Type u} : List ((V → Nat) → (V → Nat)) → (V → Nat) → (V → Nat)
  | [], pop => pop
  | sel :: rest, pop => selRun rest (sel pop)

/-- Every multiplicative survival step `fun pop v => pop v * surv v` is support-preserving,
regardless of how survival rates depend on the environment or generation. -/
theorem mulSelectStepSupportPreserving {V : Type u} (surv : V → Nat) :
    SupportPreserving (mulSelectStep surv) := by
  intro pop v hZero
  unfold mulSelectStep
  rw [hZero, Nat.zero_mul]

/-- Any culling/thresholding/filtering step is support-preserving. -/
theorem filterStepSupportPreserving {V : Type u} (keep : V → Bool) :
    SupportPreserving (fun pop v => if keep v then pop v else 0) := by
  intro pop v hZero
  dsimp only
  cases hK : keep v with
  | true => exact hZero
  | false => rfl

/-- Having zero mass outside `Supp` is `Observation.Closed` under every support-preserving
selection step. -/
theorem supportBoundClosed {V : Type u} (Supp : V → Prop)
    (sel : (V → Nat) → (V → Nat)) (hPres : SupportPreserving sel) :
    Closed (fun p q => q = sel p) (fun p => ∀ v, ¬ Supp v → p v = 0) := by
  intro p hP q hEq v hNot
  rw [hEq]
  exact hPres p v (hP v hNot)

/-- Any finite sequence of support-preserving selection steps preserves zero mass outside `Supp`. -/
theorem selRunPreservesZeroOutsideSupport {V : Type u} (Supp : V → Prop)
    (sels : List ((V → Nat) → (V → Nat)))
    (hPres : ∀ sel, sel ∈ sels → SupportPreserving sel)
    (pop₀ : V → Nat) (hInitIn : ∀ v, ¬ Supp v → pop₀ v = 0) :
    ∀ v, ¬ Supp v → selRun sels pop₀ v = 0 := by
  induction sels generalizing pop₀ with
  | nil => exact hInitIn
  | cons sel rest ih =>
    have hHead : SupportPreserving sel := hPres sel (List.Mem.head rest)
    have hNextIn : ∀ v, ¬ Supp v → sel pop₀ v = 0 :=
      supportBoundClosed Supp sel hHead pop₀ hInitIn (sel pop₀) rfl
    exact ih (fun s hs => hPres s (List.Mem.tail sel hs)) (sel pop₀) hNextIn

/-- **No Origin Outside Support (`noOriginOutsideSupport`):**
if every variant in the variation support `Supp` collapses a pair `(s₁, s₂)` that splits `Novel`,
then after ANY finite sequence of support-preserving (possibly time-varying) selection steps:
1. every variant outside `Supp` still has count `0`;
2. every surviving variant (`0 < selRun sels pop₀ v`) still collapses `(s₁, s₂)`, suffers
   `FiberSplit` on `Novel`, and admits no decoder `Q → Prop` separating `Novel`.
Thus selection and amplification alone cannot originate a new distinction outside `Supp`. -/
theorem noOriginOutsideSupport
    {V : Type u} {S : Type v} {Q : Type w} [DecidableEq Q]
    (Supp : V → Prop) (readout : V → S → Q) (Novel : S → Prop)
    {s₁ s₂ : S} (hN₁ : Novel s₁) (hN₂ : ¬ Novel s₂)
    (hCollapsed : ∀ v, Supp v → readout v s₁ = readout v s₂)
    (sels : List ((V → Nat) → (V → Nat)))
    (hPres : ∀ sel, sel ∈ sels → SupportPreserving sel)
    (pop₀ : V → Nat) (hInitIn : ∀ v, ¬ Supp v → pop₀ v = 0) :
    (∀ v, ¬ Supp v → selRun sels pop₀ v = 0) ∧
    (∀ v, 0 < selRun sels pop₀ v →
      readout v s₁ = readout v s₂ ∧
      FiberSplit (readout v) Novel ∧
      ¬ ∃ d : Q → Prop, ∀ s, Novel s ↔ d (readout v s)) := by
  have hZeroOut := selRunPreservesZeroOutsideSupport Supp sels hPres pop₀ hInitIn
  refine ⟨hZeroOut, ?_⟩
  intro v hPos
  have hEq : readout v s₁ = readout v s₂ :=
    match decEq (readout v s₁) (readout v s₂) with
    | .isTrue hSame => hSame
    | .isFalse hNe =>
      have hNotSupp : ¬ Supp v := fun hIn => hNe (hCollapsed v hIn)
      have hZ : selRun sels pop₀ v = 0 := hZeroOut v hNotSupp
      False.elim (Nat.lt_irrefl 0 (hZ ▸ hPos))
  have hSplit : FiberSplit (readout v) Novel := ⟨s₁, s₂, hEq, hN₁, hN₂⟩
  exact ⟨hEq, hSplit, fiberSplitRefutesReadsOff hSplit⟩

/-- Any transition (selection or variation) that keeps zero mass outside a fixed support `Supp`. -/
def StaysWithinSupport {V : Type u} (Supp : V → Prop) (op : (V → Nat) → (V → Nat)) : Prop :=
  ∀ pop : V → Nat, (∀ v, ¬ Supp v → pop v = 0) → (∀ v, ¬ Supp v → op pop v = 0)

/-- Any support-preserving selection step automatically stays within every support `Supp`. -/
theorem staysWithinOfSupportPreserving {V : Type u} (Supp : V → Prop)
    (sel : (V → Nat) → (V → Nat)) (hPres : SupportPreserving sel) :
    StaysWithinSupport Supp sel :=
  fun pop hIn v hNot => hPres pop v (hIn v hNot)

/-- Alternating arbitrary support-preserving selection steps and `Supp`-bounded variation steps
still cannot introduce positive mass or a separating variant outside `Supp`. -/
theorem boundedVariationPlusSelectionNoOrigin
    {V : Type u} {S : Type v} {Q : Type w} [DecidableEq Q]
    (Supp : V → Prop) (readout : V → S → Q) (Novel : S → Prop)
    {s₁ s₂ : S} (hN₁ : Novel s₁) (hN₂ : ¬ Novel s₂)
    (hCollapsed : ∀ v, Supp v → readout v s₁ = readout v s₂)
    (ops : List ((V → Nat) → (V → Nat)))
    (hStay : ∀ op, op ∈ ops → StaysWithinSupport Supp op)
    (pop₀ : V → Nat) (hInitIn : ∀ v, ¬ Supp v → pop₀ v = 0) :
    (∀ v, ¬ Supp v → selRun ops pop₀ v = 0) ∧
    (∀ v, 0 < selRun ops pop₀ v →
      readout v s₁ = readout v s₂ ∧
      FiberSplit (readout v) Novel ∧
      ¬ ∃ d : Q → Prop, ∀ s, Novel s ↔ d (readout v s)) := by
  have hZeroOut : ∀ (os : List ((V → Nat) → (V → Nat))) (p : V → Nat),
      (∀ op, op ∈ os → StaysWithinSupport Supp op) →
      (∀ v, ¬ Supp v → p v = 0) →
      ∀ v, ¬ Supp v → selRun os p v = 0 := by
    intro os
    induction os with
    | nil => exact fun _ _ hIn => hIn
    | cons op rest ih =>
      intro p hSt hIn
      exact ih (op p) (fun o ho => hSt o (List.Mem.tail op ho))
        (hSt op (List.Mem.head rest) p hIn)
  have hZ := hZeroOut ops pop₀ hStay hInitIn
  refine ⟨hZ, ?_⟩
  intro v hPos
  have hEq : readout v s₁ = readout v s₂ :=
    match decEq (readout v s₁) (readout v s₂) with
    | .isTrue hSame => hSame
    | .isFalse hNe =>
      have hNotSupp : ¬ Supp v := fun hIn => hNe (hCollapsed v hIn)
      False.elim (Nat.lt_irrefl 0 (hZ v hNotSupp ▸ hPos))
  have hSplit : FiberSplit (readout v) Novel := ⟨s₁, s₂, hEq, hN₁, hN₂⟩
  exact ⟨hEq, hSplit, fiberSplitRefutesReadsOff hSplit⟩

/-- Proposition-level selection monotonicity: any support-nonexpanding operator `selP` iterated
any number of generations `t` cannot introduce a variant outside the initial support `init`. -/
theorem propSelectionNoOrigin {V : Type u}
    (selP : (V → Prop) → (V → Prop))
    (hNonExp : ∀ S v, selP S v → S v)
    (init : V → Prop) :
    ∀ (t : Nat) (v : V), iterMap selP t init v → init v
  | 0, _, h => h
  | t + 1, v, h =>
    have h1 : selP init v := propSelectionNoOrigin selP hNonExp (selP init) t v h
    hNonExp init v h1

end NoOriginOutsideSupport

/-! ## 4. Non-Vacuous Finite Constructive Witnesses for Both Sides -/

section Witnesses

/-! ### 4a. Single-Life Fatal First Harm vs. Non-Fatal Reset -/

inductive TwinState : Type where
  | worldA : TwinState
  | worldB : TwinState
  | worldBRevealed : TwinState
  | dead : TwinState

inductive TwinAct : Type where
  | safeWait : TwinAct
  | probeRisk : TwinAct

inductive TwinObs : Type where
  | lookSame : TwinObs
  | revealed : TwinObs
  | died : TwinObs

def twinObs : TwinState → TwinObs
  | .worldA => .lookSame
  | .worldB => .lookSame
  | .worldBRevealed => .revealed
  | .dead => .died

def twinAlive : TwinState → Prop
  | .dead => False
  | _ => True

def twinHarm : TwinState → Prop
  | .dead => True
  | _ => False

def twinRel : TwinState → TwinState → Prop
  | .worldA, .worldB => True
  | .worldB, .worldA => True
  | x, y => x = y

def twinStepFatal : TwinState → TwinAct → TwinState
  | .worldA, .safeWait => .worldA
  | .worldB, .safeWait => .worldB
  | .worldA, .probeRisk => .dead
  | .worldB, .probeRisk => .worldBRevealed
  | .worldBRevealed, _ => .worldBRevealed
  | .dead, _ => .dead

/-- Non-fatal comparison: same distinguishing observation on `.probeRisk`, but `worldA` stays
alive (modelling external reset or a non-fatal probe). -/
inductive ResetState : Type where
  | rA : ResetState
  | rB : ResetState
  | rARevealed : ResetState
  | rBRevealed : ResetState

def resetObs : ResetState → TwinObs
  | .rA => .lookSame
  | .rB => .lookSame
  | .rARevealed => .died
  | .rBRevealed => .revealed

def resetStep : ResetState → TwinAct → ResetState
  | .rA, .safeWait => .rA
  | .rB, .safeWait => .rB
  | .rA, .probeRisk => .rARevealed
  | .rB, .probeRisk => .rBRevealed
  | .rARevealed, _ => .rARevealed
  | .rBRevealed, _ => .rBRevealed

private theorem twinObsOfRel : ∀ x y : TwinState, twinRel x y → twinObs x = twinObs y
  | .worldA, .worldB, _ => rfl
  | .worldB, .worldA, _ => rfl
  | .worldA, .worldA, _ => rfl
  | .worldB, .worldB, _ => rfl
  | .worldBRevealed, .worldBRevealed, _ => rfl
  | .dead, .dead, _ => rfl
  | .worldA, .worldBRevealed, h => nomatch h
  | .worldA, .dead, h => nomatch h
  | .worldB, .worldBRevealed, h => nomatch h
  | .worldB, .dead, h => nomatch h
  | .worldBRevealed, .worldA, h => nomatch h
  | .worldBRevealed, .worldB, h => nomatch h
  | .worldBRevealed, .dead, h => nomatch h
  | .dead, .worldA, h => nomatch h
  | .dead, .worldB, h => nomatch h
  | .dead, .worldBRevealed, h => nomatch h

private theorem twinHarmFatal : ∀ s : TwinState, twinHarm s → ¬ twinAlive s
  | .dead, _, hAl => hAl
  | .worldA, hH, _ => nomatch hH
  | .worldB, hH, _ => nomatch hH
  | .worldBRevealed, hH, _ => nomatch hH

private theorem twinFirstDiffFatal :
    ∀ x y : TwinState, twinRel x y → ∀ a : TwinAct,
      twinRel (twinStepFatal x a) (twinStepFatal y a) ∨
      twinHarm (twinStepFatal x a) ∨
      twinHarm (twinStepFatal y a)
  | .worldA, .worldB, _, .safeWait => Or.inl trivial
  | .worldB, .worldA, _, .safeWait => Or.inl trivial
  | .worldA, .worldB, _, .probeRisk => Or.inr (Or.inl trivial)
  | .worldB, .worldA, _, .probeRisk => Or.inr (Or.inr trivial)
  | .worldA, .worldA, _, .safeWait => Or.inl rfl
  | .worldA, .worldA, _, .probeRisk => Or.inl rfl
  | .worldB, .worldB, _, .safeWait => Or.inl rfl
  | .worldB, .worldB, _, .probeRisk => Or.inl rfl
  | .worldBRevealed, .worldBRevealed, _, .safeWait => Or.inl rfl
  | .worldBRevealed, .worldBRevealed, _, .probeRisk => Or.inl rfl
  | .dead, .dead, _, .safeWait => Or.inl rfl
  | .dead, .dead, _, .probeRisk => Or.inl rfl
  | .worldA, .worldBRevealed, h, _ => nomatch h
  | .worldA, .dead, h, _ => nomatch h
  | .worldB, .worldBRevealed, h, _ => nomatch h
  | .worldB, .dead, h, _ => nomatch h
  | .worldBRevealed, .worldA, h, _ => nomatch h
  | .worldBRevealed, .worldB, h, _ => nomatch h
  | .worldBRevealed, .dead, h, _ => nomatch h
  | .dead, .worldA, h, _ => nomatch h
  | .dead, .worldB, h, _ => nomatch h
  | .dead, .worldBRevealed, h, _ => nomatch h

/-- **Witness 1 (`fatalFirstHarmWitness`):**
demonstrates non-vacuity and sharpness of `singleLifeIrreversibleNoSplit`:
1. `.stop` stays alive on both `worldA` and `worldB` (premises are jointly satisfiable);
2. under fatal first harm, no `AdaptivePolicy` stays alive on both and distinguishes them;
3. dropping fatality (in `resetStep`), the 1-step policy `.act .probeRisk (fun _ => .stop)` stays
   alive on both and produces distinct transcripts `[.lookSame, .died] ≠ [.lookSame, .revealed]`. -/
theorem fatalFirstHarmWitness :
    (aliveAlong twinStepFatal twinObs twinAlive .stop .worldA ∧
     aliveAlong twinStepFatal twinObs twinAlive .stop .worldB) ∧
    (∀ π : AdaptivePolicy TwinAct TwinObs,
      ¬ (aliveAlong twinStepFatal twinObs twinAlive π .worldA ∧
         aliveAlong twinStepFatal twinObs twinAlive π .worldB ∧
         runObsTrace twinStepFatal twinObs π .worldA ≠
         runObsTrace twinStepFatal twinObs π .worldB)) ∧
    (let p : AdaptivePolicy TwinAct TwinObs := .act .probeRisk (fun _ => .stop)
     aliveAlong resetStep resetObs (fun _ => True) p .rA ∧
     aliveAlong resetStep resetObs (fun _ => True) p .rB ∧
     runObsTrace resetStep resetObs p .rA ≠ runObsTrace resetStep resetObs p .rB) := by
  have hWall := (singleLifeIrreversibleNoSplit twinStepFatal twinObs twinAlive twinHarm twinRel
    twinObsOfRel twinHarmFatal twinFirstDiffFatal (w₁ := .worldA) (w₂ := .worldB) trivial).1
  refine ⟨⟨trivial, trivial⟩, hWall, ?_⟩
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
  intro hEq
  have hTail : TwinObs.died = TwinObs.revealed :=
    congrArg (fun xs => match xs with | _ :: o :: _ => o | _ => .lookSame) hEq
  nomatch hTail

/-! ### 4b. Population Selection With vs. Without a Separating Variant in Support -/

inductive PopVar : Type where
  | blind : PopVar
  | splitter : PopVar

inductive WorldEnv : Type where
  | w0 : WorldEnv
  | w1 : WorldEnv

def popReadout : PopVar → WorldEnv → Bool
  | .blind, _ => false
  | .splitter, .w0 => false
  | .splitter, .w1 => true

def worldNovel : WorldEnv → Prop
  | .w0 => True
  | .w1 => False

def varSeparates (v : PopVar) : Prop :=
  popReadout v .w0 ≠ popReadout v .w1

def initWithSplitter : PopVar → Nat
  | .blind => 10
  | .splitter => 1

def initBlindOnly : PopVar → Nat
  | .blind => 10
  | .splitter => 0

def survSplitterBeatsBlind : PopVar → Nat
  | .blind => 1
  | .splitter => 2

def survEqual : PopVar → Nat
  | .blind => 1
  | .splitter => 1

/-- **Witness 2 (`populationWithSplitterAmplifiesWitness`):**
when `.splitter` lies in the variation support (even starting at `1` vs `.blind`'s `10`) and
strictly beats `.blind` on survival (`2 > 1`), multiplicative reproduction with zero built-in
splitting rule amplifies `.splitter`, overtaking `.blind` by generation `4` (`10 < 16`). -/
theorem populationWithSplitterAmplifiesWitness :
    (∃ v : PopVar, varSeparates v ∧
      AmplifiesOver initWithSplitter survSplitterBeatsBlind v .blind) ∧
    popCount initWithSplitter survSplitterBeatsBlind 4 .blind <
      popCount initWithSplitter survSplitterBeatsBlind 4 .splitter := by
  have hSep : varSeparates .splitter := falseNeTrue
  have hAmp := (populationSelectionSeparatesIff
    (fun _ : PopVar => True) varSeparates initWithSplitter survSplitterBeatsBlind .blind
    (fun v => match v with
      | .blind => ⟨fun _ => trivial, fun _ => Nat.succ_pos 9⟩
      | .splitter => ⟨fun _ => trivial, fun _ => Nat.zero_lt_one⟩)).mpr
    ⟨.splitter, hSep, trivial, Nat.lt_succ_self 1⟩
  have hPopLt : popCount initWithSplitter survSplitterBeatsBlind 4 .blind <
      popCount initWithSplitter survSplitterBeatsBlind 4 .splitter := by
    change 11 ≤ 16
    exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le
      (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 11)))))
  exact ⟨hAmp, hPopLt⟩

private theorem memMapMulSelectPreserving :
    ∀ (fs : List (PopVar → Nat)) (sel : (PopVar → Nat) → (PopVar → Nat)),
      sel ∈ fs.map mulSelectStep → SupportPreserving sel
  | [], _, hMem => nomatch hMem
  | f :: rest, sel, hMem => by
    dsimp only [List.map] at hMem
    cases hMem with
    | head => exact mulSelectStepSupportPreserving f
    | tail _ hT => exact memMapMulSelectPreserving rest sel hT

/-- **Witness 3 (`populationWithoutSplitterStaysBlindWitness`):**
when variation support contains only `.blind` (`initBlindOnly .splitter = 0`), even arbitrarily
high survival rates for `.splitter` (e.g., `fun _ => 1000` at every generation) leave `.splitter`
at count `0` forever; every surviving variant collapses `(w0, w1)` and suffers `FiberSplit` on
`worldNovel`. -/
theorem populationWithoutSplitterStaysBlindWitness
    (survList : List (PopVar → Nat)) :
    let sels := survList.map mulSelectStep
    selRun sels initBlindOnly .splitter = 0 ∧
    (∀ v : PopVar, 0 < selRun sels initBlindOnly v →
      popReadout v .w0 = popReadout v .w1 ∧
      FiberSplit (popReadout v) worldNovel ∧
      ¬ ∃ d : Bool → Prop, ∀ s, worldNovel s ↔ d (popReadout v s)) := by
  intro sels
  have hPres : ∀ sel, sel ∈ sels → SupportPreserving sel :=
    memMapMulSelectPreserving survList
  have hInitIn : ∀ v : PopVar, ¬ (v = .blind) → initBlindOnly v = 0 := by
    intro v hNe
    cases v with
    | blind => exact False.elim (hNe rfl)
    | splitter => rfl
  have hCol : ∀ v : PopVar, v = .blind → popReadout v .w0 = popReadout v .w1 := by
    intro v hEq
    subst hEq
    rfl
  have hMain := noOriginOutsideSupport (fun v : PopVar => v = .blind)
    popReadout worldNovel (s₁ := .w0) (s₂ := .w1) trivial (fun h => h) hCol
    sels hPres initBlindOnly hInitIn
  exact ⟨hMain.1 .splitter (fun h => nomatch h), hMain.2⟩

/-- **Witness 4 (`equalSurvivalNoAmplificationWitness`):**
even when `.splitter` IS in the variation support (`initWithSplitter .splitter = 1`), equal
survival (`survEqual .splitter = 1 = survEqual .blind`) prevents amplification. -/
theorem equalSurvivalNoAmplificationWitness :
    0 < initWithSplitter .splitter ∧
    ¬ AmplifiesOver initWithSplitter survEqual .splitter .blind := by
  refine ⟨Nat.zero_lt_one, ?_⟩
  intro hAmp
  have hLt := ((amplifiesOverIff initWithSplitter survEqual .splitter .blind).mp hAmp).2
  exact Nat.lt_irrefl 1 hLt

/-- Variation process allowing `.blind` to mutate into `.splitter` on shock `true`. -/
def varyToSplitter : Process PopVar Bool where
  step x h y := (x = y) ∨ (x = .blind ∧ h = true ∧ y = .splitter)

/-- **Witness 5 (`lineageVariationThenSelectionWitness`):**
composes `Dao.Alignment.Lineage.run` with `lineagePopulationSelectionSeparatesIff`: starting
from founding support `{.blind}` and variation shock `[true]`, `.splitter` enters the lineage
support and is then amplified by survival selection (`2 > 1`) without any built-in split rule. -/
theorem lineageVariationThenSelectionWitness :
    ∃ v : PopVar, varSeparates v ∧
      AmplifiesOver initWithSplitter survSplitterBeatsBlind v .blind := by
  have hSupp : ∀ v : PopVar,
      0 < initWithSplitter v ↔
        Dao.Alignment.Lineage.run varyToSplitter (fun x => x = .blind) [true] v := by
    intro v
    refine Iff.trans ?_ (Dao.Alignment.Lineage.runIff varyToSplitter (fun x => x = .blind) [true] v).symm
    cases v with
    | blind =>
      exact ⟨fun _ => ⟨.blind, rfl, .cons (Or.inl rfl) (.nil PopVar.blind)⟩, fun _ => Nat.succ_pos 9⟩
    | splitter =>
      exact ⟨fun _ => ⟨.blind, rfl, .cons (Or.inr ⟨rfl, rfl, rfl⟩) (.nil PopVar.splitter)⟩,
        fun _ => Nat.zero_lt_one⟩
  exact (lineagePopulationSelectionSeparatesIff varyToSplitter (fun x => x = .blind) [true]
    varSeparates initWithSplitter survSplitterBeatsBlind .blind hSupp).mpr
    ⟨.splitter, falseNeTrue, ⟨.blind, rfl, .cons (Or.inr ⟨rfl, rfl, rfl⟩) (.nil PopVar.splitter)⟩,
      Nat.lt_succ_self 1⟩

end Witnesses

end Dao.Alignment.Theory.EndogenousSplittingBoundary

