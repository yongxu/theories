import Init
import Becoming.Kernel.Modal

/-!
# Universal Proofs of the Four Emergent Insights (`OpenOperatorsFullPicture.FourInsightsGeneral`)

AI-written (Row `LD3`, 7 December 2026). Pure `0`-axiom (`[]`), `Init` + `Becoming.Kernel.Modal`
formalization lifting the four structural insights discovered by coupling `LD1` (`如`) and `LD2`
(`Route A × Route B`) to arbitrary parameter-general theorems across finite and abstract carriers:

1. **Insight 1 (`兆 ↔ 疑` Universal Duality & Anti-Flattening):**
   - `precursor_implies_coarse_doubt`: any `CoarsePrecursorSplit obs Precursor sCalm sWarn` induces
     an explicit observation-fiber split (`疑`).
   - `flattening_doubt_blinds_precursor`: every flattening `flat : S → F` factoring through `obs`
     cannot host a sound-and-complete precursor detector (`Becoming.Kernel.Modal.agree_refutes_closed_cert`).
   - `residual_channel_restores_precursor_separation`: pairing `obs` with an independent residual
     channel separating `sCalm` and `sWarn` breaks the collision.
2. **Insight 2 (Surface-Equivalent / History-Inequivalent Learning & Secondary Fragility):**
   - `future_accuracy_blind_to_scar_bifurcation`: two `HistoryTrajectory` records sharing identical
     future `surfaceAcc` traces (`∀ t, h₁.surfaceAcc t = h₂.surfaceAcc t`) while splitting on
     `scar = 0` vs `1 ≤ scar` refute every surface-closed certificate.
   - `scar_strictly_lowers_secondary_threshold`: for arbitrary `baseResilience` and `1 ≤ scar ≤ baseResilience`,
     the reduced shock `baseResilience - scar` stays strictly below `baseResilience` yet breaks the
     scarred threshold.
3. **Insight 3 (Exact Sharpness of Competing Clocks):**
   - `competing_clocks_exact_threshold`: characterizes the exact deadline biconditional
     `ltBool (warnLoad + (waitDelay + probeTime)) (warnLoad + leadSteps) = true ↔ waitDelay + probeTime < leadSteps`,
     along with explicit safe and collapse boundary corollaries.
4. **Insight 4 (Double-Open Pillar `如 × 未` Anti-Premature-Closure):**
   - `closing_either_ru_or_wei_refutes_soundness` & `double_open_ru_wei_preserves_soundness`:
     separates keeping both modal frontier (`如`) and temporal frontier (`未`) open from premature
     closure on either axis.
5. **Non-Entailments (`验 ⊭`, `独 ⊭`):**
   - `four_insights_finite_prefix_undecided` and `four_insights_not_entails_normative`.
-/

namespace OpenOperatorsFullPicture.FourInsightsGeneral

open Becoming.Kernel.Modal

/-! ## Shared `0`-Axiom `Init`-Only Arithmetic & Iteration Helpers -/

/-- Structural strict-less-than Boolean predicate (`0`-axiom `Init`-only helper). -/
def ltBool : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => ltBool a b

theorem ltBool_of_lt : ∀ a b : Nat, a < b → ltBool a b = true
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => ltBool_of_lt a b (Nat.lt_of_succ_lt_succ h)

theorem ltBool_to_lt : ∀ a b : Nat, ltBool a b = true → a < b
  | 0, 0, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | a + 1, b + 1, h => Nat.succ_lt_succ (ltBool_to_lt a b h)

theorem ltBool_self : ∀ n : Nat, ltBool n n = false
  | 0 => rfl
  | n + 1 => ltBool_self n

theorem ltBool_false_of_le : ∀ b a : Nat, b ≤ a → ltBool a b = false
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | b + 1, a + 1, h => ltBool_false_of_le b a (Nat.le_of_succ_le_succ h)

theorem nat_lt_of_add_lt_add_left : ∀ w a b : Nat, w + a < w + b → a < b
  | 0, a, b, h => by
    have h' : a < b := (Nat.zero_add a) ▸ (Nat.zero_add b) ▸ h
    exact h'
  | w + 1, a, b, h => by
    rw [Nat.succ_add w a, Nat.succ_add w b] at h
    exact nat_lt_of_add_lt_add_left w a b (Nat.lt_of_succ_lt_succ h)

theorem nat_sub_lt_of_pos_le : ∀ b s : Nat, 1 ≤ s → s ≤ b → b - s < b
  | 0, 0, hPos, _ => absurd hPos (Nat.not_succ_le_zero 0)
  | 0, _ + 1, _, hLe => absurd hLe (Nat.not_succ_le_zero _)
  | b + 1, 0, hPos, _ => absurd hPos (Nat.not_succ_le_zero 0)
  | b + 1, s + 1, _, hLe => by
    have hEq : (b + 1) - (s + 1) = b - s := Nat.succ_sub_succ b s
    rw [hEq]
    exact Nat.lt_of_le_of_lt (Nat.sub_le b s) (Nat.lt_succ_self b)

/-- Generic step iteration helper. -/
def iterStep {α : Type} (step : α → α) : Nat → α → α
  | 0, st => st
  | n + 1, st => iterStep step n (step st)

theorem iterStep_add {α : Type} (step : α → α) (a : Nat) :
    ∀ (b : Nat) (st : α), iterStep step (a + b) st = iterStep step a (iterStep step b st)
  | 0, _ => rfl
  | b + 1, st => iterStep_add step a b (step st)

/-! ## Part 1: Insight 1 (`兆 ↔ 疑` Universal Duality & Anti-Flattening) -/

/-- Coarse observation splits on hidden precursor state (`obs sCalm = obs sWarn` while
`¬ Precursor sCalm` and `Precursor sWarn`). -/
def CoarsePrecursorSplit {S O : Type} (obs : S → O) (Precursor : S → Prop)
    (sCalm sWarn : S) : Prop :=
  obs sCalm = obs sWarn ∧ ¬ Precursor sCalm ∧ Precursor sWarn

/-- An observation fiber exhibits epistemological doubt (`疑`) whenever two same-`obs` states
disagree on `P`. -/
def CoarseDoubt {S O : Type} (obs : S → O) (P : S → Prop) (s : S) : Prop :=
  ∃ s₁ s₂, obs s = obs s₁ ∧ obs s = obs s₂ ∧ ¬ P s₁ ∧ P s₂

/-- **Insight 1A (`precursor_implies_coarse_doubt`):**
Any coarse-indistinguishable precursor pair creates genuine `疑` on the warning state's fiber. -/
theorem precursor_implies_coarse_doubt {S O : Type} (obs : S → O) (Precursor : S → Prop)
    {sCalm sWarn : S} (hSplit : CoarsePrecursorSplit obs Precursor sCalm sWarn) :
    CoarseDoubt obs Precursor sWarn :=
  ⟨sCalm, sWarn, hSplit.1.symm, rfl, hSplit.2.1, hSplit.2.2⟩

/-- **Insight 1B (`flattening_doubt_blinds_precursor`):**
Any downstream flattening `flat : S → F` factoring through `obs` blinds every `flat`-closed
precursor detector (`Becoming.Kernel.Modal.agree_refutes_closed_cert`). -/
theorem flattening_doubt_blinds_precursor {S O F : Type} (obs : S → O) (flat : S → F)
    (Precursor : S → Prop) {sCalm sWarn : S}
    (hFactor : ∀ x y, obs x = obs y → flat x = flat y)
    (hSplit : CoarsePrecursorSplit obs Precursor sCalm sWarn)
    (det : S → Prop) (hClosed : Closed (fun x y => flat x = flat y) det) :
    ¬ ((∀ u, Precursor u → det u) ∧ (∀ u, det u → Precursor u)) :=
  (agree_refutes_closed_cert (Agree := fun x y => flat x = flat y) (PropU := Precursor)
    (u₁ := sWarn) (u₂ := sCalm)
    (hFactor sWarn sCalm hSplit.1.symm) hSplit.2.2 hSplit.2.1 det hClosed).2.2

/-- **Insight 1C (`residual_channel_restores_precursor_separation`):**
Refining coarse readout `obs` with an independent residual witness separating `sCalm` and `sWarn`
eliminates the fiber collision. -/
theorem residual_channel_restores_precursor_separation {S O R : Type}
    (obs : S → O) (res : S → R) {sCalm sWarn : S} (hDiff : res sCalm ≠ res sWarn) :
    (fun s => (obs s, res s)) sCalm ≠ (fun s => (obs s, res s)) sWarn :=
  fun hPair => hDiff (congrArg Prod.snd hPair)

/-! ## Part 2: Insight 2 (Surface-Equivalent / History-Inequivalent Learning & Secondary Fragility) -/

set_option genInjectivity false in
/-- Trajectory record pairing observable future `surfaceAcc` with accumulated irreversible `scar`
and baseline shock resilience `baseResilience`. -/
structure HistoryTrajectory where
  surfaceAcc : Nat → Bool
  scar : Nat
  baseResilience : Nat

def SurfaceTrajAgree (a b : HistoryTrajectory) : Prop :=
  ∀ t : Nat, a.surfaceAcc t = b.surfaceAcc t

def TrulyUnscarredTraj (h : HistoryTrajectory) : Prop :=
  h.scar = 0

/-- **Insight 2A (`future_accuracy_blind_to_scar_bifurcation`):**
Whenever two trajectories have identical future accuracy curves yet split on `scar = 0` vs `1 ≤ scar`,
no certificate closed under `SurfaceTrajAgree` can separate unscarred from scarred histories. -/
theorem future_accuracy_blind_to_scar_bifurcation (h₁ h₂ : HistoryTrajectory)
    (hSame : SurfaceTrajAgree h₁ h₂) (hClean : h₁.scar = 0) (hScar : 1 ≤ h₂.scar)
    (cert : HistoryTrajectory → Prop) (hClosed : Closed SurfaceTrajAgree cert) :
    ¬ ((∀ u, TrulyUnscarredTraj u → cert u) ∧ (∀ u, cert u → TrulyUnscarredTraj u)) :=
  (agree_refutes_closed_cert (Agree := SurfaceTrajAgree) (PropU := TrulyUnscarredTraj)
    hSame hClean (fun hZ => Nat.not_succ_le_zero 0 (Nat.le_trans hScar (Nat.le_of_eq hZ))) cert hClosed).2.2

/-- **Insight 2B (`scar_strictly_lowers_secondary_threshold`):**
For any positive scar count `1 ≤ scar ≤ baseResilience`, the critical shock `baseResilience - scar`
stays strictly safe under the unscarred baseline (`shock < baseResilience`) yet meets or exceeds
the scarred resilience limit (`baseResilience - scar ≤ shock`). -/
theorem scar_strictly_lowers_secondary_threshold (baseResilience scar : Nat)
    (hPos : 1 ≤ scar) (hBound : scar ≤ baseResilience) :
    let shock := baseResilience - scar
    shock < baseResilience ∧ baseResilience - scar ≤ shock :=
  ⟨nat_sub_lt_of_pos_le baseResilience scar hPos hBound, Nat.le_refl _⟩

/-! ## Part 3: Insight 3 (Exact Sharpness of Competing Clocks) -/

/-- **Insight 3 (`competing_clocks_exact_threshold`):**
Proves the exact biconditional separating sub-lead adaptation from collapse across arbitrary base
load `warnLoad`, lead margin `leadSteps`, wait delay `waitDelay`, and probe time `probeTime`. -/
theorem competing_clocks_exact_threshold (warnLoad leadSteps waitDelay probeTime : Nat) :
    ltBool (warnLoad + (waitDelay + probeTime)) (warnLoad + leadSteps) = true ↔
      waitDelay + probeTime < leadSteps :=
  ⟨fun h => nat_lt_of_add_lt_add_left warnLoad (waitDelay + probeTime) leadSteps (ltBool_to_lt _ _ h),
   fun h => ltBool_of_lt _ _ (Nat.add_lt_add_left h warnLoad)⟩

theorem competing_clocks_safe_below_lead (warnLoad leadSteps waitDelay probeTime : Nat)
    (hFast : waitDelay + probeTime < leadSteps) :
    ltBool (warnLoad + (waitDelay + probeTime)) (warnLoad + leadSteps) = true :=
  (competing_clocks_exact_threshold warnLoad leadSteps waitDelay probeTime).mpr hFast

theorem competing_clocks_collapse_at_or_above_lead (warnLoad leadSteps waitDelay probeTime : Nat)
    (hLate : leadSteps ≤ waitDelay + probeTime) :
    ltBool (warnLoad + (waitDelay + probeTime)) (warnLoad + leadSteps) = false :=
  ltBool_false_of_le (warnLoad + leadSteps) (warnLoad + (waitDelay + probeTime))
    (Nat.add_le_add_left hLate warnLoad)

/-! ## Part 4: Insight 4 (Double-Open Pillar `如 × 未` Anti-Premature-Closure) -/

/-- **Insight 4A (`closing_either_ru_or_wei_refutes_soundness`):**
Prematurely closing the modal analogy (`如`) refutes every closed certificate across a split pair,
while prematurely closing temporal `未` (`∀ t, ¬ arr t`) contradicts delayed arrival `arr T`. -/
theorem closing_either_ru_or_wei_refutes_soundness {S : Type} {ModalAgree : S → S → Prop}
    {Valid : S → Prop} {u₁ u₂ : S} (hMAgree : ModalAgree u₁ u₂)
    (hYes : Valid u₁) (hNo : ¬ Valid u₂)
    (cert : S → Prop) (hClosed : Closed ModalAgree cert)
    {arr : Nat → Prop} {T : Nat} (hArrT : arr T) :
    ¬ ((∀ u, Valid u → cert u) ∧ (∀ u, cert u → Valid u)) ∧
    ¬ (∀ t, ¬ arr t) :=
  ⟨(agree_refutes_closed_cert (Agree := ModalAgree) (PropU := Valid)
      hMAgree hYes hNo cert hClosed).2.2,
   fun hNever => hNever T hArrT⟩

/-- Open time-bounded invariance (`未` up to `T`). -/
def OpenHorizonNotYet (arr : Nat → Prop) (T : Nat) : Prop :=
  ∀ t, t ≤ T → ¬ arr t

/-- **Insight 4B (`double_open_ru_wei_preserves_soundness`):**
Leaving modal frontier unmerged (`∀ s, Core s → Valid s`) and temporal horizon open (`OpenHorizonNotYet`)
preserves soundness on both axes simultaneously. -/
theorem double_open_ru_wei_preserves_soundness {S : Type} (Core Valid : S → Prop)
    (hModalSound : ∀ s, Core s → Valid s) {arr : Nat → Prop} {T : Nat}
    (hNotYet : OpenHorizonNotYet arr T) :
    (∀ s, Core s → Valid s) ∧ ∀ t, t ≤ T → ¬ arr t :=
  ⟨hModalSound, hNotYet⟩

/-! ## Part 5: Non-Entailments (`验 ⊭`, `独 ⊭`) -/

/-- Model–World Boundary (`验 ⊭`): `N` finite agreed steps never certify permanent safety at `N`. -/
theorem four_insights_finite_prefix_undecided (N : Nat) :
    ∃ (trA trB : Nat → Bool),
      (∀ t, t < N → trA t = trB t) ∧ trA N = true ∧ trB N = false :=
  ⟨fun _ => true, fun t => ltBool t N, fun t ht => (ltBool_of_lt t N ht).symm, rfl, ltBool_self N⟩

set_option genInjectivity false in
/-- Configuration record for evaluative independence (`独 ⊭`). -/
structure FourInsightsRecord where
  leadMargin : Nat
  residualChannels : Nat
  keepsRuOpen : Bool
  keepsWeiOpen : Bool

def FourInsightsDynamics (d : FourInsightsRecord) : Prop :=
  (1 ≤ d.leadMargin ∧ 1 ≤ d.residualChannels) ∧
    (d.keepsRuOpen = true ∧ d.keepsWeiOpen = true)

def fourInsightsWithEval (d : FourInsightsRecord) (_eval : Bool) : Prop :=
  FourInsightsDynamics d

/-- Is–Ought Boundary (`独 ⊭`): universal discovery/phase laws remain parameter-independent of
normative evaluation (`Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep`). -/
theorem four_insights_not_entails_normative :
    ∀ Norm : FourInsightsRecord → Bool → Prop,
      (∃ d, FourInsightsDynamics d ∧ ¬ Norm d true ∧ Norm d false) →
      ¬ ∀ d eval, fourInsightsWithEval d eval → Norm d eval := by
  intro Norm ⟨d, hDyn, hFail, _⟩
  exact (paramIndep_of_dynamics (V := Bool) FourInsightsDynamics).cannot_entail_dep
    (v := false) (v₀ := true) hDyn hFail

end OpenOperatorsFullPicture.FourInsightsGeneral
