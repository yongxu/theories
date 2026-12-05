import Becoming.Kernel.Modal
import Becoming.ScopeDynamics
import OpenCarrierEmergence.CarrierDynamics
import OpenCarrierEmergence.MultiAgentHistory
import OpenCarrierEmergence.RenewalRichness

/-!
# Pillar D — Open-Carrier Metaethical Firewall and One-Way Dependent Wall (`OpenCarrierEmergence.Firewall`)

Pure `0`-axiom, `Init`-only firewall layer depending only on `Becoming.Kernel.Modal`,
`Becoming.ScopeDynamics`, and `OpenCarrierEmergence.{CarrierDynamics,MultiAgentHistory,
RenewalRichness}` (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`,
`0` `sorry`, `0` warnings).

## What this module establishes
1. **Concrete `Type 0` Open-Carrier Run-Code Family (`OpenRunCode Form Cond`):**
   - Keeps carrier families `Form Cond : Nat → Type` external so `OpenRunCode Form Cond : Type`
     sits cleanly in `Type 0`, composing directly with BOTH
     `Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep` and
     `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted`.
2. **Pointwise One-Way Newborn Dependent Wall (`oneWay_newborn_dependent_zero_forever`):**
   - Any newborn lineage with zero active parents at birth and zero return feedback along its
     entire downstream ancestry stays at `posAt = 0` and `liveScopeAt = false` forever under the
     EXACT same score-update rules that activate a returning newborn (`returning_vs_oneWay_newborn_split`).
3. **Dual Non-Entailment Walls + Mixed Trade-Off Independence (`open_carrier_emergence_non_entailment`):**
   - Instance-dependent non-entailment `¬ ∀ d v, OpenDynamicsLaw d v → OpenUnrestricted d v` via
     `Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep`.
   - Global non-entailment `¬ ∀ d sig, scopeLaw d → Becoming.Unrestricted sig` via
     `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted`.
   - Mixed renewal-vs-richness trade-off non-entailment: no satisfiable dynamics-only law entails
     either positive-weight resolution between `(surplus = 2, richness = 1)` (`mixedProfileA`) and
     `(surplus = 1, richness = 2)` (`mixedProfileB`).
-/

namespace OpenCarrierEmergence

open Becoming
open Becoming.Kernel.Modal

/-! ## 1. Concrete `Type 0` Run-Code Family and Open Standing -/

set_option genInjectivity false in
/-- Concrete `Type 0` open-carrier dynamical run code parameterized externally by `Form Cond : Nat → Type`. -/
structure OpenRunCode (Form Cond : Nat → Type) : Type where
  web : OpenCarrierWeb Form Cond
  initPos : Form 0 → Nat
  measuredReturn : ∀ t, Form t → Nat
  baseReturn : ∀ t, Form t → Nat
  stepGain : Nat
  threshold : Nat

namespace OpenRunCode

variable {Form Cond : Nat → Type}

/-- Feedback indicator derived from measured vs baseline return. -/
def feedback (d : OpenRunCode Form Cond) (t : Nat) (g : Form (t + 1)) : Bool :=
  measuredFeedback d.measuredReturn d.baseReturn t g

/-- Score trajectory of `d` under deterministic parent-max transport + feedback reinforcement. -/
def posAt (d : OpenRunCode Form Cond) : ∀ t, Form t → Nat :=
  OpenCarrierEmergence.posAt d.web d.initPos d.feedback d.stepGain

/-- Live-scope activation trajectory of `d`. -/
def liveScopeAt (d : OpenRunCode Form Cond) : ∀ t, Form t → Bool :=
  OpenCarrierEmergence.liveScopeAt d.web d.initPos d.feedback d.stepGain d.threshold

end OpenRunCode

/-- Evaluative standing over time-varying open-carrier slices from standpoints `Pos`. -/
abbrev OpenStanding (Pos : Type) (Form : Nat → Type) : Type :=
  Pos → ∀ t, Form t → Prop

/-- Instance-dependent unrestricted open standing: every standpoint accords standing to every
active formation of `d.web` at every step. -/
def OpenUnrestricted {Pos : Type} {Form Cond : Nat → Type}
    (d : OpenRunCode Form Cond) (sig : OpenStanding Pos Form) : Prop :=
  ∀ p t f, d.web.Active t f → sig p t f

/-! ## 2. Pointwise One-Way Newborn Dependent Wall -/

set_option genInjectivity false in
/-- A newborn lineage born at `tBirth + 1` that never receives positive return feedback and whose
active parents remain closed inside the lineage (never merging with a returning branch). -/
structure OneWayNewbornLineage {Form Cond : Nat → Type}
    (d : OpenRunCode Form Cond) (tBirth : Nat) (onLin : ∀ t, Form t → Prop) : Prop where
  birthStep : ∀ g, onLin (tBirth + 1) g → d.web.IsBirth tBirth g ∧ d.feedback tBirth g = false
  closedDown : ∀ k g, onLin (tBirth + 1 + (k + 1)) g →
    d.feedback (tBirth + 1 + k) g = false ∧
    ∀ p, p ∈ d.web.parentsOf (tBirth + 1 + k) g → onLin (tBirth + 1 + k) p

/-- **Pointwise One-Way Newborn Dependent Wall (`oneWay_newborn_dependent_zero_forever`):**
Every member of a `OneWayNewbornLineage` stays at `posAt = 0` and `liveScopeAt = false` for all
future steps `tBirth + 1 + k`. -/
theorem oneWay_newborn_dependent_zero_forever {Form Cond : Nat → Type}
    {d : OpenRunCode Form Cond} {tBirth : Nat} {onLin : ∀ t, Form t → Prop}
    (hOneWay : OneWayNewbornLineage d tBirth onLin) :
    ∀ k g, onLin (tBirth + 1 + k) g →
      d.posAt (tBirth + 1 + k) g = 0 ∧ d.liveScopeAt (tBirth + 1 + k) g = false
  | 0, g, hg =>
    match hOneWay.birthStep g hg with
    | ⟨hBirth, hNoFb⟩ =>
      ⟨posAt_birth_no_feedback d.web d.initPos d.feedback d.stepGain hBirth hNoFb,
       liveScopeAt_birth_no_feedback d.web d.initPos d.feedback d.stepGain d.threshold hBirth hNoFb⟩
  | k + 1, g, hg => by
    match hOneWay.closedDown k g hg with
    | ⟨hNoFb, hPars⟩ =>
      have hParZero :
          CoreHelpers.foldNatMax (d.web.parentsOf (tBirth + 1 + k) g) (d.posAt (tBirth + 1 + k)) = 0 :=
        CoreHelpers.foldNatMax_eq_zero fun p hp =>
          (oneWay_newborn_dependent_zero_forever hOneWay k p (hPars p hp)).1
      have hPosZero : d.posAt (tBirth + 1 + (k + 1)) g = 0 := by
        show CoreHelpers.foldNatMax (d.web.parentsOf (tBirth + 1 + k) g)
            (d.posAt (tBirth + 1 + k)) + cond (d.feedback (tBirth + 1 + k) g) d.stepGain 0 = 0
        rw [hParZero, hNoFb]
        rfl
      have hScopeFalse : d.liveScopeAt (tBirth + 1 + (k + 1)) g = false := by
        show Nat.blt d.threshold (d.posAt (tBirth + 1 + (k + 1)) g) = false
        rw [hPosZero]
        exact CoreHelpers.natBlt_false_iff.mpr (Nat.zero_le d.threshold)
      exact ⟨hPosZero, hScopeFalse⟩

/-- **Same-Rule Returning vs One-Way Newborn Split (`returning_vs_oneWay_newborn_split`):**
Inside the exact same `OpenRunCode d`, a returning newborn receiving `JointReturnAboveBase` with
`d.threshold < d.stepGain` activates (`liveScopeAt = true`), while every one-way newborn dependent
stays `posAt = 0, liveScopeAt = false` forever. -/
theorem returning_vs_oneWay_newborn_split {Form Cond : Nat → Type}
    {d : OpenRunCode Form Cond} {tBirth tRet : Nat}
    {onLin : ∀ t, Form t → Prop} (hOneWay : OneWayNewbornLineage d tBirth onLin)
    {r : Form (tRet + 1)} (hRet : JointReturnAboveBase d.measuredReturn d.baseReturn tRet r)
    (hThresh : d.threshold < d.stepGain) :
    (∀ k g, onLin (tBirth + 1 + k) g →
      d.posAt (tBirth + 1 + k) g = 0 ∧ d.liveScopeAt (tBirth + 1 + k) g = false) ∧
    (d.threshold < d.posAt (tRet + 1) r ∧ d.liveScopeAt (tRet + 1) r = true) := by
  have hLive : d.liveScopeAt (tRet + 1) r = true :=
    liveScopeAt_of_jointReturn d.web d.initPos d.measuredReturn d.baseReturn hRet hThresh
  exact ⟨oneWay_newborn_dependent_zero_forever hOneWay,
         (liveScopeAt_true_iff d.web d.initPos d.feedback d.stepGain d.threshold (tRet + 1) r).mp hLive,
         hLive⟩

/-! ## 3. Mixed Renewal-vs-Richness Trade-Off Non-Entailment -/

/-- Positive-weight preference asserting `w` ranks `mixedProfileA` `(2, 1)` strictly above
`mixedProfileB` `(1, 2)`. -/
def PositiveWeightPrefersA (w : Nat × Nat) : Prop :=
  0 < w.1 ∧ 0 < w.2 → LinearWeightsRankHigher w.1 w.2 mixedProfileB mixedProfileA 0

/-- Positive-weight preference asserting `w` ranks `mixedProfileB` `(1, 2)` strictly above
`mixedProfileA` `(2, 1)`. -/
def PositiveWeightPrefersB (w : Nat × Nat) : Prop :=
  0 < w.1 ∧ 0 < w.2 → LinearWeightsRankHigher w.1 w.2 mixedProfileA mixedProfileB 0

/-- Weight `(1, 2)` is positive and refutes `PositiveWeightPrefersA`. -/
theorem weight12_refutes_prefersA : ¬ PositiveWeightPrefersA (1, 2) := fun hPref =>
  Nat.not_lt_of_le (by decide : 8 ≤ 9) (by show 9 < 8; exact hPref ⟨Nat.zero_lt_one, by decide⟩)

/-- Weight `(2, 1)` is positive and refutes `PositiveWeightPrefersB`. -/
theorem weight21_refutes_prefersB : ¬ PositiveWeightPrefersB (2, 1) := fun hPref =>
  Nat.not_lt_of_le (by decide : 12 ≤ 13) (by show 13 < 12; exact hPref ⟨by decide, Nat.zero_lt_one⟩)

/-- Neither positive-weight resolution of the mixed `(2, 1)` vs `(1, 2)` trade-off is entailed
by any satisfiable dynamics-only law on `D`. -/
theorem mixed_tradeoff_resolution_unentailed {D : Type} (dynLaw : D → Prop)
    {d : D} (hHolds : dynLaw d) :
    ¬ (∀ d' (w : Nat × Nat), dynLaw d' → PositiveWeightPrefersA w) ∧
    ¬ (∀ d' (w : Nat × Nat), dynLaw d' → PositiveWeightPrefersB w) :=
  ⟨(paramIndep_of_dynamics (V := Nat × Nat) dynLaw).cannot_entail
      (Target := PositiveWeightPrefersA) (v := (2, 1)) hHolds
      (v₀ := (1, 2)) weight12_refutes_prefersA,
   (paramIndep_of_dynamics (V := Nat × Nat) dynLaw).cannot_entail
      (Target := PositiveWeightPrefersB) (v := (1, 2)) hHolds
      (v₀ := (2, 1)) weight21_refutes_prefersB⟩

/-! ## 4. Flagship Pillar D Theorem (`open_carrier_emergence_non_entailment`) -/

/-- **Pillar D Flagship Firewall Theorem (`open_carrier_emergence_non_entailment`, `0` axioms):**
On concrete `Type 0` open-carrier run codes `OpenRunCode Form Cond`:
1. **Pointwise one-way newborn dependent wall:** under the exact same update rules that activate
   a returning newborn `r`, every member of a one-way newborn dependent lineage stays at
   `posAt = 0, liveScopeAt = false` forever.
2. **Instance-dependent non-entailment (`Kernel.Modal.ParamIndep.cannot_entail_dep`):** no
   satisfiable `ParamIndep` open-dynamics law entails `OpenUnrestricted`.
3. **Global non-entailment (`ScopeDynamics.scopeLaw_cannot_entail_unrestricted`):** no
   satisfiable dynamics-only `scopeLaw` entails `Becoming.Unrestricted`.
4. **Mixed trade-off non-entailment:** no satisfiable dynamics-only `scopeLaw` entails either
   positive-weight resolution between mixed profiles `(surplus = 2, richness = 1)` and
   `(surplus = 1, richness = 2)`. -/
theorem open_carrier_emergence_non_entailment {Pos F : Type} {Form Cond : Nat → Type}
    (OpenDynamicsLaw : OpenRunCode Form Cond → OpenStanding Pos Form → Prop)
    (hInd : ParamIndep OpenDynamicsLaw)
    (scopeLaw : OpenRunCode Form Cond → Prop)
    {d : OpenRunCode Form Cond} {v : OpenStanding Pos Form}
    (hOpenHolds : OpenDynamicsLaw d v) (hScopeHolds : scopeLaw d)
    (p₀ : Pos) (f₀ : F) {t₀ : Nat} {g₀ : Form t₀} (hg₀ : d.web.Active t₀ g₀)
    {tBirth tRet : Nat} {onLin : ∀ t, Form t → Prop}
    (hOneWay : OneWayNewbornLineage d tBirth onLin)
    {r : Form (tRet + 1)} (hRet : JointReturnAboveBase d.measuredReturn d.baseReturn tRet r)
    (hThresh : d.threshold < d.stepGain) :
    ((∀ k g, onLin (tBirth + 1 + k) g →
        d.posAt (tBirth + 1 + k) g = 0 ∧ d.liveScopeAt (tBirth + 1 + k) g = false) ∧
     (d.threshold < d.posAt (tRet + 1) r ∧ d.liveScopeAt (tRet + 1) r = true)) ∧
    ¬ (∀ d' v', OpenDynamicsLaw d' v' → OpenUnrestricted d' v') ∧
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), scopeLaw d' → Unrestricted sig) ∧
    (¬ (∀ d' (w : Nat × Nat), scopeLaw d' → PositiveWeightPrefersA w) ∧
     ¬ (∀ d' (w : Nat × Nat), scopeLaw d' → PositiveWeightPrefersB w)) :=
  ⟨returning_vs_oneWay_newborn_split hOneWay hRet hThresh,
   hInd.cannot_entail_dep (Target := OpenUnrestricted) hOpenHolds
     (v₀ := fun _ _ _ => False) (fun hU => hU p₀ t₀ g₀ hg₀),
   ScopeDynamics.scopeLaw_cannot_entail_unrestricted scopeLaw p₀ f₀ hScopeHolds,
   mixed_tradeoff_resolution_unentailed scopeLaw hScopeHolds⟩

end OpenCarrierEmergence
