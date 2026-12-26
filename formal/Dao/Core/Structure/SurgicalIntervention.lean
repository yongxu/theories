import Dao.Core.Meta
import Dao.Core.Kernel.Observation

set_option genInjectivity false

/-!
# Modular Surgical Intervention `do(a)` (施)

**Main theorem.** `surgicalQuotientExistsIff`: given a section map for `q`, `q` admits a
`ModularSurgicalQuotient` if and only if it satisfies both `SurgicalFiberClosure` and
`ModularWriteIsolated`.

Distilled from the earlier ScaleRenormalization.SurgicalIntervention module, reusing `Dao.Core.Kernel.Observation`
(`Closed`, `FiberSplit`, `quotRel`, `quotRelFunctionalIff`, `realizedQuotientExistsIff`) directly
with zero duplicate definitions.

Formalizes:
1. **Modular Mechanism System (`ModularSystem`, `doStep`, `passiveStep`, `ModularWriteIsolated`):**
   Per-channel readouts `channel : (i : Idx) → S → Val i`, mechanism family `mech : Idx → Mech`,
   state transition `stepOf`, and modular override `override sys i m'` with explicit non-downstream
   channel write-isolation (`¬ CausalScope i j`).
2. **Three-Level Quotient Ladder & Horizontal Read–Write Isomorphism:**
   - Level 1 (`PassiveClosed`): `quotRelFunctionalIff` on `passiveStep`.
   - Level 2 (`GlobalActionQuotient`): `realizedQuotientExistsIff` on global actions without
     per-channel write-isolation.
   - Level 3 (`ModularSurgicalQuotient`, `surgicalQuotientExistsIff`,
     `horizontalRwIsomorphismIff`): section-backed biconditional for intervened macro operators
     `reducedDo` + cross-carrier horizontal read–write isomorphism between world quotient `Q_w` and
     counterpart quotient `Q_m`.
3. **Constructive Separation Witnesses:**
   - `ConfoundedRoosterModel` (`passiveClosedNotEntailsSurgicalQuotient`):
     passive observation is fiber-closed (`PassiveClosed`), yet surgical override `do(X ← true)`
     splits the macro `蕴` fiber (`FiberSplit`).
   - `globalActionNotEntailsModularIsolation`: a global action-labeled quotient can write through
     a non-downstream sibling channel, refuting modular write-isolation.
4. **Elementary Algebraic Fiber Lemmas:**
   - `extraneousRoots`, `solCompIffSolOrExtraneous`, `noExtraneousRootsIffInjective`, and
     `mulZeroCollapsesAllFibers`.

All definitions and theorems are `Init`-only.
Not proved (Rule 2): whether any real system realizes a given modular channel decomposition or
obeys `ModularWriteIsolated`.
-/

namespace Dao.Core.Structure.SurgicalIntervention

open Dao.Core.Kernel.Observation

universe u v w x z u₁ u₂ v₁ v₂ x₁ x₂

/-! ## 1. Modular Mechanism System & Write-Isolation -/

/-- Modular mechanism system with per-channel coordinates `channel`, local mechanism family
`mech`, transition `stepOf`, and modular channel override `override`. -/
structure ModularSystem (S : Type u) (Idx : Type v) (Val : Idx → Type w) (Mech : Type z) where
  channel : (i : Idx) → S → Val i
  mech : Idx → Mech
  stepOf : (Idx → Mech) → S → S
  override : (Idx → Mech) → Idx → Mech → (Idx → Mech)
  overrideEq : ∀ sys i m', override sys i m' i = m'
  overrideNe : ∀ sys i m' j, j ≠ i → override sys i m' j = sys j

/-- Surgical intervention step `do(i ← m')`: replaces only channel `i`'s mechanism by `m'`. -/
def doStep {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (i : Idx) (m' : Mech) (s : S) : S :=
  M.stepOf (M.override sys i m') s

/-- Passive observational step running mechanism family `sys` without intervention. -/
def passiveStep {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (s : S) : S :=
  M.stepOf sys s

/-- Explicit causal-scope write-isolation: `CausalScope` is reflexive and every non-downstream
channel `j` (`¬ CausalScope i j`) preserves its readout under `do(i ← m')`. -/
def ModularWriteIsolated {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop) : Prop :=
  (∀ i, CausalScope i i) ∧
  ∀ i m' j s, I i m' → ¬ CausalScope i j →
    M.channel j (doStep M sys i m' s) = M.channel j (passiveStep M sys s)

/-! ## 2. Three-Tier Quotient Ladder & Horizontal Read–Write Isomorphism -/

/-- Tier 1: passive observational step `step` induces a functional quotient image along `q`. -/
def PassiveClosed {S : Type u} {Q : Type v} (q : S → Q) (step : S → S) : Prop :=
  ∀ k y z, quotRel q (fun s t => t = step s) k y →
    quotRel q (fun s t => t = step s) k z → y = z

theorem passiveClosedIffFiberFunctional {S : Type u} {Q : Type v}
    (q : S → Q) (step : S → S) :
    PassiveClosed q step ↔ ∀ s s', q s = q s' → q (step s) = q (step s') :=
  ⟨fun hFunc s s' hq =>
     (quotRelFunctionalIff q (fun u v => v = step u)).mp hFunc s s' hq (step s) (step s') rfl rfl,
   fun hFib =>
     (quotRelFunctionalIff q (fun u v => v = step u)).mpr
       fun s s' hq _ _ ht ht' => ht ▸ ht' ▸ hFib s s' hq⟩

theorem passiveClosedRealizedIff {S : Type u} {Q : Type v}
    (q : S → Q) (sectionMap : Q → S) (hBack : ∀ k, q (sectionMap k) = k) (step : S → S) :
    (∃ reducedPass : Q → Q, ∀ s, q (step s) = reducedPass (q s)) ↔ PassiveClosed q step :=
  ⟨fun ⟨reducedPass, hComm⟩ =>
     (passiveClosedIffFiberFunctional q step).mpr fun s s' hq =>
       (hComm s).trans ((congrArg reducedPass hq).trans (hComm s').symm),
   fun hPass =>
     ⟨fun k => q (step (sectionMap k)),
      fun s => (passiveClosedIffFiberFunctional q step).mp hPass s (sectionMap (q s))
        (hBack (q s)).symm⟩⟩

/-- Tier 2: global action-labeled quotient (`Observation.realizedQuotientExistsIff`, lacking
per-channel write-isolation). -/
def GlobalActionQuotient {S : Type u} {Q : Type v} {A : Type w}
    (next : S → A → S) (q : S → Q) : Prop :=
  ∃ reduced : Q → A → Q, ∀ s a, q (next s a) = reduced (q s) a

theorem globalActionQuotientIffFiberConsistent {S : Type u} {Q : Type v} {A : Type w}
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S) (hBack : ∀ k, q (sectionMap k) = k) :
    GlobalActionQuotient next q ↔ ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a) :=
  realizedQuotientExistsIff next q sectionMap hBack

/-- Tier 3a: fiber closure of `q` across all surgical interventions in family `I`. -/
def SurgicalFiberClosure {S : Type u} {Q : Type v} {Idx : Type w}
    {Val : Idx → Type x} {Mech : Type z}
    (q : S → Q) (M : ModularSystem S Idx Val Mech)
    (sys : Idx → Mech) (I : Idx → Mech → Prop) : Prop :=
  ∀ i m', I i m' → ∀ s t, q s = q t → q (doStep M sys i m' s) = q (doStep M sys i m' t)

/-- Tier 3b: modular surgical quotient combining an intervened macro operator `reducedDo`
with explicit `CausalScope` channel write-isolation. -/
def ModularSurgicalQuotient {S : Type u} {Q : Type v} {Idx : Type w}
    {Val : Idx → Type x} {Mech : Type z}
    (q : S → Q) (M : ModularSystem S Idx Val Mech)
    (sys : Idx → Mech) (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop) : Prop :=
  (∃ reducedDo : Q → Idx → Mech → Q,
    ∀ i m', I i m' → ∀ s, q (doStep M sys i m' s) = reducedDo (q s) i m') ∧
  ModularWriteIsolated M sys CausalScope I

/-- **Section-Backed Modular Surgical Quotient Characterization (`surgicalQuotientExistsIff`, P1 construction):**
Given a section `sectionMap` (`q (sectionMap k) = k`), modular surgical intervention induces a
commuting macro operator `reducedDo` with non-downstream channel isolation iff `q` satisfies
`SurgicalFiberClosure` and `ModularWriteIsolated` across `I`. -/
@[pillar P1 construction]
theorem surgicalQuotientExistsIff {S : Type u} {Q : Type v} {Idx : Type w}
    {Val : Idx → Type x} {Mech : Type z}
    (q : S → Q) (sectionMap : Q → S) (hBack : ∀ k, q (sectionMap k) = k)
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop) :
    ModularSurgicalQuotient q M sys CausalScope I ↔
      SurgicalFiberClosure q M sys I ∧ ModularWriteIsolated M sys CausalScope I :=
  ⟨fun ⟨⟨reducedDo, hComm⟩, hIso⟩ =>
     ⟨fun i m' hi s t hq =>
        (hComm i m' hi s).trans
          ((congrArg (fun k => reducedDo k i m') hq).trans (hComm i m' hi t).symm),
      hIso⟩,
   fun ⟨hClos, hIso⟩ =>
     ⟨⟨fun k i m' => q (doStep M sys i m' (sectionMap k)),
       fun i m' hi s => hClos i m' hi s (sectionMap (q s)) (hBack (q s)).symm⟩,
      hIso⟩⟩

/-- Conjugacy of two reduced macro passive-and-surgical operator algebras under `(φ, ψ)`. -/
def MacroAlgebraConjugate {Q_w : Type u} {Q_m : Type v} {Idx : Type w} {Mech : Type z}
    (φ : Q_w → Q_m) (ψ : Q_m → Q_w)
    (passW : Q_w → Q_w) (passM : Q_m → Q_m)
    (doW : Q_w → Idx → Mech → Q_w) (doM : Q_m → Idx → Mech → Q_m)
    (I : Idx → Mech → Prop) : Prop :=
  (∀ kW, ψ (φ kW) = kW) ∧
  (∀ kM, φ (ψ kM) = kM) ∧
  (∀ kW, φ (passW kW) = passM (φ kW)) ∧
  (∀ i m', I i m' → ∀ kW, φ (doW kW i m') = doM (φ kW) i m')

/-- **Horizontal Read–Write Isomorphism (`HorizontalRWIsomorphism`):**
A cross-carrier macro bridge `(φ, ψ)` between world quotient `Q_w` and counterpart quotient `Q_m`
witnessing commuting passive read and surgical `do(i ← m')` write operators on both sides,
`ModularWriteIsolated` on both sides, and macro-algebra conjugacy. -/
def HorizontalRWIsomorphism {Idx : Type w} {Mech : Type z}
    {S_w : Type u₁} {Q_w : Type v₁} {Val_w : Idx → Type x₁}
    {S_m : Type u₂} {Q_m : Type v₂} {Val_m : Idx → Type x₂}
    (qW : S_w → Q_w) (M_w : ModularSystem S_w Idx Val_w Mech) (sysW : Idx → Mech)
    (qM : S_m → Q_m) (M_m : ModularSystem S_m Idx Val_m Mech) (sysM : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (φ : Q_w → Q_m) (ψ : Q_m → Q_w) : Prop :=
  ∃ (passW : Q_w → Q_w) (passM : Q_m → Q_m)
    (doW : Q_w → Idx → Mech → Q_w) (doM : Q_m → Idx → Mech → Q_m),
    (∀ s, qW (passiveStep M_w sysW s) = passW (qW s)) ∧
    (∀ s, qM (passiveStep M_m sysM s) = passM (qM s)) ∧
    (∀ i m', I i m' → ∀ s, qW (doStep M_w sysW i m' s) = doW (qW s) i m') ∧
    (∀ i m', I i m' → ∀ s, qM (doStep M_m sysM i m' s) = doM (qM s) i m') ∧
    ModularWriteIsolated M_w sysW CausalScope I ∧
    ModularWriteIsolated M_m sysM CausalScope I ∧
    MacroAlgebraConjugate φ ψ passW passM doW doM I

/-- **Horizontal Read–Write Isomorphism Characterization (`horizontalRwIsomorphismIff`):**
A cross-carrier horizontal read–write isomorphism holds across `I` iff both vertical quotients
satisfy `PassiveClosed`, `SurgicalFiberClosure`, and `ModularWriteIsolated`, and their
section-induced reduced macro algebras are conjugate under `(φ, ψ)`. -/
theorem horizontalRwIsomorphismIff {Idx : Type w} {Mech : Type z}
    {S_w : Type u₁} {Q_w : Type v₁} {Val_w : Idx → Type x₁}
    {S_m : Type u₂} {Q_m : Type v₂} {Val_m : Idx → Type x₂}
    (qW : S_w → Q_w) (secW : Q_w → S_w) (hBackW : ∀ k, qW (secW k) = k)
    (M_w : ModularSystem S_w Idx Val_w Mech) (sysW : Idx → Mech)
    (qM : S_m → Q_m) (secM : Q_m → S_m) (hBackM : ∀ k, qM (secM k) = k)
    (M_m : ModularSystem S_m Idx Val_m Mech) (sysM : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (φ : Q_w → Q_m) (ψ : Q_m → Q_w) :
    HorizontalRWIsomorphism qW M_w sysW qM M_m sysM CausalScope I φ ψ ↔
      PassiveClosed qW (passiveStep M_w sysW) ∧
      PassiveClosed qM (passiveStep M_m sysM) ∧
      SurgicalFiberClosure qW M_w sysW I ∧
      SurgicalFiberClosure qM M_m sysM I ∧
      ModularWriteIsolated M_w sysW CausalScope I ∧
      ModularWriteIsolated M_m sysM CausalScope I ∧
      MacroAlgebraConjugate φ ψ
        (fun k => qW (passiveStep M_w sysW (secW k)))
        (fun k => qM (passiveStep M_m sysM (secM k)))
        (fun k i m' => qW (doStep M_w sysW i m' (secW k)))
        (fun k i m' => qM (doStep M_m sysM i m' (secM k)))
        I := by
  constructor
  · rintro ⟨pw, pm, dw, dm, hpw, hpm, hdw, hdm, hIw, hIm, hψφ, hφψ, hConjP, hConjD⟩
    have hEqPw : ∀ k, qW (passiveStep M_w sysW (secW k)) = pw k := fun k =>
      (hpw (secW k)).trans (congrArg pw (hBackW k))
    have hEqPm : ∀ k, qM (passiveStep M_m sysM (secM k)) = pm k := fun k =>
      (hpm (secM k)).trans (congrArg pm (hBackM k))
    have hEqDw : ∀ i m', I i m' → ∀ k, qW (doStep M_w sysW i m' (secW k)) = dw k i m' :=
      fun i m' hi k => (hdw i m' hi (secW k)).trans (congrArg (fun z => dw z i m') (hBackW k))
    have hEqDm : ∀ i m', I i m' → ∀ k, qM (doStep M_m sysM i m' (secM k)) = dm k i m' :=
      fun i m' hi k => (hdm i m' hi (secM k)).trans (congrArg (fun z => dm z i m') (hBackM k))
    refine ⟨(passiveClosedRealizedIff qW secW hBackW (passiveStep M_w sysW)).mp ⟨pw, hpw⟩,
      (passiveClosedRealizedIff qM secM hBackM (passiveStep M_m sysM)).mp ⟨pm, hpm⟩,
      ((surgicalQuotientExistsIff qW secW hBackW M_w sysW CausalScope I).mp
        ⟨⟨dw, hdw⟩, hIw⟩).1,
      ((surgicalQuotientExistsIff qM secM hBackM M_m sysM CausalScope I).mp
        ⟨⟨dm, hdm⟩, hIm⟩).1,
      hIw, hIm, hψφ, hφψ, ?_, ?_⟩
    · intro kW
      exact (congrArg φ (hEqPw kW)).trans ((hConjP kW).trans (hEqPm (φ kW)).symm)
    · intro i m' hi kW
      exact (congrArg φ (hEqDw i m' hi kW)).trans
        ((hConjD i m' hi kW).trans (hEqDm i m' hi (φ kW)).symm)
  · rintro ⟨hPw, hPm, hSw, hSm, hIw, hIm, hConj⟩
    refine ⟨fun k => qW (passiveStep M_w sysW (secW k)),
      fun k => qM (passiveStep M_m sysM (secM k)),
      fun k i m' => qW (doStep M_w sysW i m' (secW k)),
      fun k i m' => qM (doStep M_m sysM i m' (secM k)),
      ?_, ?_, ?_, ?_, hIw, hIm, hConj⟩
    · intro s
      exact (passiveClosedIffFiberFunctional qW (passiveStep M_w sysW)).mp hPw
        s (secW (qW s)) (hBackW (qW s)).symm
    · intro s
      exact (passiveClosedIffFiberFunctional qM (passiveStep M_m sysM)).mp hPm
        s (secM (qM s)) (hBackM (qM s)).symm
    · intro i m' hi s
      exact hSw i m' hi s (secW (qW s)) (hBackW (qW s)).symm
    · intro i m' hi s
      exact hSm i m' hi s (secM (qM s)) (hBackM (qM s)).symm

/-! ## 3. Constructive Separation Witnesses (Passive vs Global Action vs Surgical `do(a)`) -/

/-- Three-channel causal DAG `Z → (X, Y)` for `ConfoundedRoosterModel`. -/
inductive RoosterChan where
  | Z : RoosterChan
  | X : RoosterChan
  | Y : RoosterChan

theorem roosterChanNeZX : RoosterChan.Z ≠ RoosterChan.X := fun h => RoosterChan.noConfusion h
theorem roosterChanNeZY : RoosterChan.Z ≠ RoosterChan.Y := fun h => RoosterChan.noConfusion h
theorem roosterChanNeXY : RoosterChan.X ≠ RoosterChan.Y := fun h => RoosterChan.noConfusion h

/-- Confounded Rooster Model on `Bool × Bool × Bool`: `(z, x, y)` where `Z` (dawn) drives both
`X` (rooster) and `Y` (daylight) passively (`x' = z`, `y' = z`), while `X` has no causal effect
on `Z` or `Y`. -/
def ConfoundedRoosterModel :
    ModularSystem (Bool × Bool × Bool) RoosterChan (fun _ => Bool) ((Bool × Bool × Bool) → Bool) where
  channel c s := match c with
    | .Z => s.1
    | .X => s.2.1
    | .Y => s.2.2
  mech c s := match c with
    | .Z => s.1
    | .X => s.1
    | .Y => s.1
  stepOf sys s := (sys .Z s, sys .X s, sys .Y s)
  override sys i m' j := match i, j with
    | .Z, .Z => m'
    | .Z, .X => sys .X
    | .Z, .Y => sys .Y
    | .X, .Z => sys .Z
    | .X, .X => m'
    | .X, .Y => sys .Y
    | .Y, .Z => sys .Z
    | .Y, .X => sys .X
    | .Y, .Y => m'
  overrideEq _ i _ := by cases i <;> rfl
  overrideNe _ i _ j hne := by
    cases i <;> cases j
    · exact absurd rfl hne
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hne
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hne

/-- Macro observation window recording whether rooster `X` and daylight `Y` agree (`x == y`). -/
def roosterWindow (s : Bool × Bool × Bool) : Bool :=
  Bool.casesOn s.2.1 (Bool.casesOn s.2.2 true false) s.2.2

/-- Causal scope for `ConfoundedRoosterModel`: `X` has no downstream channels besides itself. -/
def roosterScope (i j : RoosterChan) : Prop := i = j

/-- Surgical intervention family forcing rooster `X` to crow (`do(X ← const true)`). -/
def roosterDoCrow (i : RoosterChan) (m' : (Bool × Bool × Bool) → Bool) : Prop :=
  i = .X ∧ ∀ s, m' s = true

/-- **Passive Closure Does Not Entail Surgical Quotient (P1 obstruction):**
In `ConfoundedRoosterModel` (`Z → (X, Y)` on `Bool × Bool × Bool`), passive observation is 100%
fiber-closed (`PassiveClosed`), and surgical override `do(X ← true)` is `ModularWriteIsolated`,
yet `do(X ← true)` splits the macro fiber (`FiberSplit`), refuting causal quotient soundness. -/
@[pillar P1 obstruction]
theorem passiveClosedNotEntailsSurgicalQuotient :
    PassiveClosed roosterWindow (passiveStep ConfoundedRoosterModel ConfoundedRoosterModel.mech) ∧
    ModularWriteIsolated ConfoundedRoosterModel ConfoundedRoosterModel.mech
      roosterScope roosterDoCrow ∧
    FiberSplit roosterWindow
      (fun s => roosterWindow (doStep ConfoundedRoosterModel ConfoundedRoosterModel.mech .X
        (fun _ => true) s) = true) ∧
    ¬ SurgicalFiberClosure roosterWindow ConfoundedRoosterModel ConfoundedRoosterModel.mech
      roosterDoCrow ∧
    ¬ ModularSurgicalQuotient roosterWindow ConfoundedRoosterModel ConfoundedRoosterModel.mech
      roosterScope roosterDoCrow := by
  have hPass : PassiveClosed roosterWindow
      (passiveStep ConfoundedRoosterModel ConfoundedRoosterModel.mech) :=
    (passiveClosedIffFiberFunctional roosterWindow
      (passiveStep ConfoundedRoosterModel ConfoundedRoosterModel.mech)).mpr fun s s' _ => by
      rcases s with ⟨z, _, _⟩
      rcases s' with ⟨z', _, _⟩
      cases z <;> cases z' <;> rfl
  have hIso : ModularWriteIsolated ConfoundedRoosterModel ConfoundedRoosterModel.mech
      roosterScope roosterDoCrow := by
    refine ⟨fun _ => rfl, ?_⟩
    intro i _ j _ ⟨hi, _⟩ hNotScope
    subst hi
    cases j
    · rfl
    · exact False.elim (hNotScope rfl)
    · rfl
  have hSplit : FiberSplit roosterWindow
      (fun s => roosterWindow (doStep ConfoundedRoosterModel ConfoundedRoosterModel.mech .X
        (fun _ => true) s) = true) :=
    ⟨(true, true, true), (false, false, false), rfl, rfl, fun h => Bool.noConfusion h⟩
  have hNoClos : ¬ SurgicalFiberClosure roosterWindow ConfoundedRoosterModel
      ConfoundedRoosterModel.mech roosterDoCrow := by
    intro hClos
    have hEq := hClos .X (fun _ => true) ⟨rfl, fun _ => rfl⟩
      (true, true, true) (false, false, false) rfl
    exact Bool.noConfusion hEq
  have hNoQuot : ¬ ModularSurgicalQuotient roosterWindow ConfoundedRoosterModel
      ConfoundedRoosterModel.mech roosterScope roosterDoCrow := by
    intro ⟨⟨_, hComm⟩, _⟩
    have hEq := (hComm .X (fun _ => true) ⟨rfl, fun _ => rfl⟩ (true, true, true)).trans
      ((hComm .X (fun _ => true) ⟨rfl, fun _ => rfl⟩ (false, false, false)).symm)
    exact Bool.noConfusion hEq
  exact ⟨hPass, hIso, hSplit, hNoClos, hNoQuot⟩

/-- Sibling-corrupting modular system on `Bool × Bool`: two independent sibling channels
(`CausalScope i j := i = j`), where mechanism family `stepOf` couples channel `true` to
the overridden mechanism of channel `false`. -/
def SiblingCorruptSystem :
    ModularSystem (Bool × Bool) Bool (fun _ => Bool) (Bool → Bool) where
  channel b s := Bool.casesOn b s.1 s.2
  mech _ b := b
  stepOf sys s := (sys false s.1, Bool.casesOn (sys false s.1) s.2 (!s.2))
  override sys i m' j := Bool.casesOn i
    (Bool.casesOn j m' (sys true))
    (Bool.casesOn j (sys false) m')
  overrideEq _ i _ := by cases i <;> rfl
  overrideNe _ i _ j hne := by
    cases i <;> cases j
    · exact absurd rfl hne
    · rfl
    · rfl
    · exact absurd rfl hne

/-- **Global Action Quotient Does Not Entail Modular Write-Isolation:**
A global action-labeled transition (`GlobalActionQuotient` / `Observation.realizedQuotientExistsIff`
on `q = id`) is trivially exact on the quotient, yet overriding channel `false` to `true` flips
sibling channel `true` (`false ≠ true`), violating `ModularWriteIsolated` and refuting
`ModularSurgicalQuotient`. -/
theorem globalActionNotEntailsModularIsolation :
    let next : (Bool × Bool) → (Bool × (Bool → Bool)) → (Bool × Bool) :=
      fun s a => doStep SiblingCorruptSystem SiblingCorruptSystem.mech a.1 a.2 s
    let scope : Bool → Bool → Prop := fun i j => i = j
    let I : Bool → (Bool → Bool) → Prop := fun i m' => i = false ∧ m' = fun _ => true
    GlobalActionQuotient next (fun s => s) ∧
    SiblingCorruptSystem.channel true
      (doStep SiblingCorruptSystem SiblingCorruptSystem.mech false (fun _ => true) (false, false)) ≠
    SiblingCorruptSystem.channel true
      (passiveStep SiblingCorruptSystem SiblingCorruptSystem.mech (false, false)) ∧
    ¬ ModularWriteIsolated SiblingCorruptSystem SiblingCorruptSystem.mech scope I ∧
    ¬ ModularSurgicalQuotient (fun s => s) SiblingCorruptSystem SiblingCorruptSystem.mech scope I := by
  intro next scope I
  have hGlob : GlobalActionQuotient next (fun s => s) := ⟨next, fun _ _ => rfl⟩
  have hCorrupt :
      SiblingCorruptSystem.channel true
        (doStep SiblingCorruptSystem SiblingCorruptSystem.mech false (fun _ => true) (false, false)) ≠
      SiblingCorruptSystem.channel true
        (passiveStep SiblingCorruptSystem SiblingCorruptSystem.mech (false, false)) :=
    fun h => Bool.noConfusion h
  have hNotIso : ¬ ModularWriteIsolated SiblingCorruptSystem SiblingCorruptSystem.mech scope I := by
    intro ⟨_, hIso⟩
    exact hCorrupt (hIso false (fun _ => true) true (false, false) ⟨rfl, rfl⟩
      (fun h => Bool.noConfusion h))
  have hNotQuot :
      ¬ ModularSurgicalQuotient (fun s => s) SiblingCorruptSystem SiblingCorruptSystem.mech scope I :=
    fun ⟨_, hIso⟩ => hNotIso hIso
  exact ⟨hGlob, hCorrupt, hNotIso, hNotQuot⟩

/-! ## 4. Elementary Algebraic Fiber Lemmas (`0`-Axiom `Init`-Only) -/

/-- Extraneous roots introduced by applying `h : V → W` to both sides of `f x = g x`:
values `f x ≠ g x` merged into the same `h`-fiber (`h (f x) = h (g x)`). -/
def extraneousRoots {X : Type u} {V : Type v} {W : Type w}
    (f g : X → V) (h : V → W) : X → Prop :=
  fun x => f x ≠ g x ∧ h (f x) = h (g x)

/-- **Algebraic Fiber-Root Decomposition (`solCompIffSolOrExtraneous`):**
Applying `h : V → W` to an equation `f x = g x` produces exact solutions plus `extraneousRoots f g h`. -/
theorem solCompIffSolOrExtraneous {X : Type u} {V : Type v} {W : Type w}
    [dec : DecidableEq V] (f g : X → V) (h : V → W) (x : X) :
    h (f x) = h (g x) ↔ (f x = g x ∨ extraneousRoots f g h x) :=
  ⟨fun hEq => match dec (f x) (g x) with
    | isTrue hfg => Or.inl hfg
    | isFalse hne => Or.inr ⟨hne, hEq⟩,
   fun hDisj => match hDisj with
    | Or.inl hfg => congrArg h hfg
    | Or.inr ⟨_, hEq⟩ => hEq⟩

/-- **Zero Extraneous Roots iff Injectivity (`noExtraneousRootsIffInjective`):**
An operation `h : V → W` never introduces extraneous roots on any domain `X` iff `h` is injective. -/
theorem noExtraneousRootsIffInjective {V : Type} {W : Type w}
    [dec : DecidableEq V] (h : V → W) :
    (∀ (X : Type) (f g : X → V), ∀ x, ¬ extraneousRoots f g h x) ↔ Function.Injective h :=
  ⟨fun hNo a b hEq => match dec a b with
    | isTrue hab => hab
    | isFalse hne => False.elim (hNo Unit (fun _ => a) (fun _ => b) () ⟨hne, hEq⟩),
   fun hInj _ _ _ _ ⟨hne, hEq⟩ => hne (hInj hEq)⟩

/-- **Multiplication by Zero Collapses All Fibers (`mulZeroCollapsesAllFibers`):**
Constructive `FiberSplit` and `extraneousRoots` witness at `0 * 1 = 0 * 2` yet `1 ≠ 2`. -/
theorem mulZeroCollapsesAllFibers :
    FiberSplit (fun n : Nat => 0 * n) (fun n => n = 1) ∧
    extraneousRoots (fun _ : Unit => (1 : Nat)) (fun _ : Unit => (2 : Nat))
      (fun n : Nat => 0 * n) () :=
  ⟨⟨1, 2, rfl, rfl, fun h => Nat.noConfusion (Nat.succ.inj h)⟩,
   ⟨fun h => Nat.noConfusion (Nat.succ.inj h), rfl⟩⟩

end Dao.Core.Structure.SurgicalIntervention
