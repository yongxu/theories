import Dao.Analysis.Logic.XingConsistency.CheckerDirect

/-!
# Relative Consistency of the Bounded Pure-Wall Descriptive Inductive Calculus

Establishes relative consistency of the pure-wall (`WallMask.li`, excluding `fix`), bounded
universe (`Sort 0..5`) fragment of the descriptive inductive calculus (`XingDesc`, `XingDescTyping`,
and `XingDescCheck`) inside `AczelUniverse.ZFCSet.{5}`.

Modular structure under `Dao.Analysis.Logic.XingConsistency`:
- `Semantics`: arithmetic/level/`ZFCSet.{5}` helpers, `DHasTypeBound 5`, and `semTm` tables.
- `Soundness`: `IndDesc` → `AczelUniverse.IndShape` telescope translation and `semSoundTy`/`semSoundEq`.
- `StratifiedModel`: `PureLiEnvWf 5`, `PureLiSigWf 5`, `xingPureLiConsistent`, and mixed-wall `xingPureLiMixedConsistent`.
- `CheckerBound`: `dCheckFuelBound 5`, `xingCheckerBoundConsistent`, and mixed-wall `xingCheckerBoundMixedConsistent`.
- `CheckerDirect`: `SmallEnvSig1`/`SmallEnvSig2`, `xingCheckerConsistent`/`xingCheckerConsistent2`, and mixed-wall `xingCheckerMixedConsistent`.
- This top module: concrete non-vacuity witnesses on `concreteEnv`/`concreteSig`, mixed-wall `cast.{0..3}` + `WallMask.yun` `False`-axiom witnesses (`mixedCastAndYunFalseSig`, `mixedSmallYunFalseSig`), and full 15/15 `wenCoreDescEnv` consistency (`wenCoreCheckerConsistent2`).

**Main theorem.** `concretePureLiConsistent`: unconditional non-vacuity instantiation of
`StratifiedModel.xingPureLiConsistent` on a concrete pure-wall environment containing `descFalse`, `descEq`,
`descNat`, `descAnd`, `descExists`, and checked `Hidden` definitions.
**Main theorem.** `concreteCheckerBoundConsistent`: unconditional non-vacuity instantiation of
`CheckerBound.xingCheckerBoundConsistent` on the same concrete environment and signature.
**Main theorem.** `concreteCheckerConsistent`: unconditional non-vacuity instantiation of
`CheckerDirect.xingCheckerConsistent` on the same concrete environment and signature.
**Main theorem.** `concreteMixedCastPureLiConsistent` / `concreteMixedCastCheckerBoundConsistent`:
mixed-wall zero-pollution witnesses on `mixedCastAndYunFalseSig` (polymorphic `cast.{u}` at `WallMask.li`
alongside an uninhabited `WallMask.yun` `False` axiom).
**Main theorem.** `concreteMixedCheckerConsistent`: unmodified `dCheckFuel` mixed-wall witness on `mixedSmallYunFalseSig`.
**Main theorem.** `wenCoreCheckerConsistent2`: unconditional non-vacuity instantiation of `xingCheckerConsistent2`
covering all 15/15 flagship `wenCoreDescEnv` inductives.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Analysis.Logic.XingConsistency

open Dao.Core.WenSemantics.XingUnifiedMeta (
  XingLevel evalLevel instLevel levelAt LevelEq LevelListEq
  levelLeq levelIsAlwaysZero levelNeverZero
  instLevelId instLevelComp instLevelEval instLevelZeroPreserved levelAtMap
  levelEqRefl levelEqSymm levelEqTrans levelEqSucc levelEqMax levelEqImax
  levelListEqRefl levelListEqSymm levelListEqTrans levelListEqLen levelListEqAt levelListEqMap
  WallMask wallJoin wallLe wallLeBool wallLeBoolSound
  wallLeRefl wallLeTrans wallLeAntisymm wallLeLi wallLeJoinLeft wallLeJoinRight
  wallJoinLub wallJoinMono wallJoinComm wallJoinAssoc wallJoinLiLeft wallJoinLiRight
  natBlt natEqBool natCmp NatCmp natMax imaxNat
)
open Dao.Core.WenSemantics.XingDesc
open Dao.Core.WenSemantics.XingDescTyping
open Dao.Core.WenSemantics.XingDescCheck
open Dao.Analysis.Logic.AczelUniverse

attribute [local instance] Classical.propDecidable

universe u v w

open Dao.Analysis.Logic.XingConsistency.Semantics
open Dao.Analysis.Logic.XingConsistency.Soundness
open Dao.Analysis.Logic.XingConsistency.StratifiedModel
open Dao.Analysis.Logic.XingConsistency.CheckerBound
open Dao.Analysis.Logic.XingConsistency.CheckerDirect

/-! ## 8. Concrete Non-Vacuity Witnesses (`concreteEnv`, `concreteSig`, `Eq.symm`, `Eq.subst`, `Hidden`) -/

/-- Concrete pure-`WallMask.li` descriptive inductive environment containing `descFalse` (`tagFalse = 0`),
    indexed `descEq` (`tagEq = 2`), recursive `descNat` (`tagNat = 4`), subsingleton `descAnd`
    (`tagAnd = 5`), and impredicative `Prop` `descExists` (`tagExists = 9`, `largeElim = false`). -/
def concreteEnv : DescIndEnv
  | 0 => some descFalse
  | 2 => some descEq
  | 4 => some descNat
  | 5 => some descAnd
  | 9 => some descExists
  | _ => none

/-- Concrete pure-`WallMask.li` global signature containing two checked opaque (`isHidden = true`)
    definitions:
    - `id = 0`: `hiddenId : Prop → Prop := λ (A : Prop), A`
    - `id = 1`: `hiddenEqSymm : Eq.symm` at `Type 0` (`Sort 1`), exercising indexed `descEq`
      and recursor elimination inside a checked hidden pure-wall definition. -/
def concreteSig : DSig where
  arity := fun _ => 0
  tyOf := fun id => match id with
    | 0 => some (.pi (.sort .zero) (.sort .zero))
    | 1 => some (eqSymmTy (.succ .zero))
    | _ => none
  defOf := fun id => match id with
    | 0 => some (.lam (.sort .zero) (.var 0))
    | 1 => some (eqSymmTm (.succ .zero))
    | _ => none
  isHidden := fun _ => true
  wallOf := fun _ => WallMask.li

private theorem indInstLevelsOkEq {val : Nat → Nat} {u : XingLevel}
    (hu : evalLevel val (.succ u) ≤ 5) : IndInstLevelsOk val 5 descEq [u] := by
  have hu0 : evalLevel val u ≤ 5 := Nat.le_trans (Nat.le_succ _) hu
  unfold IndInstLevelsOk
  refine And.intro ?_ (And.intro (Nat.zero_le 5) (And.intro ?_ (And.intro ?_ ?_)))
  · intro l hm; cases hm with | head => exact hu0 | tail _ h => cases h
  · exact ⟨hu, hu0, trivial⟩
  · exact ⟨hu0, trivial⟩
  · intro c hc f hf
    cases hc with
    | head => cases hf
    | tail _ h => cases h

private theorem recInstLevelsOkEq {val : Nat → Nat} {v u : XingLevel}
    (hv : evalLevel val v ≤ 5) (hu : evalLevel val (.succ u) ≤ 5) :
    RecInstLevelsOk val 5 descEq [v, u] :=
  ⟨indInstLevelsOkEq hu, hv⟩

private theorem dValEqAppTyped {val : Nat → Nat} {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {u : XingLevel} {A a b : DTm}
    (hEq : env tagEq = some descEq) (hu : evalLevel val (.succ u) ≤ 5)
    (hA : DHasTypeVal val 5 env sig w Γ A (.sort u))
    (ha : DHasTypeVal val 5 env sig w Γ a A)
    (hb : DHasTypeVal val 5 env sig w Γ b A) :
    DHasTypeVal val 5 env sig w Γ (appList (.ind tagEq [u]) [A, a, b]) (.sort .zero) := by
  have h1 := DHasTypeVal.app (.ind tagEq [u] descEq hEq rfl (indInstLevelsOkEq hu)) hA
  change DHasTypeVal val 5 env sig w Γ (.app (.ind tagEq [u]) A)
    (.pi A (.pi (shift 1 0 A) (.sort .zero))) at h1
  have h2 := DHasTypeVal.app h1 ha
  change DHasTypeVal val 5 env sig w Γ (appList (.ind tagEq [u]) [A, a])
    (.pi (substAt 0 a (shift 1 0 A)) (.sort .zero)) at h2
  rw [substShift 0 a A] at h2
  exact .app h2 hb

private theorem dValEqReflTyped {val : Nat → Nat} {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {u : XingLevel} {A a : DTm}
    (hEq : env tagEq = some descEq) (hu : evalLevel val (.succ u) ≤ 5)
    (hA : DHasTypeVal val 5 env sig w Γ A (.sort u))
    (ha : DHasTypeVal val 5 env sig w Γ a A) :
    DHasTypeVal val 5 env sig w Γ
      (appList (.ctor tagEq 0 [u]) [A, a])
      (appList (.ind tagEq [u]) [A, a, a]) := by
  have h1 := DHasTypeVal.app
    (.ctor tagEq 0 [u] descEq { fields := [], retIndices := [.var 0] } hEq rfl rfl (indInstLevelsOkEq hu)) hA
  change DHasTypeVal val 5 env sig w Γ (.app (.ctor tagEq 0 [u]) A)
    (.pi A (appList (.ind tagEq [u]) [shift 1 0 A, .var 0, .var 0])) at h1
  have h2 := DHasTypeVal.app h1 ha
  change DHasTypeVal val 5 env sig w Γ (appList (.ctor tagEq 0 [u]) [A, a])
    (appList (.ind tagEq [u]) [substAt 0 a (shift 1 0 A), a, a]) at h2
  rw [substShift 0 a A] at h2
  exact h2

private theorem dValEqSymmTyped {val : Nat → Nat} {env : DescIndEnv} {sig : DSig}
    {u : XingLevel} (hEq : env tagEq = some descEq) (hu : evalLevel val (.succ u) ≤ 5) :
    DHasTypeVal val 5 env sig WallMask.li [] (eqSymmTm u) (eqSymmTy u) := by
  unfold eqSymmTm eqSymmTy
  refine .lam (.sort u hu) (.lam (.var rfl) (.lam (.var rfl) (.lam (l := .zero) ?_ ?_)))
  · exact dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)
  · let Γ₄ : List DCtxEntry :=
      [.bind (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]),
       .bind (.var 1), .bind (.var 0), .bind (.sort u)]
    let m : DTm := .lam (.var 3)
      (.lam (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0])
        (appList (.ind tagEq [u]) [.var 5, .var 1, .var 4]))
    let refl : DTm := appList (.ctor tagEq 0 [u]) [.var 3, .var 2]
    have hA : DHasTypeVal val 5 env sig WallMask.li Γ₄ (.var 3) (.sort u) := .var rfl
    have ha : DHasTypeVal val 5 env sig WallMask.li Γ₄ (.var 2) (.var 3) := .var rfl
    have hb : DHasTypeVal val 5 env sig WallMask.li Γ₄ (.var 1) (.var 3) := .var rfl
    have hh : DHasTypeVal val 5 env sig WallMask.li Γ₄ (.var 0)
        (appList (.ind tagEq [u]) [.var 3, .var 2, .var 1]) := .var rfl
    have hE : DHasTypeVal val 5 env sig WallMask.li (.bind (.var 3) :: Γ₄)
        (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) (.sort .zero) :=
      dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)
    have hR : DHasTypeVal val 5 env sig WallMask.li
        (.bind (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) :: .bind (.var 3) :: Γ₄)
        (appList (.ind tagEq [u]) [.var 5, .var 1, .var 4]) (.sort .zero) :=
      dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)
    have hm : DHasTypeVal val 5 env sig WallMask.li Γ₄ m
        (.pi (.var 3) (.pi (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) (.sort .zero))) :=
      .lam hA (.lam hE hR)
    have hRefl : DHasTypeVal val 5 env sig WallMask.li Γ₄ refl
        (appList (.ind tagEq [u]) [.var 3, .var 2, .var 2]) :=
      dValEqReflTyped hEq hu hA ha
    have hBetaRefl : DEqTmVal val 5 env sig WallMask.li Γ₄
        (appList m [.var 2, refl]) (appList (.ind tagEq [u]) [.var 3, .var 2, .var 2]) (.sort .zero) :=
      .trans (.appCong (.beta hA (.lam hE hR) ha) (.refl hRefl))
        (.beta (dValEqAppTyped hEq hu hA ha ha)
          (dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)) hRefl)
    have hMin0 : DHasTypeVal val 5 env sig WallMask.li Γ₄ refl (appList m [.var 2, refl]) :=
      .conv hRefl (.app (.app hm ha) hRefl) (.symm hBetaRefl)
    have hRec : DHasTypeVal val 5 env sig WallMask.li Γ₄
        (.recTm tagEq [.zero, u]) (recType tagEq descEq [.zero, u]) :=
      .recTm tagEq [.zero, u] descEq hEq rfl (recInstLevelsOkEq (Nat.zero_le 5) hu)
    have hRecApp : DHasTypeVal val 5 env sig WallMask.li Γ₄
        (appList (.recTm tagEq [.zero, u]) [.var 3, .var 2, m, refl, .var 1, .var 0])
        (appList m [.var 1, .var 0]) :=
      .app (.app (.app (.app (.app (.app hRec hA) ha) hm) hMin0) hb) hh
    have hBetaRes : DEqTmVal val 5 env sig WallMask.li Γ₄
        (appList m [.var 1, .var 0]) (appList (.ind tagEq [u]) [.var 3, .var 1, .var 2]) (.sort .zero) :=
      .trans (.appCong (.beta hA (.lam hE hR) hb) (.refl hh))
        (.beta (dValEqAppTyped hEq hu hA ha hb)
          (dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)) hh)
    exact .conv hRecApp (dValEqAppTyped hEq hu hA hb ha) hBetaRes

private theorem dValEqSubstTyped {val : Nat → Nat} {env : DescIndEnv} {sig : DSig}
    {u v : XingLevel} (hEq : env tagEq = some descEq)
    (hu : evalLevel val (.succ u) ≤ 5) (hv : evalLevel val (.succ v) ≤ 5) :
    DHasTypeVal val 5 env sig WallMask.li [] (eqSubstTm u v) (eqSubstTy u v) := by
  have hu0 : evalLevel val u ≤ 5 := Nat.le_trans (Nat.le_succ _) hu
  have hv0 : evalLevel val v ≤ 5 := Nat.le_trans (Nat.le_succ _) hv
  unfold eqSubstTm eqSubstTy
  refine .lam (.sort u hu) (.lam (.pi (.var rfl) (.sort v hv) hu0 hv) (.lam (.var rfl) (.lam (.var rfl)
    (.lam (l := .zero) ?_ (.lam (l := v) ?_ ?_)))))
  · exact dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)
  · exact .app (A := .var 4) (B := .sort v) (.var rfl) (.var rfl)
  · let Γ₆ : List DCtxEntry :=
      [.bind (.app (.var 3) (.var 2)),
       .bind (appList (.ind tagEq [u]) [.var 3, .var 1, .var 0]),
       .bind (.var 2), .bind (.var 1),
       .bind (.pi (.var 0) (.sort v)), .bind (.sort u)]
    let m : DTm := .lam (.var 5)
      (.lam (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) (.app (.var 6) (.var 1)))
    have hA : DHasTypeVal val 5 env sig WallMask.li Γ₆ (.var 5) (.sort u) := .var rfl
    have hP : DHasTypeVal val 5 env sig WallMask.li Γ₆ (.var 4) (.pi (.var 5) (.sort v)) := .var rfl
    have ha : DHasTypeVal val 5 env sig WallMask.li Γ₆ (.var 3) (.var 5) := .var rfl
    have hb : DHasTypeVal val 5 env sig WallMask.li Γ₆ (.var 2) (.var 5) := .var rfl
    have hh : DHasTypeVal val 5 env sig WallMask.li Γ₆ (.var 1)
        (appList (.ind tagEq [u]) [.var 5, .var 3, .var 2]) := .var rfl
    have hpa : DHasTypeVal val 5 env sig WallMask.li Γ₆ (.var 0) (.app (.var 4) (.var 3)) := .var rfl
    have hE : DHasTypeVal val 5 env sig WallMask.li (.bind (.var 5) :: Γ₆)
        (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) (.sort .zero) :=
      dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)
    have hR : DHasTypeVal val 5 env sig WallMask.li
        (.bind (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) :: .bind (.var 5) :: Γ₆)
        (.app (.var 6) (.var 1)) (.sort v) :=
      .app (A := .var 7) (B := .sort v) (.var rfl) (.var rfl)
    have hm : DHasTypeVal val 5 env sig WallMask.li Γ₆ m
        (.pi (.var 5) (.pi (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) (.sort v))) :=
      .lam hA (.lam hE hR)
    have hReflA : DHasTypeVal val 5 env sig WallMask.li Γ₆
        (appList (.ctor tagEq 0 [u]) [.var 5, .var 3])
        (appList (.ind tagEq [u]) [.var 5, .var 3, .var 3]) :=
      dValEqReflTyped hEq hu hA ha
    have hBetaMin : DEqTmVal val 5 env sig WallMask.li Γ₆
        (appList m [.var 3, appList (.ctor tagEq 0 [u]) [.var 5, .var 3]])
        (.app (.var 4) (.var 3)) (.sort v) :=
      .trans (.appCong (.beta hA (.lam hE hR) ha) (.refl hReflA))
        (.beta (dValEqAppTyped hEq hu hA ha ha)
          (.app (A := .var 6) (B := .sort v) (.var rfl) (.var rfl)) hReflA)
    have hMin0 : DHasTypeVal val 5 env sig WallMask.li Γ₆ (.var 0)
        (appList m [.var 3, appList (.ctor tagEq 0 [u]) [.var 5, .var 3]]) :=
      .conv hpa (.app (.app hm ha) hReflA) (.symm hBetaMin)
    have hRec : DHasTypeVal val 5 env sig WallMask.li Γ₆
        (.recTm tagEq [v, u]) (recType tagEq descEq [v, u]) :=
      .recTm tagEq [v, u] descEq hEq rfl (recInstLevelsOkEq hv0 hu)
    have hRecApp : DHasTypeVal val 5 env sig WallMask.li Γ₆
        (appList (.recTm tagEq [v, u]) [.var 5, .var 3, m, .var 0, .var 2, .var 1])
        (appList m [.var 2, .var 1]) :=
      .app (.app (.app (.app (.app (.app hRec hA) ha) hm) hMin0) hb) hh
    have hBetaRes : DEqTmVal val 5 env sig WallMask.li Γ₆
        (appList m [.var 2, .var 1]) (.app (.var 4) (.var 2)) (.sort v) :=
      .trans (.appCong (.beta hA (.lam hE hR) hb) (.refl hh))
        (.beta (dValEqAppTyped hEq hu hA ha hb)
          (.app (A := .var 6) (B := .sort v) (.var rfl) (.var rfl)) hh)
    exact .conv hRecApp (.app hP hb) hBetaRes

private theorem concreteEnvWf : DescEnvWf concreteEnv := by
  intro tag d h
  match tag with
  | 0 => cases h; exact descFalseWf
  | 2 => cases h; exact descEqWf
  | 4 => cases h; exact descNatWf
  | 5 => cases h; exact descAndWf
  | 9 => cases h; exact descExistsWf
  | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases h

private theorem concreteEnvWallLi : DescEnvWallLi concreteEnv concreteSig := by
  intro tag d h
  match tag with
  | 0 => cases h; exact ⟨trivial, trivial, fun _ hc => nomatch hc⟩
  | 2 =>
    cases h
    exact ⟨⟨rfl, rfl, trivial⟩, ⟨rfl, trivial⟩, fun c hc => by
      cases hc with
      | head => exact ⟨(fun _ hf => nomatch hf), rfl⟩
      | tail _ h => cases h⟩
  | 4 =>
    cases h
    exact ⟨trivial, trivial, fun c hc => by
      cases hc with
      | head => exact ⟨(fun _ hf => nomatch hf), rfl⟩
      | tail _ hc =>
        cases hc with
        | head =>
          refine ⟨fun f hf => ?_, rfl⟩
          cases hf with | head => exact ⟨trivial, rfl⟩ | tail _ h => cases h
        | tail _ h => cases h⟩
  | 5 =>
    cases h
    exact ⟨⟨rfl, rfl, trivial⟩, trivial, fun c hc => by
      cases hc with
      | head =>
        refine ⟨fun f hf => ?_, rfl⟩
        cases hf with | head => rfl | tail _ hf => cases hf with | head => rfl | tail _ h => cases h
      | tail _ h => cases h⟩
  | 9 =>
    cases h
    exact ⟨⟨rfl, rfl, trivial⟩, trivial, fun c hc => by
      cases hc with
      | head =>
        refine ⟨fun f hf => ?_, rfl⟩
        cases hf with | head => rfl | tail _ hf => cases hf with | head => rfl | tail _ h => cases h
      | tail _ h => cases h⟩
  | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases h

private theorem concreteEqAppTypedD {Γ : List DCtxEntry} {u : XingLevel} {A a b : DTm}
    (hA : DHasType concreteEnv concreteSig WallMask.li Γ A (.sort u))
    (ha : DHasType concreteEnv concreteSig WallMask.li Γ a A)
    (hb : DHasType concreteEnv concreteSig WallMask.li Γ b A) :
    DHasType concreteEnv concreteSig WallMask.li Γ (appList (.ind tagEq [u]) [A, a, b]) (.sort .zero) := by
  have h1 := DHasType.app (.ind tagEq [u] descEq rfl rfl) hA
  change DHasType concreteEnv concreteSig WallMask.li Γ (.app (.ind tagEq [u]) A)
    (.pi A (.pi (shift 1 0 A) (.sort .zero))) at h1
  have h2 := DHasType.app h1 ha
  change DHasType concreteEnv concreteSig WallMask.li Γ (appList (.ind tagEq [u]) [A, a])
    (.pi (substAt 0 a (shift 1 0 A)) (.sort .zero)) at h2
  rw [substShift 0 a A] at h2
  exact .app h2 hb

private theorem concreteEqReflTypedD {Γ : List DCtxEntry} {u : XingLevel} {A a : DTm}
    (hA : DHasType concreteEnv concreteSig WallMask.li Γ A (.sort u))
    (ha : DHasType concreteEnv concreteSig WallMask.li Γ a A) :
    DHasType concreteEnv concreteSig WallMask.li Γ
      (appList (.ctor tagEq 0 [u]) [A, a])
      (appList (.ind tagEq [u]) [A, a, a]) := by
  have h1 := DHasType.app (.ctor tagEq 0 [u] descEq { fields := [], retIndices := [.var 0] } rfl rfl rfl) hA
  change DHasType concreteEnv concreteSig WallMask.li Γ (.app (.ctor tagEq 0 [u]) A)
    (.pi A (appList (.ind tagEq [u]) [shift 1 0 A, .var 0, .var 0])) at h1
  have h2 := DHasType.app h1 ha
  change DHasType concreteEnv concreteSig WallMask.li Γ (appList (.ctor tagEq 0 [u]) [A, a])
    (appList (.ind tagEq [u]) [substAt 0 a (shift 1 0 A), a, a]) at h2
  rw [substShift 0 a A] at h2
  exact h2

private theorem concreteEnvTypesWf : DescEnvTypesWf concreteEnv concreteSig where
  arityTyped := fun tag d lvls hd hlen => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      cases lvls with | nil => exact ⟨_, .sort .zero⟩ | cons _ _ => cases hlen
    | 2 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil => exact ⟨_, .pi (.sort u) (.pi (.var rfl) (.pi (.var rfl) (.sort .zero)))⟩
    | 4 =>
      cases Option.some.inj hd
      cases lvls with | nil => exact ⟨_, .sort (.succ .zero)⟩ | cons _ _ => cases hlen
    | 5 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero) (.sort .zero))⟩
      | cons _ _ => cases hlen
    | 9 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil => exact ⟨_, .pi (.sort u) (.pi (.pi (.var rfl) (.sort .zero)) (.sort .zero))⟩
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  ctorTyped := fun tag ci d c lvls hd hgc hlen => by
    match tag with
    | 0 => cases Option.some.inj hd; cases ci <;> cases hgc
    | 2 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero =>
        cases Option.some.inj hgc
        cases lvls with
        | nil => cases hlen
        | cons u rest =>
          cases rest with
          | cons _ _ => cases hlen
          | nil =>
            exact ⟨_, .pi (.sort u) (.pi (.var rfl) (concreteEqAppTypedD (.var rfl) (.var rfl) (.var rfl)))⟩
    | 4 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        cases ci with
        | zero =>
          cases Option.some.inj hgc
          exact ⟨_, .ind tagNat [] descNat rfl rfl⟩
        | succ ci' =>
          cases ci' with
          | zero =>
            cases Option.some.inj hgc
            exact ⟨_, .pi (.ind tagNat [] descNat rfl rfl) (.ind tagNat [] descNat rfl rfl)⟩
          | succ _ => cases hgc
    | 5 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        cases ci with
        | succ _ => cases hgc
        | zero =>
          cases Option.some.inj hgc
          exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero) (.pi (.var rfl) (.pi (.var rfl)
            (.app (.app (.ind tagAnd [] descAnd rfl rfl) (.var rfl)) (.var rfl)))))⟩
    | 9 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero =>
        cases Option.some.inj hgc
        cases lvls with
        | nil => cases hlen
        | cons u rest =>
          cases rest with
          | cons _ _ => cases hlen
          | nil =>
            exact ⟨_, .pi (.sort u) (.pi (.pi (.var rfl) (.sort .zero)) (.pi (.var rfl)
              (.pi (.app (A := .var 2) (B := .sort .zero) (.var rfl) (.var rfl))
                (.app (.app (.ind tagExists [u] descExists rfl rfl) (.var rfl)) (.var rfl)))))⟩
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  recTyped := fun tag d recLvls hd hlen => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, .pi (.pi (.ind tagFalse [] descFalse rfl rfl) (.sort v))
            (.pi (.ind tagFalse [] descFalse rfl rfl)
              (.app (A := .ind tagFalse []) (B := .sort v) (.var rfl) (.var rfl)))⟩
    | 2 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v r1 =>
        cases r1 with
        | nil => cases hlen
        | cons u r2 =>
          cases r2 with
          | cons _ _ => cases hlen
          | nil =>
            let ΓRet : List DCtxEntry :=
              [.bind (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]),
               .bind (.var 3),
               .bind (appList (.var 0) [.var 1, appList (.ctor tagEq 0 [u]) [.var 2, .var 1]]),
               .bind (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v))),
               .bind (.var 0),
               .bind (.sort u)]
            have hRet : DHasType concreteEnv concreteSig WallMask.li ΓRet
                (appList (.var 3) [.var 1, .var 0]) (.sort v) := by
              have hm : DHasType concreteEnv concreteSig WallMask.li ΓRet (.var 3)
                  (.pi (.var 5) (.pi (appList (.ind tagEq [u]) [.var 6, .var 5, .var 0]) (.sort v))) := .var rfl
              exact .app (.app hm (.var rfl)) (.var rfl)
            let ΓMin : List DCtxEntry :=
              [.bind (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v))),
               .bind (.var 0),
               .bind (.sort u)]
            have hMin : DHasType concreteEnv concreteSig WallMask.li ΓMin
                (appList (.var 0) [.var 1, appList (.ctor tagEq 0 [u]) [.var 2, .var 1]]) (.sort v) := by
              have hm : DHasType concreteEnv concreteSig WallMask.li ΓMin (.var 0)
                  (.pi (.var 2) (.pi (appList (.ind tagEq [u]) [.var 3, .var 2, .var 0]) (.sort v))) := .var rfl
              exact .app (.app hm (.var rfl)) (concreteEqReflTypedD (.var rfl) (.var rfl))
            have hMaj : DHasType concreteEnv concreteSig WallMask.li
                [.bind (.var 3),
                 .bind (appList (.var 0) [.var 1, appList (.ctor tagEq 0 [u]) [.var 2, .var 1]]),
                 .bind (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v))),
                 .bind (.var 0),
                 .bind (.sort u)]
                (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) (.sort .zero) :=
              concreteEqAppTypedD (.var rfl) (.var rfl) (.var rfl)
            have hMot : DHasType concreteEnv concreteSig WallMask.li
                [.bind (.var 0), .bind (.sort u)]
                (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v)))
                (.sort (.imax u (.imax .zero (.succ v)))) :=
              .pi (.var rfl) (.pi (concreteEqAppTypedD (.var rfl) (.var rfl) (.var rfl)) (.sort v))
            exact ⟨_, .pi (.sort u) (.pi (.var rfl) (.pi hMot (.pi hMin (.pi (.var rfl) (.pi hMaj hRet)))))⟩
    | 4 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, .pi (.pi (.ind tagNat [] descNat rfl rfl) (.sort v))
            (.pi (.app (A := .ind tagNat []) (B := .sort v) (.var rfl) (.ctor tagNat 0 [] descNat _ rfl rfl rfl))
              (.pi (.pi (.ind tagNat [] descNat rfl rfl)
                (.pi (.app (A := .ind tagNat []) (B := .sort v) (.var rfl) (.var rfl))
                  (.app (A := .ind tagNat []) (B := .sort v) (.var rfl)
                    (.app (.ctor tagNat 1 [] descNat _ rfl rfl rfl) (.var rfl)))))
                (.pi (.ind tagNat [] descNat rfl rfl)
                  (.app (A := .ind tagNat []) (B := .sort v) (.var rfl) (.var rfl)))))⟩
    | 5 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero)
            (.pi (.pi (.app (.app (.ind tagAnd [] descAnd rfl rfl) (.var rfl)) (.var rfl)) (.sort v))
              (.pi (.pi (.var rfl) (.pi (.var rfl)
                (.app (A := appList (.ind tagAnd []) [.var 4, .var 3]) (B := .sort v) (.var rfl)
                  (.app (.app (.app (.app (.ctor tagAnd 0 [] descAnd _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl)) (.var rfl)))))
                (.pi (.app (.app (.ind tagAnd [] descAnd rfl rfl) (.var rfl)) (.var rfl))
                  (.app (A := appList (.ind tagAnd []) [.var 4, .var 3]) (B := .sort v) (.var rfl) (.var rfl))))))⟩
    | 9 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, .pi (.sort u) (.pi (.pi (.var rfl) (.sort .zero))
            (.pi (.pi (.app (.app (.ind tagExists [u] descExists rfl rfl) (.var rfl)) (.var rfl)) (.sort .zero))
              (.pi (.pi (.var rfl) (.pi (.app (A := .var 3) (B := .sort .zero) (.var rfl) (.var rfl))
                (.app (A := appList (.ind tagExists [u]) [.var 4, .var 3]) (B := .sort .zero) (.var rfl)
                  (.app (.app (.app (.app (.ctor tagExists 0 [u] descExists _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl)) (.var rfl)))))
                (.pi (.app (.app (.ind tagExists [u] descExists rfl rfl) (.var rfl)) (.var rfl))
                  (.app (A := appList (.ind tagExists [u]) [.var 4, .var 3]) (B := .sort .zero) (.var rfl) (.var rfl))))))⟩
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  fieldsTyped := fun tag ci d c lvls hd hgc hlen => by
    match tag with
    | 0 => cases Option.some.inj hd; cases ci <;> cases hgc
    | 2 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero => cases Option.some.inj hgc; trivial
    | 4 =>
      cases Option.some.inj hd
      cases ci with
      | zero => cases Option.some.inj hgc; trivial
      | succ ci' =>
        cases ci' with
        | zero => cases Option.some.inj hgc; exact ⟨trivial, trivial⟩
        | succ _ => cases hgc
    | 5 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero =>
        cases Option.some.inj hgc
        cases lvls with
        | cons _ _ => cases hlen
        | nil => exact ⟨.var rfl, .var rfl, trivial⟩
    | 9 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero =>
        cases Option.some.inj hgc
        cases lvls with
        | nil => cases hlen
        | cons u rest =>
          cases rest with
          | cons _ _ => cases hlen
          | nil =>
            exact ⟨.var rfl, .app (A := .var 2) (B := .sort .zero) (.var rfl) (.var rfl), trivial⟩
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd

/-- Unconditional proof that `concreteEnv` satisfies `PureLiEnvWf 5 concreteEnv concreteSig`. -/
theorem concretePureLiEnvWf : PureLiEnvWf 5 concreteEnv concreteSig where
  envWf := concreteEnvWf
  envTypesWf := concreteEnvTypesWf
  envWallLi := concreteEnvWallLi
  noRecRef := fun tag d hd => by
    match tag with
    | 0 | 2 | 4 | 5 | 9 => cases Option.some.inj hd; rfl
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  indConstDeps := fun tag d hd cid hm => by
    match tag with
    | 0 | 2 | 4 | 5 | 9 => cases Option.some.inj hd; exact Bool.noConfusion hm
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  indTypedVal := fun tag d hd val hok => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      exact ⟨trivial, trivial, fun _ hc => nomatch hc⟩
    | 2 =>
      cases Option.some.inj hd
      have h0 : evalLevel val (.succ (.param 0)) ≤ 5 := hok.2.1.1
      refine ⟨⟨.sort (.param 0) h0, .var rfl, trivial⟩, ⟨.var rfl, trivial⟩, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨trivial, .var rfl, trivial⟩
      | tail _ h => cases h
    | 4 =>
      cases Option.some.inj hd
      refine ⟨trivial, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨trivial, trivial⟩
      | tail _ hc =>
        cases hc with
        | head => exact ⟨⟨trivial, trivial, trivial⟩, trivial⟩
        | tail _ h => cases h
    | 5 =>
      cases Option.some.inj hd
      have h13 : evalLevel val (.succ .zero) ≤ 5 := show 1 ≤ 5 by omega
      refine ⟨⟨.sort .zero h13, .sort .zero h13, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨⟨.var rfl, .var rfl, trivial⟩, trivial⟩
      | tail _ h => cases h
    | 9 =>
      cases Option.some.inj hd
      have h0 : evalLevel val (.succ (.param 0)) ≤ 5 := hok.2.1.1
      have h0' : evalLevel val (.param 0) ≤ 5 := Nat.le_trans (Nat.le_succ _) h0
      have h13 : evalLevel val (.succ .zero) ≤ 5 := show 1 ≤ 5 by omega
      refine ⟨⟨.sort (.param 0) h0, .pi (.var rfl) (.sort .zero h13) h0' h13, trivial⟩,
        trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨⟨.var rfl, .app (A := .var 2) (B := .sort .zero) (.var rfl) (.var rfl), trivial⟩, trivial⟩
      | tail _ h => cases h
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd

private theorem concreteSigWf : DescSigWf concreteEnv concreteSig where
  closedTy := fun id ty h => by
    cases id with
    | zero => cases Option.some.inj h; rfl
    | succ id' => cases id' with | zero => cases Option.some.inj h; rfl | succ _ => cases h
  closedDef := fun id body h => by
    cases id with
    | zero => cases Option.some.inj h; rfl
    | succ id' => cases id' with | zero => cases Option.some.inj h; rfl | succ _ => cases h
  univTy := fun id ty h => by
    cases id with
    | zero => cases Option.some.inj h; rfl
    | succ id' => cases id' with | zero => cases Option.some.inj h; rfl | succ _ => cases h
  univDef := fun id body h => by
    cases id with
    | zero => cases Option.some.inj h; rfl
    | succ id' => cases id' with | zero => cases Option.some.inj h; rfl | succ _ => cases h
  wallBound := fun id body h => by
    cases id with
    | zero => cases Option.some.inj h; exact wallLeRefl _
    | succ id' => cases id' with | zero => cases Option.some.inj h; exact wallLeRefl _ | succ _ => cases h
  declOrdered := ⟨fun id => id, fun id t ht c hc => by
    cases ht with
    | inl h =>
      cases id with
      | zero => cases Option.some.inj h; exact Bool.noConfusion hc
      | succ id' => cases id' with | zero => cases Option.some.inj h; exact Bool.noConfusion hc | succ _ => cases h
    | inr h =>
      cases id with
      | zero => cases Option.some.inj h; exact Bool.noConfusion hc
      | succ id' => cases id' with | zero => cases Option.some.inj h; exact Bool.noConfusion hc | succ _ => cases h⟩
  noAxiomLi := fun id ty hty hdef => by
    cases id with
    | zero => cases hdef
    | succ id' => cases id' with | zero => cases hdef | succ _ => cases hty
  fieldsConstSafe := fun _ _ _ _ _ =>
    ⟨(fun _ hu => by cases hu), (fun _ _ _ hu => by cases hu)⟩

private theorem concreteSigDefsWf : DescSigDefsWf concreteEnv concreteSig where
  tyTyped := fun id ty h => by
    cases id with
    | zero => cases Option.some.inj h; exact ⟨_, .pi (.sort .zero) (.sort .zero)⟩
    | succ id' =>
      cases id' with
      | zero =>
        cases Option.some.inj h
        exact ⟨_, .pi (.sort (.succ .zero)) (.pi (.var rfl) (.pi (.var rfl)
          (.pi (concreteEqAppTypedD (.var rfl) (.var rfl) (.var rfl))
            (concreteEqAppTypedD (.var rfl) (.var rfl) (.var rfl)))))⟩
      | succ _ => cases h
  defTyped := fun id ty body hty hdef => by
    cases id with
    | zero =>
      cases Option.some.inj hty; cases Option.some.inj hdef
      exact .lam (.sort .zero) (.var rfl)
    | succ id' =>
      cases id' with
      | zero =>
        cases Option.some.inj hty; cases Option.some.inj hdef
        exact dHasTypeValToDHasType (dValEqSymmTyped (val := fun _ => 0) (u := .succ .zero) rfl (show 2 ≤ 5 by omega))
      | succ _ => cases hty

/-- Unconditional proof that `concreteSig` satisfies `PureLiSigWf 5 concreteEnv concreteSig`. -/
theorem concretePureLiSigWf : PureLiSigWf 5 concreteEnv concreteSig where
  sigWf := concreteSigWf
  sigDefsWf := concreteSigDefsWf
  wallLi := fun _ => rfl
  declTyped := ⟨fun id => id,
    (fun id t ht c hc => by
      cases ht with
      | inl h =>
        cases id with
        | zero => cases Option.some.inj h; exact Bool.noConfusion hc
        | succ id' => cases id' with | zero => cases Option.some.inj h; exact Bool.noConfusion hc | succ _ => cases h
      | inr h =>
        cases id with
        | zero => cases Option.some.inj h; exact Bool.noConfusion hc
        | succ id' => cases id' with | zero => cases Option.some.inj h; exact Bool.noConfusion hc | succ _ => cases h),
    (fun tag id ty body hDeps hty hdef val _ _ _ => by
      cases id with
      | zero =>
        cases Option.some.inj hty; cases Option.some.inj hdef
        exact .lam (.sort .zero (show 1 ≤ 5 by omega)) (.var rfl)
      | succ id' =>
        cases id' with
        | zero =>
          cases Option.some.inj hty; cases Option.some.inj hdef
          cases hDeps with
          | mk _ htyI _ _ _ =>
            have hLt : tmIndsLt tag (eqSymmTy (.succ .zero)) = true := htyI _ rfl
            simp only [eqSymmTy, appList, tmIndsLt, Bool.true_and, Bool.and_true, Bool.and_self] at hLt
            have h2Lt : 2 < tag := natBltTrueLt hLt
            have hEqBelow : envBelow tag concreteEnv tagEq = some descEq := by
              unfold envBelow tagEq; rw [if_pos h2Lt]; rfl
            exact dValEqSymmTyped hEqBelow (show 2 ≤ 5 by omega)
        | succ _ => cases hty)⟩

private theorem levelsLeValSing13 {val : Nat → Nat} :
    levelsLeVal val 5 [.succ .zero] := fun _ hl => by
  cases hl with | head => exact show 1 ≤ 5 by omega | tail _ h => cases h

private theorem levelsLeValPair013 {val : Nat → Nat} :
    levelsLeVal val 5 [.zero, .succ .zero] := fun _ hl => by
  cases hl with
  | head => exact Nat.zero_le 5
  | tail _ hl => cases hl with | head => exact show 1 ≤ 5 by omega | tail _ h => cases h

/-- Unconditional proof that `(concreteEnv, concreteSig)` satisfies `SmallEnvSig1` (`SmallEnvSig 1 5`). -/
theorem concreteSmallEnvSig1 : SmallEnvSig1 concreteEnv concreteSig where
  indInst := fun tag d lvls hd hlen hlvls => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        refine ⟨?_, rfl⟩
        unfold IndInstLevelsOk
        exact And.intro (fun _ h => nomatch h) (And.intro (Nat.zero_le 5) (And.intro trivial (And.intro trivial (fun _ hc => nomatch hc))))
    | 2 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hu2 : natBle (evalLevelZero u) 2 = true := (boolAndTrue hlvls).1
          have huLe : evalLevel (fun _ => 0) (.succ u) ≤ 5 :=
            Nat.le_trans (Nat.succ_le_succ (natBleTrue hu2)) (by omega)
          refine ⟨indInstLevelsOkEq huLe, ?_⟩
          change (natBle (evalLevelZero u) 3 && true) = true
          exact boolAndIntro (natBleOfLe (Nat.le_trans (natBleTrue hu2) (by omega))) rfl
    | 4 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        refine ⟨?_, rfl⟩
        unfold IndInstLevelsOk
        refine And.intro (fun _ h => nomatch h) (And.intro (show 1 ≤ 5 by omega) (And.intro trivial (And.intro trivial ?_)))
        intro c hc f hf
        cases hc with
        | head => cases hf
        | tail _ hc =>
          cases hc with
          | head => cases hf with | head => exact trivial | tail _ h => cases h
          | tail _ h => cases h
    | 5 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        refine ⟨?_, rfl⟩
        unfold IndInstLevelsOk
        refine And.intro (fun _ h => nomatch h)
          (And.intro (Nat.zero_le 5) (And.intro ⟨show 1 ≤ 5 by omega, show 1 ≤ 5 by omega, trivial⟩ (And.intro trivial ?_)))
        intro c hc f hf
        cases hc with
        | head => cases hf with | head => exact Nat.zero_le 5 | tail _ hf => cases hf with | head => exact Nat.zero_le 5 | tail _ h => cases h
        | tail _ h => cases h
    | 9 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hu2 : natBle (evalLevelZero u) 2 = true := (boolAndTrue hlvls).1
          have huLe2 : evalLevel (fun _ => 0) u ≤ 2 := natBleTrue hu2
          have huSucc : evalLevel (fun _ => 0) (.succ u) ≤ 5 := Nat.le_trans (Nat.succ_le_succ huLe2) (by omega)
          have hImax : evalLevel (fun p => evalLevel (fun _ => 0) (levelAt [u] p)) (.imax (.param 0) (.succ .zero)) ≤ 5 := by
            change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (evalLevel (fun _ => 0) u) 1 ≤ 5
            rw [imaxNatBridge]; unfold AczelUniverse.imaxNat
            exact Nat.max_le.mpr ⟨Nat.le_trans huLe2 (by omega), by omega⟩
          refine ⟨?_, ?_⟩
          · unfold IndInstLevelsOk
            refine And.intro (fun l hl => by cases hl with | head => exact Nat.le_trans huLe2 (by omega) | tail _ h => cases h)
              (And.intro (Nat.zero_le 5) (And.intro ⟨huSucc, hImax, trivial⟩ (And.intro trivial ?_)))
            intro c hc f hf
            cases hc with
            | head => cases hf with | head => exact Nat.le_trans huLe2 (by omega) | tail _ hf => cases hf with | head => exact Nat.zero_le 5 | tail _ h => cases h
            | tail _ h => cases h
          · change (natBle (evalLevelZero u) 3 && true) = true
            exact boolAndIntro (natBleOfLe (Nat.le_trans huLe2 (by omega))) rfl
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  ctorInst := fun tag d lvls hd hlen hlvls => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        refine ⟨?_, fun _ hc => nomatch hc⟩
        unfold IndInstLevelsOk
        exact And.intro (fun _ h => nomatch h) (And.intro (Nat.zero_le 5) (And.intro trivial (And.intro trivial (fun _ hc => nomatch hc))))
    | 2 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hu1 : natBle (evalLevelZero u) 1 = true := (boolAndTrue hlvls).1
          have huLe : evalLevel (fun _ => 0) (.succ u) ≤ 5 :=
            Nat.le_trans (Nat.succ_le_succ (natBleTrue hu1)) (by omega)
          refine ⟨indInstLevelsOkEq huLe, fun c hc => ?_⟩
          cases hc with
          | head =>
            refine ⟨?_, (fun t ht => by cases ht with | head => rfl | tail _ h => cases h), (fun _ _ hf => nomatch hf)⟩
            change tyLvlsOk 1 (.pi (.sort u) (.pi (.var 0) (appList (.ind 2 [u]) [.var 1, .var 0, .var 0]))) = true
            dsimp only [appList, tyLvlsOk, tmLevelsLe, levelsLeZeroBool]
            have hu2 : natBle (evalLevelZero u) 2 = true := natBleOfLe (Nat.le_trans (natBleTrue hu1) (by omega))
            have hu3 : natBle (evalLevelZero u) 3 = true := natBleOfLe (Nat.le_trans (natBleTrue hu1) (by omega))
            rw [hu2, hu3]; rfl
          | tail _ h => cases h
    | 4 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        refine ⟨?_, fun c hc => ?_⟩
        · unfold IndInstLevelsOk
          refine And.intro (fun _ h => nomatch h) (And.intro (show 1 ≤ 5 by omega) (And.intro trivial (And.intro trivial ?_)))
          intro c hc f hf
          cases hc with
          | head => cases hf
          | tail _ hc =>
            cases hc with
            | head => cases hf with | head => exact trivial | tail _ h => cases h
            | tail _ h => cases h
        · cases hc with
          | head => exact ⟨rfl, (fun _ ht => nomatch ht), (fun _ _ hf => nomatch hf)⟩
          | tail _ hc =>
            cases hc with
            | head =>
              refine ⟨rfl, (fun _ ht => nomatch ht), fun bs ri hf => ?_⟩
              cases hf with
              | head => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
              | tail _ h => cases h
            | tail _ h => cases h
    | 5 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        refine ⟨?_, fun c hc => ?_⟩
        · unfold IndInstLevelsOk
          refine And.intro (fun _ h => nomatch h)
            (And.intro (Nat.zero_le 5) (And.intro ⟨show 1 ≤ 5 by omega, show 1 ≤ 5 by omega, trivial⟩ (And.intro trivial ?_)))
          intro c hc f hf
          cases hc with
          | head => cases hf with | head => exact Nat.zero_le 5 | tail _ hf => cases hf with | head => exact Nat.zero_le 5 | tail _ h => cases h
          | tail _ h => cases h
        · cases hc with
          | head =>
            refine ⟨rfl, (fun _ ht => nomatch ht), fun _ _ hf => ?_⟩
            cases hf with | tail _ hf => cases hf with | tail _ h => cases h
          | tail _ h => cases h
    | 9 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hu1 : natBle (evalLevelZero u) 1 = true := (boolAndTrue hlvls).1
          have huLe1 : evalLevel (fun _ => 0) u ≤ 1 := natBleTrue hu1
          have huSucc : evalLevel (fun _ => 0) (.succ u) ≤ 5 := Nat.le_trans (Nat.succ_le_succ huLe1) (by omega)
          have hImax : evalLevel (fun p => evalLevel (fun _ => 0) (levelAt [u] p)) (.imax (.param 0) (.succ .zero)) ≤ 5 := by
            change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (evalLevel (fun _ => 0) u) 1 ≤ 5
            rw [imaxNatBridge]; unfold AczelUniverse.imaxNat
            exact Nat.max_le.mpr ⟨Nat.le_trans huLe1 (by omega), by omega⟩
          refine ⟨?_, fun c hc => ?_⟩
          · unfold IndInstLevelsOk
            refine And.intro (fun l hl => by cases hl with | head => exact Nat.le_trans huLe1 (by omega) | tail _ h => cases h)
              (And.intro (Nat.zero_le 5) (And.intro ⟨huSucc, hImax, trivial⟩ (And.intro trivial ?_)))
            intro c hc f hf
            cases hc with
            | head => cases hf with | head => exact Nat.le_trans huLe1 (by omega) | tail _ hf => cases hf with | head => exact Nat.zero_le 5 | tail _ h => cases h
            | tail _ h => cases h
          · cases hc with
            | head =>
              refine ⟨?_, (fun _ ht => nomatch ht), fun _ _ hf => ?_⟩
              · change tyLvlsOk 1 (.pi (.sort u) (.pi (.pi (.var 0) (.sort .zero))
                  (.pi (.var 1) (.pi (.app (.var 1) (.var 0)) (appList (.ind 9 [u]) [.var 3, .var 2]))))) = true
                dsimp only [appList, tyLvlsOk, tmLevelsLe, levelsLeZeroBool]
                have hu2 : natBle (evalLevelZero u) 2 = true := natBleOfLe (Nat.le_trans huLe1 (by omega))
                have hu3 : natBle (evalLevelZero u) 3 = true := natBleOfLe (Nat.le_trans huLe1 (by omega))
                rw [hu2, hu3]; rfl
              · cases hf with | tail _ hf => cases hf with | tail _ h => cases h
            | tail _ h => cases h
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  recInst := fun tag d recLvls hd hlen hlvls => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hv1 : natBle (evalLevelZero v) 1 = true := (boolAndTrue hlvls).1
          refine ⟨⟨?_, Nat.le_trans (natBleTrue hv1) (by omega)⟩, ?_⟩
          · unfold IndInstLevelsOk
            exact And.intro (fun _ h => nomatch h) (And.intro (Nat.zero_le 5) (And.intro trivial (And.intro trivial (fun _ hc => nomatch hc))))
          · change (natBle (evalLevelZero v) 3 && true) = true
            exact boolAndIntro (natBleOfLe (Nat.le_trans (natBleTrue hv1) (by omega))) rfl
    | 2 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v r1 =>
        cases r1 with
        | nil => cases hlen
        | cons u r2 =>
          cases r2 with
          | cons _ _ => cases hlen
          | nil =>
            have ⟨hv1, hr⟩ := boolAndTrue hlvls
            have hu1 : natBle (evalLevelZero u) 1 = true := (boolAndTrue hr).1
            refine ⟨recInstLevelsOkEq (Nat.le_trans (natBleTrue hv1) (by omega))
                (Nat.le_trans (Nat.succ_le_succ (natBleTrue hu1)) (by omega)), ?_⟩
            change tyLvlsOk 1 (.pi (.sort u) (.pi (.var 0)
              (.pi (.pi (.var 1) (.pi (appList (.ind 2 [u]) [.var 2, .var 1, .var 0]) (.sort v)))
                (.pi (appList (.var 0) [.var 1, appList (.ctor 2 0 [u]) [.var 2, .var 1]])
                  (.pi (.var 3) (.pi (appList (.ind 2 [u]) [.var 4, .var 3, .var 0])
                    (appList (.var 3) [.var 1, .var 0]))))))) = true
            dsimp only [appList, tyLvlsOk, tmLevelsLe, levelsLeZeroBool]
            have hu2 : natBle (evalLevelZero u) 2 = true := natBleOfLe (Nat.le_trans (natBleTrue hu1) (by omega))
            have hu3 : natBle (evalLevelZero u) 3 = true := natBleOfLe (Nat.le_trans (natBleTrue hu1) (by omega))
            have hv3 : natBle (evalLevelZero v) 3 = true := natBleOfLe (Nat.le_trans (natBleTrue hv1) (by omega))
            rw [hu1, hu2, hu3, hv3]; rfl
    | 4 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hv1 : natBle (evalLevelZero v) 1 = true := (boolAndTrue hlvls).1
          refine ⟨⟨?_, Nat.le_trans (natBleTrue hv1) (by omega)⟩, ?_⟩
          · unfold IndInstLevelsOk
            refine And.intro (fun _ h => nomatch h) (And.intro (show 1 ≤ 5 by omega) (And.intro trivial (And.intro trivial ?_)))
            intro c hc f hf
            cases hc with
            | head => cases hf
            | tail _ hc =>
              cases hc with
              | head => cases hf with | head => exact trivial | tail _ h => cases h
              | tail _ h => cases h
          · dsimp only [recType, descNat, recIndLvls, recMotiveLvl, motiveType, minorTypes, minorType,
              mkPis, instUnivList, instUnivTm, shiftTel, shiftList, shift, appList, paramVars,
              levelAt, substArgs, substArgsTel, List.map, List.append, List.length,
              tyLvlsOk, tmLevelsLe, levelsLeZeroBool]
            have hv3 : natBle (evalLevelZero v) 3 = true := natBleOfLe (Nat.le_trans (natBleTrue hv1) (by omega))
            rw [hv3]; rfl
    | 5 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hv1 : natBle (evalLevelZero v) 1 = true := (boolAndTrue hlvls).1
          refine ⟨⟨?_, Nat.le_trans (natBleTrue hv1) (by omega)⟩, ?_⟩
          · unfold IndInstLevelsOk
            refine And.intro (fun _ h => nomatch h)
              (And.intro (Nat.zero_le 5) (And.intro ⟨show 1 ≤ 5 by omega, show 1 ≤ 5 by omega, trivial⟩ (And.intro trivial ?_)))
            intro c hc f hf
            cases hc with
            | head => cases hf with | head => exact Nat.zero_le 5 | tail _ hf => cases hf with | head => exact Nat.zero_le 5 | tail _ h => cases h
            | tail _ h => cases h
          · dsimp only [recType, descAnd, recIndLvls, recMotiveLvl, motiveType, minorTypes, minorType,
              mkPis, instUnivList, instUnivTm, shiftTel, shiftList, shift, appList, paramVars,
              levelAt, substArgs, substArgsTel, List.map, List.append, List.length,
              tyLvlsOk, tmLevelsLe, levelsLeZeroBool]
            have hv3 : natBle (evalLevelZero v) 3 = true := natBleOfLe (Nat.le_trans (natBleTrue hv1) (by omega))
            rw [hv3]; rfl
    | 9 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hu1 : natBle (evalLevelZero u) 1 = true := (boolAndTrue hlvls).1
          have huLe1 : evalLevel (fun _ => 0) u ≤ 1 := natBleTrue hu1
          have huSucc : evalLevel (fun _ => 0) (.succ u) ≤ 5 := Nat.le_trans (Nat.succ_le_succ huLe1) (by omega)
          have hImax : evalLevel (fun p => evalLevel (fun _ => 0) (levelAt [u] p)) (.imax (.param 0) (.succ .zero)) ≤ 5 := by
            change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (evalLevel (fun _ => 0) u) 1 ≤ 5
            rw [imaxNatBridge]; unfold AczelUniverse.imaxNat
            exact Nat.max_le.mpr ⟨Nat.le_trans huLe1 (by omega), by omega⟩
          refine ⟨⟨?_, Nat.zero_le 5⟩, ?_⟩
          · unfold IndInstLevelsOk
            refine And.intro (fun l hl => by cases hl with | head => exact Nat.le_trans huLe1 (by omega) | tail _ h => cases h)
              (And.intro (Nat.zero_le 5) (And.intro ⟨huSucc, hImax, trivial⟩ (And.intro trivial ?_)))
            intro c hc f hf
            cases hc with
            | head => cases hf with | head => exact Nat.le_trans huLe1 (by omega) | tail _ hf => cases hf with | head => exact Nat.zero_le 5 | tail _ h => cases h
            | tail _ h => cases h
          · change tyLvlsOk 1 (.pi (.sort u) (.pi (.pi (.var 0) (.sort .zero))
              (.pi (.pi (appList (.ind 9 [u]) [.var 1, .var 0]) (.sort .zero))
                (.pi (.pi (.var 2) (.pi (.app (.var 2) (.var 0))
                  (.app (.var 2) (appList (.ctor 9 0 [u]) [.var 4, .var 3, .var 1, .var 0]))))
                  (.pi (appList (.ind 9 [u]) [.var 3, .var 2])
                    (.app (.var 2) (.var 0))))))) = true
            dsimp only [appList, tyLvlsOk, tmLevelsLe, levelsLeZeroBool]
            have hu2 : natBle (evalLevelZero u) 2 = true := natBleOfLe (Nat.le_trans huLe1 (by omega))
            have hu3 : natBle (evalLevelZero u) 3 = true := natBleOfLe (Nat.le_trans huLe1 (by omega))
            rw [hu1, hu2, hu3]; rfl
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  constInst := fun id ls hlen _ => by
    cases ls with
    | cons _ _ => cases hlen
    | nil =>
      refine ⟨?_, ?_, ?_⟩
      · cases id with
        | zero => exact constInstLevelsOkBoolSound (cFuel := 0) rfl
        | succ id' =>
          cases id' with
          | zero => exact constInstLevelsOkBoolSound (cFuel := 0) rfl
          | succ _ =>
            unfold ConstInstLevelsOk
            exact And.intro (fun _ h => nomatch h)
              (And.intro (fun _ h => by cases h) (fun _ h => by cases h))
      · intro ty hty
        cases id with
        | zero => cases Option.some.inj hty; rfl
        | succ id' => cases id' with | zero => cases Option.some.inj hty; rfl | succ _ => cases hty
      · intro body hdef
        cases id with
        | zero => cases Option.some.inj hdef; rfl
        | succ id' => cases id' with | zero => cases Option.some.inj hdef; rfl | succ _ => cases hdef

/-- **Concrete Non-Vacuity Theorem 1 (`concretePureLiConsistent`)**: Unconditional instantiation
    of `xingPureLiConsistent` on `concreteEnv` (`descFalse`, indexed `descEq`, recursive `descNat`,
    `descAnd`, `descExists`) and `concreteSig` (checked opaque `hiddenId`, `hiddenEqSymm`). -/
theorem concretePureLiConsistent :
    ¬ ∃ t, DHasTypeBound 5 concreteEnv concreteSig WallMask.li [] t (.ind tagFalse []) :=
  xingPureLiConsistent concretePureLiEnvWf concretePureLiSigWf rfl

/-- **Concrete Non-Vacuity Theorem 2a (`concreteCheckerBoundConsistent`)**: Unconditional
    instantiation of `xingCheckerBoundConsistent` on `concreteEnv` and `concreteSig`. -/
theorem concreteCheckerBoundConsistent :
    ∀ fuel t, dCheckFuelBound 5 concreteEnv concreteSig WallMask.li [] fuel t (.ind tagFalse []) = false :=
  xingCheckerBoundConsistent concretePureLiEnvWf concretePureLiSigWf rfl

/-- **Concrete Non-Vacuity Theorem 2b (`concreteCheckerConsistent`)**: Unconditional instantiation
    of `xingCheckerConsistent` on unmodified `XingDescCheck.dCheckFuel` over `concreteEnv` and
    `concreteSig`. -/
theorem concreteCheckerConsistent :
    ∀ fuel t, tmLevelsLe 1 t = true →
      dCheckFuel concreteEnv concreteSig WallMask.li [] fuel t (.ind tagFalse []) = false :=
  xingCheckerConsistent concretePureLiEnvWf concretePureLiSigWf concreteSmallEnvSig1 rfl

/-! ### Positive Acceptance Witnesses on `(concreteEnv, concreteSig)` -/

/-- Positive typing witness: `Eq.symm` at `Type 0` is accepted by `DHasTypeBound 5` in
    `(concreteEnv, concreteSig)`. -/
theorem concreteEqSymmTypedBound :
    DHasTypeBound 5 concreteEnv concreteSig WallMask.li []
      (eqSymmTm (.succ .zero)) (eqSymmTy (.succ .zero)) :=
  dValEqSymmTyped rfl (show 2 ≤ 5 by omega)

/-- Positive large-elimination typing witness: `Eq.subst` at `(Type 0, Type 0)` is accepted by
    `DHasTypeBound 5` in `(concreteEnv, concreteSig)`. -/
theorem concreteEqSubstTypedBound :
    DHasTypeBound 5 concreteEnv concreteSig WallMask.li []
      (eqSubstTm (.succ .zero) (.succ .zero)) (eqSubstTy (.succ .zero) (.succ .zero)) :=
  dValEqSubstTyped rfl (show 2 ≤ 5 by omega) (show 2 ≤ 5 by omega)

/-- Positive opaque-definition typing witness: checked `Hidden` constant `const 1 []`
    (`hiddenEqSymm`) is accepted by `DHasTypeBound 5` while refusing `δ`-unfolding. -/
theorem concreteHiddenEqSymmTypedBound :
    DHasTypeBound 5 concreteEnv concreteSig WallMask.li []
      (.const 1 []) (eqSymmTy (.succ .zero)) :=
  .const 1 [] (eqSymmTy (.succ .zero)) rfl rfl (wallLeRefl WallMask.li)
    (concreteSmallEnvSig1.constInst 1 [] rfl rfl).1

theorem concreteHiddenEqSymmOpaque : concreteSig.unfoldOf 1 = none := rfl

/-- Executable bounded-checker acceptance witnesses (`dCheckFuelBound 5`). -/
theorem concreteCheckerBoundAcceptsEqSymm :
    dCheckFuelBound 5 concreteEnv concreteSig WallMask.li [] 24
      (eqSymmTm (.succ .zero)) (eqSymmTy (.succ .zero)) = true := rfl

theorem concreteCheckerBoundAcceptsEqSubst :
    dCheckFuelBound 5 concreteEnv concreteSig WallMask.li [] 24
      (eqSubstTm (.succ .zero) (.succ .zero)) (eqSubstTy (.succ .zero) (.succ .zero)) = true := rfl

theorem concreteCheckerBoundAcceptsHiddenEqSymm :
    dCheckFuelBound 5 concreteEnv concreteSig WallMask.li [] 12
      (.const 1 []) (eqSymmTy (.succ .zero)) = true := rfl

/-- Executable unmodified-checker acceptance witnesses (`XingDescCheck.dCheckFuel`). -/
theorem concreteCheckerAcceptsEqSymm :
    dCheckFuel concreteEnv concreteSig WallMask.li [] 24
      (eqSymmTm (.succ .zero)) (eqSymmTy (.succ .zero)) = true := rfl

theorem concreteCheckerAcceptsEqSubst :
    dCheckFuel concreteEnv concreteSig WallMask.li [] 24
      (eqSubstTm (.succ .zero) (.succ .zero)) (eqSubstTy (.succ .zero) (.succ .zero)) = true := rfl

theorem concreteCheckerAcceptsHiddenEqSymm :
    dCheckFuel concreteEnv concreteSig WallMask.li [] 12
      (.const 1 []) (eqSymmTy (.succ .zero)) = true := rfl

theorem concreteEqSymmLevelsLe1 : tmLevelsLe 1 (eqSymmTm (.succ .zero)) = true := rfl

/-! ## 9. Polymorphic `cast.{u}`, Mixed-Wall Zero-Pollution, and Full `wenCoreDescEnv` Witnesses -/

/-! ### 9.1 Universe-Polymorphic `cast.{u}` (`u ∈ {0..3}`) and Mixed-Wall `WallMask.yun` `False`-Axiom Witness -/

/-- Type of universe-polymorphic `cast.{u} : Π (A B : Sort u), Eq.{u+1} (Sort u) A B → A → B`. -/
def castTy (u : XingLevel) : DTm :=
  .pi (.sort u)
    (.pi (.sort u)
      (.pi (appList (.ind tagEq [.succ u]) [.sort u, .var 1, .var 0])
        (.pi (.var 2) (.var 2))))

/-- Proof term of `cast.{u}` via `Eq.rec.{u, u+1}` with motive `λ (X : Sort u) (_ : Eq A X), X`. -/
def castTm (u : XingLevel) : DTm :=
  .lam (.sort u)
    (.lam (.sort u)
      (.lam (appList (.ind tagEq [.succ u]) [.sort u, .var 1, .var 0])
        (.lam (.var 2)
          (appList (.recTm tagEq [u, .succ u])
            [.sort u, .var 3,
             .lam (.sort u)
               (.lam (appList (.ind tagEq [.succ u]) [.sort u, .var 4, .var 0]) (.var 1)),
             .var 0, .var 2, .var 1]))))

private theorem dValCastTyped {val : Nat → Nat} {env : DescIndEnv} {sig : DSig}
    {u : XingLevel} (hEq : env tagEq = some descEq)
    (hu : evalLevel val (.succ (.succ u)) ≤ 5) :
    DHasTypeVal val 5 env sig WallMask.li [] (castTm u) (castTy u) := by
  have hu1 : evalLevel val (.succ u) ≤ 5 := Nat.le_trans (Nat.le_succ _) hu
  have hu0 : evalLevel val u ≤ 5 := Nat.le_trans (Nat.le_succ _) hu1
  unfold castTm castTy
  refine .lam (.sort u hu1) (.lam (.sort u hu1) (.lam (l := .zero) ?_ (.lam (l := u) (.var rfl) ?_)))
  · exact dValEqAppTyped hEq hu (.sort u hu1) (.var rfl) (.var rfl)
  · let Γ₄ : List DCtxEntry :=
      [.bind (.var 2),
       .bind (appList (.ind tagEq [.succ u]) [.sort u, .var 1, .var 0]),
       .bind (.sort u), .bind (.sort u)]
    let m : DTm := .lam (.sort u)
      (.lam (appList (.ind tagEq [.succ u]) [.sort u, .var 4, .var 0]) (.var 1))
    let reflA : DTm := appList (.ctor tagEq 0 [.succ u]) [.sort u, .var 3]
    have hSortU : DHasTypeVal val 5 env sig WallMask.li Γ₄ (.sort u) (.sort (.succ u)) := .sort u hu1
    have hA : DHasTypeVal val 5 env sig WallMask.li Γ₄ (.var 3) (.sort u) := .var rfl
    have hB : DHasTypeVal val 5 env sig WallMask.li Γ₄ (.var 2) (.sort u) := .var rfl
    have hh : DHasTypeVal val 5 env sig WallMask.li Γ₄ (.var 1)
        (appList (.ind tagEq [.succ u]) [.sort u, .var 3, .var 2]) := .var rfl
    have hx : DHasTypeVal val 5 env sig WallMask.li Γ₄ (.var 0) (.var 3) := .var rfl
    have hE : DHasTypeVal val 5 env sig WallMask.li (.bind (.sort u) :: Γ₄)
        (appList (.ind tagEq [.succ u]) [.sort u, .var 4, .var 0]) (.sort .zero) :=
      dValEqAppTyped hEq hu (.sort u hu1) (.var rfl) (.var rfl)
    have hm : DHasTypeVal val 5 env sig WallMask.li Γ₄ m
        (.pi (.sort u) (.pi (appList (.ind tagEq [.succ u]) [.sort u, .var 4, .var 0]) (.sort u))) :=
      .lam hSortU (.lam hE (.var rfl))
    have hRefl : DHasTypeVal val 5 env sig WallMask.li Γ₄ reflA
        (appList (.ind tagEq [.succ u]) [.sort u, .var 3, .var 3]) :=
      dValEqReflTyped hEq hu hSortU hA
    have hBetaRefl : DEqTmVal val 5 env sig WallMask.li Γ₄
        (appList m [.var 3, reflA]) (.var 3) (.sort u) :=
      .trans (.appCong (.beta hSortU (.lam hE (DHasTypeVal.var (k := 1) (T := .sort u) rfl)) hA) (.refl hRefl))
        (.beta (dValEqAppTyped hEq hu hSortU hA hA) (DHasTypeVal.var (k := 4) (T := .sort u) rfl) hRefl)
    have hBetaB : DEqTmVal val 5 env sig WallMask.li Γ₄
        (appList m [.var 2, .var 1]) (.var 2) (.sort u) :=
      .trans (.appCong (.beta hSortU (.lam hE (DHasTypeVal.var (k := 1) (T := .sort u) rfl)) hB) (.refl hh))
        (.beta (dValEqAppTyped hEq hu hSortU hA hB) (DHasTypeVal.var (k := 3) (T := .sort u) rfl) hh)
    have hMin : DHasTypeVal val 5 env sig WallMask.li Γ₄ (.var 0) (appList m [.var 3, reflA]) :=
      .conv hx (.app (.app hm hA) hRefl) (.symm hBetaRefl)
    have hRec : DHasTypeVal val 5 env sig WallMask.li Γ₄ (.recTm tagEq [u, .succ u])
        (recType tagEq descEq [u, .succ u]) :=
      .recTm tagEq [u, .succ u] descEq hEq rfl (recInstLevelsOkEq hu0 hu)
    have h1 := DHasTypeVal.app hRec hSortU
    have h2 := DHasTypeVal.app h1 hA
    have h3 := DHasTypeVal.app h2 hm
    have h4 := DHasTypeVal.app h3 hMin
    have h5 := DHasTypeVal.app h4 hB
    have h6 := DHasTypeVal.app h5 hh
    exact .conv h6 hB hBetaB

/-- Mixed-wall signature combining:
    - `id = 0`: universe-polymorphic `cast.{u}` (`arity = 1`, `isHidden = false`, `WallMask.li`),
      which previously broke `PureLiSigWf` under `tmSortsOkVal` and now passes under `TmInstOk`;
    - `id = 1`: an uninhabited `False` axiom (`arity = 0`, `defOf = none`) declared at `WallMask.yun`. -/
def mixedCastAndYunFalseSig : DSig where
  arity := fun id => match id with | 0 => 1 | _ => 0
  tyOf := fun id => match id with
    | 0 => some (castTy (.param 0))
    | 1 => some (.ind tagFalse [])
    | _ => none
  defOf := fun id => match id with
    | 0 => some (castTm (.param 0))
    | _ => none
  isHidden := fun _ => false
  wallOf := fun id => match id with
    | 0 => WallMask.li
    | 1 => WallMask.yunBit
    | _ => WallMask.li

private theorem concreteEnvTypesWfOfEmptyConst {sig : DSig} : DescEnvTypesWf concreteEnv sig where
  arityTyped := fun tag d lvls hd hlen => by
    match tag with
    | 0 => cases Option.some.inj hd; exact ⟨_, .sort .zero⟩
    | 2 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => cases hlen
      | cons u r =>
        cases r with
        | cons _ _ => cases hlen
        | nil => exact ⟨_, .pi (.sort u) (.pi (.var rfl) (.pi (.var rfl) (.sort .zero)))⟩
    | 4 => cases Option.some.inj hd; exact ⟨_, .sort (.succ .zero)⟩
    | 5 => cases Option.some.inj hd; exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero) (.sort .zero))⟩
    | 9 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => cases hlen
      | cons u r =>
        cases r with
        | cons _ _ => cases hlen
        | nil => exact ⟨_, .pi (.sort u) (.pi (.pi (.var rfl) (.sort .zero)) (.sort .zero))⟩
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  ctorTyped := fun tag ci d c lvls hd hgc hlen => by
    match tag with
    | 0 => cases Option.some.inj hd; cases ci <;> cases hgc
    | 2 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero =>
        cases Option.some.inj hgc
        cases lvls with
        | nil => cases hlen
        | cons u r =>
          cases r with
          | cons _ _ => cases hlen
          | nil =>
            have hEq : ∀ {Γ : List DCtxEntry} {A a b : DTm},
                DHasType concreteEnv sig WallMask.li Γ A (.sort u) →
                DHasType concreteEnv sig WallMask.li Γ a A →
                DHasType concreteEnv sig WallMask.li Γ b A →
                DHasType concreteEnv sig WallMask.li Γ (appList (.ind tagEq [u]) [A, a, b]) (.sort .zero) := by
              intro Γ A a b hA ha hb
              have h1 := DHasType.app (.ind tagEq [u] descEq rfl rfl) hA
              have h2 := DHasType.app h1 ha
              change DHasType concreteEnv sig WallMask.li Γ (appList (.ind tagEq [u]) [A, a])
                (.pi (substAt 0 a (shift 1 0 A)) (.sort .zero)) at h2
              rw [substShift 0 a A] at h2; exact .app h2 hb
            exact ⟨_, .pi (.sort u) (.pi (.var rfl) (hEq (.var rfl) (.var rfl) (.var rfl)))⟩
    | 4 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        cases ci with
        | zero => cases Option.some.inj hgc; exact ⟨_, .ind tagNat [] descNat rfl rfl⟩
        | succ ci' =>
          cases ci' with
          | zero => cases Option.some.inj hgc; exact ⟨_, .pi (.ind tagNat [] descNat rfl rfl) (.ind tagNat [] descNat rfl rfl)⟩
          | succ _ => cases hgc
    | 5 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        cases ci with
        | succ _ => cases hgc
        | zero =>
          cases Option.some.inj hgc
          exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero) (.pi (.var rfl) (.pi (.var rfl)
            (.app (.app (.ind tagAnd [] descAnd rfl rfl) (.var rfl)) (.var rfl)))))⟩
    | 9 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero =>
        cases Option.some.inj hgc
        cases lvls with
        | nil => cases hlen
        | cons u r =>
          cases r with
          | cons _ _ => cases hlen
          | nil =>
            exact ⟨_, .pi (.sort u) (.pi (.pi (.var rfl) (.sort .zero)) (.pi (.var rfl)
              (.pi (.app (A := .var 2) (B := .sort .zero) (.var rfl) (.var rfl))
                (.app (.app (.ind tagExists [u] descExists rfl rfl) (.var rfl)) (.var rfl)))))⟩
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  recTyped := fun tag d recLvls hd hlen => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v r =>
        cases r with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, .pi (.pi (.ind tagFalse [] descFalse rfl rfl) (.sort v))
            (.pi (.ind tagFalse [] descFalse rfl rfl)
              (.app (A := .ind tagFalse []) (B := .sort v) (.var rfl) (.var rfl)))⟩
    | 2 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v r1 =>
        cases r1 with
        | nil => cases hlen
        | cons u r2 =>
          cases r2 with
          | cons _ _ => cases hlen
          | nil =>
            have hEq : ∀ {Γ : List DCtxEntry} {A a b : DTm},
                DHasType concreteEnv sig WallMask.li Γ A (.sort u) →
                DHasType concreteEnv sig WallMask.li Γ a A →
                DHasType concreteEnv sig WallMask.li Γ b A →
                DHasType concreteEnv sig WallMask.li Γ (appList (.ind tagEq [u]) [A, a, b]) (.sort .zero) := by
              intro Γ A a b hA ha hb
              have h1 := DHasType.app (.ind tagEq [u] descEq rfl rfl) hA
              have h2 := DHasType.app h1 ha
              change DHasType concreteEnv sig WallMask.li Γ (appList (.ind tagEq [u]) [A, a])
                (.pi (substAt 0 a (shift 1 0 A)) (.sort .zero)) at h2
              rw [substShift 0 a A] at h2; exact .app h2 hb
            have hRefl : ∀ {Γ : List DCtxEntry} {A a : DTm},
                DHasType concreteEnv sig WallMask.li Γ A (.sort u) →
                DHasType concreteEnv sig WallMask.li Γ a A →
                DHasType concreteEnv sig WallMask.li Γ (appList (.ctor tagEq 0 [u]) [A, a])
                  (appList (.ind tagEq [u]) [A, a, a]) := by
              intro Γ A a hA ha
              have h1 := DHasType.app (.ctor tagEq 0 [u] descEq { fields := [], retIndices := [.var 0] } rfl rfl rfl) hA
              have h2 := DHasType.app h1 ha
              change DHasType concreteEnv sig WallMask.li Γ (appList (.ctor tagEq 0 [u]) [A, a])
                (appList (.ind tagEq [u]) [substAt 0 a (shift 1 0 A), a, a]) at h2
              rw [substShift 0 a A] at h2; exact h2
            let ΓRet : List DCtxEntry :=
              [.bind (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]), .bind (.var 3),
               .bind (appList (.var 0) [.var 1, appList (.ctor tagEq 0 [u]) [.var 2, .var 1]]),
               .bind (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v))),
               .bind (.var 0), .bind (.sort u)]
            have hRet : DHasType concreteEnv sig WallMask.li ΓRet (appList (.var 3) [.var 1, .var 0]) (.sort v) := by
              have hm : DHasType concreteEnv sig WallMask.li ΓRet (.var 3)
                  (.pi (.var 5) (.pi (appList (.ind tagEq [u]) [.var 6, .var 5, .var 0]) (.sort v))) := .var rfl
              exact .app (.app hm (.var rfl)) (.var rfl)
            let ΓMin : List DCtxEntry :=
              [.bind (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v))),
               .bind (.var 0), .bind (.sort u)]
            have hMin : DHasType concreteEnv sig WallMask.li ΓMin
                (appList (.var 0) [.var 1, appList (.ctor tagEq 0 [u]) [.var 2, .var 1]]) (.sort v) := by
              have hm : DHasType concreteEnv sig WallMask.li ΓMin (.var 0)
                  (.pi (.var 2) (.pi (appList (.ind tagEq [u]) [.var 3, .var 2, .var 0]) (.sort v))) := .var rfl
              exact .app (.app hm (.var rfl)) (hRefl (.var rfl) (.var rfl))
            have hMaj : DHasType concreteEnv sig WallMask.li
                [.bind (.var 3),
                 .bind (appList (.var 0) [.var 1, appList (.ctor tagEq 0 [u]) [.var 2, .var 1]]),
                 .bind (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v))),
                 .bind (.var 0), .bind (.sort u)]
                (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) (.sort .zero) :=
              hEq (.var rfl) (.var rfl) (.var rfl)
            have hMot : DHasType concreteEnv sig WallMask.li [.bind (.var 0), .bind (.sort u)]
                (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v)))
                (.sort (.imax u (.imax .zero (.succ v)))) :=
              .pi (.var rfl) (.pi (hEq (.var rfl) (.var rfl) (.var rfl)) (.sort v))
            exact ⟨_, .pi (.sort u) (.pi (.var rfl) (.pi hMot (.pi hMin (.pi (.var rfl) (.pi hMaj hRet)))))⟩
    | 4 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v r =>
        cases r with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, .pi (.pi (.ind tagNat [] descNat rfl rfl) (.sort v))
            (.pi (.app (A := .ind tagNat []) (B := .sort v) (.var rfl) (.ctor tagNat 0 [] descNat _ rfl rfl rfl))
              (.pi (.pi (.ind tagNat [] descNat rfl rfl)
                (.pi (.app (A := .ind tagNat []) (B := .sort v) (.var rfl) (.var rfl))
                  (.app (A := .ind tagNat []) (B := .sort v) (.var rfl)
                    (.app (.ctor tagNat 1 [] descNat _ rfl rfl rfl) (.var rfl)))))
                (.pi (.ind tagNat [] descNat rfl rfl)
                  (.app (A := .ind tagNat []) (B := .sort v) (.var rfl) (.var rfl)))))⟩
    | 5 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v r =>
        cases r with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero)
            (.pi (.pi (.app (.app (.ind tagAnd [] descAnd rfl rfl) (.var rfl)) (.var rfl)) (.sort v))
              (.pi (.pi (.var rfl) (.pi (.var rfl)
                (.app (A := appList (.ind tagAnd []) [.var 4, .var 3]) (B := .sort v) (.var rfl)
                  (.app (.app (.app (.app (.ctor tagAnd 0 [] descAnd _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl)) (.var rfl)))))
                (.pi (.app (.app (.ind tagAnd [] descAnd rfl rfl) (.var rfl)) (.var rfl))
                  (.app (A := appList (.ind tagAnd []) [.var 4, .var 3]) (B := .sort v) (.var rfl) (.var rfl))))))⟩
    | 9 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons u r =>
        cases r with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, .pi (.sort u) (.pi (.pi (.var rfl) (.sort .zero))
            (.pi (.pi (.app (.app (.ind tagExists [u] descExists rfl rfl) (.var rfl)) (.var rfl)) (.sort .zero))
              (.pi (.pi (.var rfl) (.pi (.app (A := .var 3) (B := .sort .zero) (.var rfl) (.var rfl))
                (.app (A := appList (.ind tagExists [u]) [.var 4, .var 3]) (B := .sort .zero) (.var rfl)
                  (.app (.app (.app (.app (.ctor tagExists 0 [u] descExists _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl)) (.var rfl)))))
                (.pi (.app (.app (.ind tagExists [u] descExists rfl rfl) (.var rfl)) (.var rfl))
                  (.app (A := appList (.ind tagExists [u]) [.var 4, .var 3]) (B := .sort .zero) (.var rfl) (.var rfl))))))⟩
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  fieldsTyped := fun tag ci d c lvls hd hgc hlen => by
    match tag with
    | 0 => cases Option.some.inj hd; cases ci <;> cases hgc
    | 2 => cases Option.some.inj hd; cases ci with | succ _ => cases hgc | zero => cases Option.some.inj hgc; trivial
    | 4 =>
      cases Option.some.inj hd
      cases ci with
      | zero => cases Option.some.inj hgc; trivial
      | succ ci' => cases ci' with | zero => cases Option.some.inj hgc; exact ⟨trivial, trivial⟩ | succ _ => cases hgc
    | 5 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero =>
        cases Option.some.inj hgc
        cases lvls with | cons _ _ => cases hlen | nil => exact ⟨.var rfl, .var rfl, trivial⟩
    | 9 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero =>
        cases Option.some.inj hgc
        cases lvls with
        | nil => cases hlen
        | cons u r =>
          cases r with
          | cons _ _ => cases hlen
          | nil => exact ⟨.var rfl, .app (A := .var 2) (B := .sort .zero) (.var rfl) (.var rfl), trivial⟩
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd

private theorem concretePureLiEnvWfAny {sig : DSig} : PureLiEnvWf 5 concreteEnv sig where
  envWf := concreteEnvWf
  envTypesWf := concreteEnvTypesWfOfEmptyConst
  envWallLi := fun tag d hd => by
    match tag with
    | 0 => cases Option.some.inj hd; exact ⟨trivial, trivial, fun _ hc => nomatch hc⟩
    | 2 =>
      cases Option.some.inj hd
      refine ⟨⟨rfl, rfl, trivial⟩, ⟨rfl, trivial⟩, fun c hc => ?_⟩
      cases hc with | head => exact ⟨(fun _ hf => nomatch hf), rfl⟩ | tail _ h => cases h
    | 4 =>
      cases Option.some.inj hd
      refine ⟨trivial, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨(fun _ hf => nomatch hf), rfl⟩
      | tail _ hc =>
        cases hc with
        | head => refine ⟨fun f hf => ?_, rfl⟩; cases hf with | head => exact ⟨trivial, rfl⟩ | tail _ h => cases h
        | tail _ h => cases h
    | 5 =>
      cases Option.some.inj hd
      refine ⟨⟨rfl, rfl, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with
      | head =>
        refine ⟨fun f hf => ?_, rfl⟩
        cases hf with | head => rfl | tail _ hf => cases hf with | head => rfl | tail _ h => cases h
      | tail _ h => cases h
    | 9 =>
      cases Option.some.inj hd
      refine ⟨⟨rfl, rfl, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with
      | head =>
        refine ⟨fun f hf => ?_, rfl⟩
        cases hf with | head => rfl | tail _ hf => cases hf with | head => rfl | tail _ h => cases h
      | tail _ h => cases h
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  noRecRef := fun tag d hd => by
    match tag with | 0 | 2 | 4 | 5 | 9 => cases Option.some.inj hd; rfl | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  indConstDeps := fun tag d hd cid hm => by
    match tag with | 0 | 2 | 4 | 5 | 9 => cases Option.some.inj hd; exact Bool.noConfusion hm | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  indTypedVal := fun tag d hd val hok => by
    match tag with
    | 0 => cases Option.some.inj hd; exact ⟨trivial, trivial, fun _ hc => nomatch hc⟩
    | 2 =>
      cases Option.some.inj hd
      have h0 : evalLevel val (.succ (.param 0)) ≤ 5 := hok.2.1.1
      refine ⟨⟨.sort (.param 0) h0, .var rfl, trivial⟩, ⟨.var rfl, trivial⟩, fun c hc => ?_⟩
      cases hc with | head => exact ⟨trivial, .var rfl, trivial⟩ | tail _ h => cases h
    | 4 =>
      cases Option.some.inj hd
      refine ⟨trivial, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨trivial, trivial⟩
      | tail _ hc =>
        cases hc with | head => exact ⟨⟨trivial, trivial, trivial⟩, trivial⟩ | tail _ h => cases h
    | 5 =>
      cases Option.some.inj hd
      have h15 : evalLevel val (.succ .zero) ≤ 5 := show 1 ≤ 5 by omega
      refine ⟨⟨.sort .zero h15, .sort .zero h15, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with | head => exact ⟨⟨.var rfl, .var rfl, trivial⟩, trivial⟩ | tail _ h => cases h
    | 9 =>
      cases Option.some.inj hd
      have h0 : evalLevel val (.succ (.param 0)) ≤ 5 := hok.2.1.1
      have h0' : evalLevel val (.param 0) ≤ 5 := Nat.le_trans (Nat.le_succ _) h0
      have h15 : evalLevel val (.succ .zero) ≤ 5 := show 1 ≤ 5 by omega
      refine ⟨⟨.sort (.param 0) h0, .pi (.var rfl) (.sort .zero h15) h0' h15, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨⟨.var rfl, .app (A := .var 2) (B := .sort .zero) (.var rfl) (.var rfl), trivial⟩, trivial⟩
      | tail _ h => cases h
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd

/-- Unconditional proof that the pure-`WallMask.li` projection of `mixedCastAndYunFalseSig`
    (containing universe-polymorphic `cast.{u}` while erasing the `WallMask.yun` `False` axiom)
    satisfies `PureLiSigWf 5`. -/
theorem mixedCastPureLiSigWf :
    PureLiSigWf 5 concreteEnv (sigFilterLi mixedCastAndYunFalseSig) where
  sigWf := {
    closedTy := fun id ty h => by cases id with | zero => cases Option.some.inj h; rfl | succ id' => cases id' <;> cases h
    closedDef := fun id body h => by cases id with | zero => cases Option.some.inj h; rfl | succ id' => cases id' <;> cases h
    univTy := fun id ty h => by cases id with | zero => cases Option.some.inj h; rfl | succ id' => cases id' <;> cases h
    univDef := fun id body h => by cases id with | zero => cases Option.some.inj h; rfl | succ id' => cases id' <;> cases h
    wallBound := fun id body h => by cases id with | zero => cases Option.some.inj h; exact wallLeRefl _ | succ id' => cases id' <;> cases h
    declOrdered := ⟨fun id => id, fun id t ht c hc => by
      cases ht with
      | inl h => cases id with | zero => cases Option.some.inj h; exact Bool.noConfusion hc | succ id' => cases id' <;> cases h
      | inr h => cases id with | zero => cases Option.some.inj h; exact Bool.noConfusion hc | succ id' => cases id' <;> cases h⟩
    noAxiomLi := fun id ty hty hdef => by cases id with | zero => cases hdef | succ id' => cases id' <;> cases hty
    fieldsConstSafe := fun tag d hd _ hm => by
      match tag with
      | 0 | 2 | 4 | 5 | 9 => cases Option.some.inj hd; exact Bool.noConfusion hm
      | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  }
  sigDefsWf := {
    tyTyped := fun id ty h => by
      cases id with
      | succ id' => cases id' <;> cases h
      | zero =>
        cases Option.some.inj h
        have hEq : ∀ {Γ : List DCtxEntry} {A a b : DTm},
            DHasType concreteEnv (sigFilterLi mixedCastAndYunFalseSig) WallMask.li Γ A (.sort (.succ (.param 0))) →
            DHasType concreteEnv (sigFilterLi mixedCastAndYunFalseSig) WallMask.li Γ a A →
            DHasType concreteEnv (sigFilterLi mixedCastAndYunFalseSig) WallMask.li Γ b A →
            DHasType concreteEnv (sigFilterLi mixedCastAndYunFalseSig) WallMask.li Γ
              (appList (.ind tagEq [.succ (.param 0)]) [A, a, b]) (.sort .zero) := by
          intro Γ A a b hA ha hb
          have h1 := DHasType.app (.ind tagEq [.succ (.param 0)] descEq rfl rfl) hA
          have h2 := DHasType.app h1 ha
          change DHasType concreteEnv (sigFilterLi mixedCastAndYunFalseSig) WallMask.li Γ
            (appList (.ind tagEq [.succ (.param 0)]) [A, a])
            (.pi (substAt 0 a (shift 1 0 A)) (.sort .zero)) at h2
          rw [substShift 0 a A] at h2; exact .app h2 hb
        exact ⟨_, .pi (.sort (.param 0)) (.pi (.sort (.param 0))
          (.pi (hEq (.sort (.param 0)) (.var rfl) (.var rfl)) (.pi (.var rfl) (.var rfl))))⟩
    defTyped := fun id ty body hty hdef => by
      cases id with
      | succ id' => cases id' <;> cases hty
      | zero =>
        cases Option.some.inj hty; cases Option.some.inj hdef
        exact dHasTypeValToDHasType (dValCastTyped (val := fun _ => 0) (u := .param 0) rfl (show 2 ≤ 5 by omega))
  }
  wallLi := fun _ => rfl
  declTyped := ⟨fun id => id,
    (fun id t ht c hc => by
      cases ht with
      | inl h => cases id with | zero => cases Option.some.inj h; exact Bool.noConfusion hc | succ id' => cases id' <;> cases h
      | inr h => cases id with | zero => cases Option.some.inj h; exact Bool.noConfusion hc | succ id' => cases id' <;> cases h),
    (fun tag id ty body hDeps hty hdef val _ hTyOk _ => by
      cases id with
      | succ id' => cases id' <;> cases hty
      | zero =>
        cases Option.some.inj hty; cases Option.some.inj hdef
        cases hDeps with
        | mk _ htyI _ _ _ =>
          have hLt : tmIndsLt tag (castTy (.param 0)) = true := htyI _ rfl
          simp only [castTy, appList, tmIndsLt, Bool.true_and, Bool.and_true, Bool.and_self] at hLt
          have h2Lt : 2 < tag := natBltTrueLt hLt
          have hEqBelow : envBelow tag concreteEnv tagEq = some descEq := by
            unfold envBelow tagEq; rw [if_pos h2Lt]; rfl
          cases hTyOk with
          | pi _ hP1 =>
            cases hP1 with
            | pi _ hP2 =>
              cases hP2 with
              | pi hEqOk _ =>
                cases hEqOk with
                | app hEq2 _ =>
                  cases hEq2 with
                  | app hEq1 _ =>
                    cases hEq1 with
                    | app hIndOk _ =>
                      cases hIndOk with
                      | ind _ _ _ hIndF =>
                        have hOk := hIndF descEq hEqBelow
                        exact dValCastTyped hEqBelow hOk.2.2.1.1)⟩

/-- `TmInstOk` cleanly rejects `cast.{4}` (whose body requires `Eq.{5}` at parameter level `6 > 5`),
    while accepting `cast.{0..3}`! -/
theorem castRejectedAtLevel4 :
    ¬ TmInstOk concreteEnv (sigFilterLi mixedCastAndYunFalseSig) (fun _ => 4) 5 (castTy (.param 0)) := by
  intro h
  cases h with
  | pi _ h1 =>
    cases h1 with
    | pi _ h2 =>
      cases h2 with
      | pi h3 _ =>
        cases h3 with
        | app h4 _ =>
          cases h4 with
          | app h5 _ =>
            cases h5 with
            | app h6 _ =>
              cases h6 with
              | ind _ _ _ hInd =>
                have hLe : 6 ≤ 5 := (hInd descEq rfl).2.2.1.1
                omega

/-- Unconditional mixed-wall declarative consistency on `mixedCastAndYunFalseSig` (which contains
    polymorphic `cast.{u}` at `WallMask.li` AND a `False` axiom at `WallMask.yun`). -/
theorem concreteMixedCastPureLiConsistent :
    ¬ ∃ t, DHasTypeBound 5 concreteEnv mixedCastAndYunFalseSig WallMask.li [] t (.ind tagFalse []) :=
  xingPureLiMixedConsistent concretePureLiEnvWfAny mixedCastPureLiSigWf rfl

/-- Unconditional mixed-wall bounded-checker consistency on `mixedCastAndYunFalseSig`. -/
theorem concreteMixedCastCheckerBoundConsistent :
    ∀ fuel t, dCheckFuelBound 5 concreteEnv mixedCastAndYunFalseSig WallMask.li [] fuel t (.ind tagFalse []) = false :=
  xingCheckerBoundMixedConsistent concretePureLiEnvWfAny mixedCastPureLiSigWf rfl

/-- Executable acceptance of polymorphic `cast.{u}` at `u = 0, 1, 3` in `dCheckFuelBound 5`
    over `mixedCastAndYunFalseSig`, alongside immediate rejection of the `WallMask.yun` `False` axiom. -/
theorem concreteMixedAcceptsCast0 :
    dCheckFuelBound 5 concreteEnv mixedCastAndYunFalseSig WallMask.li [] 24
      (.const 0 [.zero]) (castTy .zero) = true := rfl

theorem concreteMixedAcceptsCast1 :
    dCheckFuelBound 5 concreteEnv mixedCastAndYunFalseSig WallMask.li [] 24
      (.const 0 [.succ .zero]) (castTy (.succ .zero)) = true := rfl

theorem concreteMixedAcceptsCast3 :
    dCheckFuelBound 5 concreteEnv mixedCastAndYunFalseSig WallMask.li [] 24
      (.const 0 [.succ (.succ (.succ .zero))]) (castTy (.succ (.succ (.succ .zero)))) = true := rfl

theorem concreteMixedRejectsYunFalseBound :
    dCheckFuelBound 5 concreteEnv mixedCastAndYunFalseSig WallMask.li [] 12
      (.const 1 []) (.ind tagFalse []) = false := rfl

/-- Mixed-wall `SmallEnvSig1` witness pairing `concreteSig` (`WallMask.li` definitions) with an
    uninhabited `WallMask.yun` `False` axiom (`id = 2`) for unmodified `XingDescCheck.dCheckFuel`. -/
def mixedSmallYunFalseSig : DSig where
  arity := fun _ => 0
  tyOf := fun id => match id with
    | 0 => some (.pi (.sort .zero) (.sort .zero))
    | 1 => some (eqSymmTy (.succ .zero))
    | 2 => some (.ind tagFalse [])
    | _ => none
  defOf := fun id => match id with
    | 0 => some (.lam (.sort .zero) (.var 0))
    | 1 => some (eqSymmTm (.succ .zero))
    | _ => none
  isHidden := fun _ => true
  wallOf := fun id => match id with | 2 => WallMask.yunBit | _ => WallMask.li

private theorem sigFilterLiMixedSmallEq :
    sigFilterLi mixedSmallYunFalseSig = concreteSig := by
  have hTy : (sigFilterLi mixedSmallYunFalseSig).tyOf = concreteSig.tyOf := funext fun id => by
    cases id with | zero => rfl | succ id' => cases id' with | zero => rfl | succ id'' => cases id'' <;> rfl
  have hDef : (sigFilterLi mixedSmallYunFalseSig).defOf = concreteSig.defOf := funext fun id => by
    cases id with | zero => rfl | succ id' => cases id' with | zero => rfl | succ id'' => cases id'' <;> rfl
  unfold sigFilterLi mixedSmallYunFalseSig concreteSig at hTy hDef ⊢
  dsimp only at hTy hDef ⊢
  exact congrArg (fun t => DSig.mk (fun _ => 0) t _ (fun _ => true) (fun _ => WallMask.li)) hTy |>.trans
    (congrArg (fun d => DSig.mk (fun _ => 0) concreteSig.tyOf d (fun _ => true) (fun _ => WallMask.li)) hDef)

/-- **Concrete Mixed-Wall Unmodified-Checker Consistency (`concreteMixedCheckerConsistent`)**:
    Unconditional instantiation of `xingCheckerMixedConsistent` on `mixedSmallYunFalseSig`, which
    declares an uninhabited `False` axiom (`id = 2`) at `WallMask.yun` alongside `WallMask.li`
    definitions: unmodified `XingDescCheck.dCheckFuel` rejects every `tmLevelsLe 1` term at
    `descFalse` under `WallMask.li`. -/
theorem concreteMixedCheckerConsistent :
    ∀ fuel t, tmLevelsLe 1 t = true →
      dCheckFuel concreteEnv mixedSmallYunFalseSig WallMask.li [] fuel t (.ind tagFalse []) = false :=
  xingCheckerMixedConsistent
    (sigFilterLiMixedSmallEq.symm ▸ concretePureLiEnvWf)
    (sigFilterLiMixedSmallEq.symm ▸ concretePureLiSigWf)
    (sigFilterLiMixedSmallEq.symm ▸ concreteSmallEnvSig1) rfl

theorem concreteMixedRejectsYunFalse :
    dCheckFuel concreteEnv mixedSmallYunFalseSig WallMask.li [] 12
      (.const 2 []) (.ind tagFalse []) = false := rfl

/-! ### 9.2 Full 15/15 `wenCoreDescEnv` Consistency & `SmallEnvSig2` Witness -/

private theorem shift1Twice (t : DTm) : shift 1 0 (shift 1 0 t) = shift 2 0 t :=
  shiftAdd 1 1 0 t

private theorem shift1Thrice (t : DTm) : shift 1 0 (shift 1 0 (shift 1 0 t)) = shift 3 0 t := by
  rw [shiftAdd 1 1 0 t, shiftAdd 2 1 0 t]

private theorem shift1Quad (t : DTm) : shift 1 0 (shift 1 0 (shift 1 0 (shift 1 0 t))) = shift 4 0 t := by
  rw [shiftAdd 1 1 0 t, shiftAdd 2 1 0 t, shiftAdd 3 1 0 t]

private theorem substShiftZero (n : Nat) (s t : DTm) :
    substAt n (shift n 0 s) (shift (n + 1) 0 t) = shift n 0 t := by
  have h1 : shift (n + 1) 0 t = shift 1 n (shift n 0 t) := by
    have hs := shiftShift n 1 0 0 (Nat.zero_le 0) t
    rw [Nat.zero_add] at hs
    rw [hs, shiftAdd 1 n 0 t, Nat.add_comm 1 n]
  rw [h1, substShift n (shift n 0 s) (shift n 0 t)]

private theorem wenEqAppD {sig : DSig} {Γ : List DCtxEntry} {u : XingLevel} {A a b : DTm}
    (hA : DHasType wenCoreDescEnv sig WallMask.li Γ A (.sort u))
    (ha : DHasType wenCoreDescEnv sig WallMask.li Γ a A)
    (hb : DHasType wenCoreDescEnv sig WallMask.li Γ b A) :
    DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ind tagEq [u]) [A, a, b]) (.sort .zero) := by
  have h0 : DHasType wenCoreDescEnv sig WallMask.li Γ (.ind tagEq [u])
      (.pi (.sort u) (.pi (.var 0) (.pi (.var 1) (.sort .zero)))) := .ind tagEq [u] descEq rfl rfl
  have h1 := DHasType.app h0 hA
  change DHasType wenCoreDescEnv sig WallMask.li Γ (.app (.ind tagEq [u]) A)
    (.pi A (.pi (shift 1 0 A) (.sort .zero))) at h1
  have h2 := DHasType.app h1 ha
  change DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ind tagEq [u]) [A, a])
    (.pi (substAt 0 a (shift 1 0 A)) (.sort .zero)) at h2
  rw [substShift 0 a A] at h2
  exact .app h2 hb

private theorem wenEqReflD {sig : DSig} {Γ : List DCtxEntry} {u : XingLevel} {A a : DTm}
    (hA : DHasType wenCoreDescEnv sig WallMask.li Γ A (.sort u))
    (ha : DHasType wenCoreDescEnv sig WallMask.li Γ a A) :
    DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ctor tagEq 0 [u]) [A, a])
      (appList (.ind tagEq [u]) [A, a, a]) := by
  have h0 : DHasType wenCoreDescEnv sig WallMask.li Γ (.ctor tagEq 0 [u])
      (.pi (.sort u) (.pi (.var 0) (appList (.ind tagEq [u]) [.var 1, .var 0, .var 0]))) :=
    .ctor tagEq 0 [u] descEq { fields := [], retIndices := [.var 0] } rfl rfl rfl
  have h1 := DHasType.app h0 hA
  change DHasType wenCoreDescEnv sig WallMask.li Γ (.app (.ctor tagEq 0 [u]) A)
    (.pi A (appList (.ind tagEq [u]) [shift 1 0 A, .var 0, .var 0])) at h1
  have h2 := DHasType.app h1 ha
  change DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ctor tagEq 0 [u]) [A, a])
    (appList (.ind tagEq [u]) [substAt 0 a (shift 1 0 A), a, a]) at h2
  rw [substShift 0 a A] at h2
  exact h2

private theorem wenListAppD {sig : DSig} {Γ : List DCtxEntry} {u : XingLevel} {A : DTm}
    (hA : DHasType wenCoreDescEnv sig WallMask.li Γ A (.sort (.succ u))) :
    DHasType wenCoreDescEnv sig WallMask.li Γ (.app (.ind tagList [u]) A) (.sort (.succ u)) :=
  .app (.ind tagList [u] descList rfl rfl) hA

private theorem wenListConsD {sig : DSig} {Γ : List DCtxEntry} {u : XingLevel} {A x xs : DTm}
    (hA : DHasType wenCoreDescEnv sig WallMask.li Γ A (.sort (.succ u)))
    (hx : DHasType wenCoreDescEnv sig WallMask.li Γ x A)
    (hxs : DHasType wenCoreDescEnv sig WallMask.li Γ xs (.app (.ind tagList [u]) A)) :
    DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ctor tagList 1 [u]) [A, x, xs])
      (.app (.ind tagList [u]) A) := by
  have h0 : DHasType wenCoreDescEnv sig WallMask.li Γ (.ctor tagList 1 [u])
      (.pi (.sort (.succ u)) (.pi (.var 0) (.pi (.app (.ind tagList [u]) (.var 1)) (.app (.ind tagList [u]) (.var 2))))) :=
    .ctor tagList 1 [u] descList
      { fields := [.plain (.var 0) (.succ (.param 0)), .recField [] []], retIndices := [] } rfl rfl rfl
  have h1 := DHasType.app h0 hA
  change DHasType wenCoreDescEnv sig WallMask.li Γ (.app (.ctor tagList 1 [u]) A)
    (.pi A (.pi (.app (.ind tagList [u]) (shift 1 0 A)) (.app (.ind tagList [u]) (shift 1 0 (shift 1 0 A))))) at h1
  rw [shift1Twice] at h1
  have h2 := DHasType.app h1 hx
  change DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ctor tagList 1 [u]) [A, x])
    (.pi (.app (.ind tagList [u]) (substAt 0 x (shift 1 0 A)))
      (.app (.ind tagList [u]) (substAt 1 (shift 1 0 x) (shift 2 0 A)))) at h2
  rw [substShift 0 x A, substShiftZero 1 x A] at h2
  have h3 := DHasType.app h2 hxs
  change DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ctor tagList 1 [u]) [A, x, xs])
    (.app (.ind tagList [u]) (substAt 0 xs (shift 1 0 A))) at h3
  rw [substShift 0 xs A] at h3
  exact h3

private theorem wenTraceAppD {sig : DSig} {Γ : List DCtxEntry} {u : XingLevel} {S R s t : DTm}
    (hS : DHasType wenCoreDescEnv sig WallMask.li Γ S (.sort (.succ u)))
    (hR : DHasType wenCoreDescEnv sig WallMask.li Γ R (.pi S (.pi (shift 1 0 S) (.sort .zero))))
    (hs : DHasType wenCoreDescEnv sig WallMask.li Γ s S)
    (ht : DHasType wenCoreDescEnv sig WallMask.li Γ t S) :
    DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ind tagTrace [u]) [S, R, s, t]) (.sort .zero) := by
  have h0 : DHasType wenCoreDescEnv sig WallMask.li Γ (.ind tagTrace [u])
      (.pi (.sort (.succ u)) (.pi (.pi (.var 0) (.pi (.var 1) (.sort .zero))) (.pi (.var 1) (.pi (.var 2) (.sort .zero))))) :=
    .ind tagTrace [u] descTrace rfl rfl
  have h1 := DHasType.app h0 hS
  change DHasType wenCoreDescEnv sig WallMask.li Γ (.app (.ind tagTrace [u]) S)
    (.pi (.pi S (.pi (shift 1 0 S) (.sort .zero))) (.pi (shift 1 0 S) (.pi (shift 1 0 (shift 1 0 S)) (.sort .zero)))) at h1
  rw [shift1Twice] at h1
  have h2 := DHasType.app h1 hR
  change DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ind tagTrace [u]) [S, R])
    (.pi (substAt 0 R (shift 1 0 S)) (.pi (substAt 1 (shift 1 0 R) (shift 2 0 S)) (.sort .zero))) at h2
  rw [substShift 0 R S, substShiftZero 1 R S] at h2
  have h3 := DHasType.app h2 hs
  change DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ind tagTrace [u]) [S, R, s])
    (.pi (substAt 0 s (shift 1 0 S)) (.sort .zero)) at h3
  rw [substShift 0 s S] at h3
  exact .app h3 ht

private theorem wenLTraceAppD {sig : DSig} {Γ : List DCtxEntry} {u v : XingLevel}
    {S A L s xs t : DTm}
    (hS : DHasType wenCoreDescEnv sig WallMask.li Γ S (.sort (.succ u)))
    (hA : DHasType wenCoreDescEnv sig WallMask.li Γ A (.sort (.succ v)))
    (hL : DHasType wenCoreDescEnv sig WallMask.li Γ L
      (.pi S (.pi (shift 1 0 A) (.pi (shift 2 0 S) (.sort .zero)))))
    (hs : DHasType wenCoreDescEnv sig WallMask.li Γ s S)
    (hxs : DHasType wenCoreDescEnv sig WallMask.li Γ xs (.app (.ind tagList [v]) A))
    (ht : DHasType wenCoreDescEnv sig WallMask.li Γ t S) :
    DHasType wenCoreDescEnv sig WallMask.li Γ
      (appList (.ind tagLTrace [u, v]) [S, A, L, s, xs, t]) (.sort .zero) := by
  have h0 : DHasType wenCoreDescEnv sig WallMask.li Γ (.ind tagLTrace [u, v])
      (.pi (.sort (.succ u)) (.pi (.sort (.succ v))
        (.pi (.pi (.var 1) (.pi (.var 1) (.pi (.var 3) (.sort .zero))))
          (.pi (.var 2) (.pi (.app (.ind tagList [v]) (.var 2)) (.pi (.var 4) (.sort .zero))))))) :=
    .ind tagLTrace [u, v] descLTrace rfl rfl
  have h1 := DHasType.app h0 hS
  change DHasType wenCoreDescEnv sig WallMask.li Γ (.app (.ind tagLTrace [u, v]) S)
    (.pi (.sort (.succ v))
      (.pi (.pi (shift 1 0 S) (.pi (.var 1) (.pi (shift 1 0 (shift 1 0 (shift 1 0 S))) (.sort .zero))))
        (.pi (shift 1 0 (shift 1 0 S)) (.pi (.app (.ind tagList [v]) (.var 2)) (.pi (shift 1 0 (shift 1 0 (shift 1 0 (shift 1 0 S)))) (.sort .zero)))))) at h1
  rw [shift1Quad, shift1Thrice, shift1Twice] at h1
  have h2 := DHasType.app h1 hA
  change DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ind tagLTrace [u, v]) [S, A])
    (.pi (.pi (substAt 0 A (shift 1 0 S))
           (.pi (shift 1 0 A)
             (.pi (substAt 2 (shift 1 0 (shift 1 0 A)) (shift 3 0 S)) (.sort .zero))))
      (.pi (substAt 1 (shift 1 0 A) (shift 2 0 S))
        (.pi (.app (.ind tagList [v]) (shift 1 0 (shift 1 0 A)))
          (.pi (substAt 3 (shift 1 0 (shift 1 0 (shift 1 0 A))) (shift 4 0 S)) (.sort .zero))))) at h2
  rw [shift1Thrice, shift1Twice, substShift 0 A S, substShiftZero 2 A S, substShiftZero 1 A S, substShiftZero 3 A S] at h2
  have h3 := DHasType.app h2 hL
  change DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ind tagLTrace [u, v]) [S, A, L])
    (.pi (substAt 0 L (shift 1 0 S))
      (.pi (.app (.ind tagList [v]) (substAt 1 (shift 1 0 L) (shift 2 0 A)))
        (.pi (substAt 2 (shift 1 0 (shift 1 0 L)) (shift 3 0 S)) (.sort .zero)))) at h3
  rw [shift1Twice, substShift 0 L S, substShiftZero 1 L A, substShiftZero 2 L S] at h3
  have h4 := DHasType.app h3 hs
  change DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ind tagLTrace [u, v]) [S, A, L, s])
    (.pi (.app (.ind tagList [v]) (substAt 0 s (shift 1 0 A)))
      (.pi (substAt 1 (shift 1 0 s) (shift 2 0 S)) (.sort .zero))) at h4
  rw [substShift 0 s A, substShiftZero 1 s S] at h4
  have h5 := DHasType.app h4 hxs
  change DHasType wenCoreDescEnv sig WallMask.li Γ (appList (.ind tagLTrace [u, v]) [S, A, L, s, xs])
    (.pi (substAt 0 xs (shift 1 0 S)) (.sort .zero)) at h5
  rw [substShift 0 xs S] at h5
  exact .app h5 ht

private theorem wenBinRelAppD {sig : DSig} {Γ : List DCtxEntry} {V R a b : DTm}
    (hR : DHasType wenCoreDescEnv sig WallMask.li Γ R (.pi V (.pi (shift 1 0 V) (.sort .zero))))
    (ha : DHasType wenCoreDescEnv sig WallMask.li Γ a V)
    (hb : DHasType wenCoreDescEnv sig WallMask.li Γ b V) :
    DHasType wenCoreDescEnv sig WallMask.li Γ (appList R [a, b]) (.sort .zero) := by
  have h1 := DHasType.app hR ha
  change DHasType wenCoreDescEnv sig WallMask.li Γ (.app R a)
    (.pi (substAt 0 a (shift 1 0 V)) (.sort .zero)) at h1
  rw [substShift 0 a V] at h1
  exact .app h1 hb

private theorem wenBinOpAppD {sig : DSig} {Γ : List DCtxEntry} {V f a b : DTm}
    (hf : DHasType wenCoreDescEnv sig WallMask.li Γ f (.pi V (.pi (shift 1 0 V) (shift 2 0 V))))
    (ha : DHasType wenCoreDescEnv sig WallMask.li Γ a V)
    (hb : DHasType wenCoreDescEnv sig WallMask.li Γ b V) :
    DHasType wenCoreDescEnv sig WallMask.li Γ (appList f [a, b]) V := by
  have h1 := DHasType.app hf ha
  change DHasType wenCoreDescEnv sig WallMask.li Γ (.app f a)
    (.pi (substAt 0 a (shift 1 0 V)) (substAt 1 (shift 1 0 a) (shift 2 0 V))) at h1
  rw [substShift 0 a V, substShiftZero 1 a V] at h1
  have h2 := DHasType.app h1 hb
  change DHasType wenCoreDescEnv sig WallMask.li Γ (appList f [a, b]) (substAt 0 b (shift 1 0 V)) at h2
  rw [substShift 0 b V] at h2
  exact h2

private theorem wenTriRelAppD {sig : DSig} {Γ : List DCtxEntry} {S A L s1 a s2 : DTm}
    (hL : DHasType wenCoreDescEnv sig WallMask.li Γ L
      (.pi S (.pi (shift 1 0 A) (.pi (shift 2 0 S) (.sort .zero)))))
    (hs1 : DHasType wenCoreDescEnv sig WallMask.li Γ s1 S)
    (ha : DHasType wenCoreDescEnv sig WallMask.li Γ a A)
    (hs2 : DHasType wenCoreDescEnv sig WallMask.li Γ s2 S) :
    DHasType wenCoreDescEnv sig WallMask.li Γ (appList L [s1, a, s2]) (.sort .zero) := by
  have h1 := DHasType.app hL hs1
  change DHasType wenCoreDescEnv sig WallMask.li Γ (.app L s1)
    (.pi (substAt 0 s1 (shift 1 0 A)) (.pi (substAt 1 (shift 1 0 s1) (shift 2 0 S)) (.sort .zero))) at h1
  rw [substShift 0 s1 A, substShiftZero 1 s1 S] at h1
  have h2 := DHasType.app h1 ha
  change DHasType wenCoreDescEnv sig WallMask.li Γ (appList L [s1, a])
    (.pi (substAt 0 a (shift 1 0 S)) (.sort .zero)) at h2
  rw [substShift 0 a S] at h2
  exact .app h2 hs2

/-- Factored `OrderedScale` 9-field telescope typing over arbitrary base context `Γ` with `V` at
    de Bruijn index `kV` (`lookupTy Γ kV = some (.sort (.succ u))`). Eliminates `whnf` search! -/
private theorem wenOrderedScaleFieldsD {sig : DSig} {u : XingLevel} {Γ : List DCtxEntry} {kV : Nat}
    (hV : lookupTy Γ kV = some (.sort (.succ u)))
    {ret : DTm} {lRet : XingLevel}
    (hRet :
      let u1 : XingLevel := .succ u
      let f0 : DTm := .var kV
      let f1 : DTm := .pi (.var (kV + 1)) (.pi (.var (kV + 2)) (.var (kV + 3)))
      let f2 : DTm := .pi (.var (kV + 2)) (.pi (.var (kV + 3)) (.sort .zero))
      let f3 : DTm := .var (kV + 3)
      let f4 : DTm := .pi (.var (kV + 4)) (appList (.var 2) [.var 0, .var 0])
      let f5 : DTm := .pi (.var (kV + 5)) (.pi (.var (kV + 6)) (.pi (.var (kV + 7))
        (.pi (appList (.var 5) [.var 2, .var 1])
          (.pi (appList (.var 6) [.var 2, .var 1])
            (appList (.var 7) [.var 4, .var 2])))))
      let f6 : DTm := .pi (.var (kV + 6))
        (appList (.ind tagEq [u1]) [.var (kV + 7), appList (.var 5) [.var 6, .var 0], .var 0])
      let f7 : DTm := .pi (.var (kV + 7))
        (appList (.ind tagEq [u1]) [.var (kV + 8), appList (.var 6) [.var 0, .var 7], .var 0])
      let f8 : DTm := .pi (.var (kV + 8)) (.pi (.var (kV + 9)) (.pi (.var (kV + 10)) (.pi (.var (kV + 11))
        (.pi (appList (.var 9) [.var 3, .var 2])
          (.pi (appList (.var 10) [.var 2, .var 1])
            (appList (.var 11)
              [appList (.var 12) [.var 5, .var 3],
               appList (.var 12) [.var 4, .var 2]]))))))
      DHasType wenCoreDescEnv sig WallMask.li
        (.bind f8 :: .bind f7 :: .bind f6 :: .bind f5 :: .bind f4 :: .bind f3 :: .bind f2 :: .bind f1 :: .bind f0 :: Γ)
        ret (.sort lRet)) :
    let u1 : XingLevel := .succ u
    let f0 : DTm := .var kV
    let f1 : DTm := .pi (.var (kV + 1)) (.pi (.var (kV + 2)) (.var (kV + 3)))
    let f2 : DTm := .pi (.var (kV + 2)) (.pi (.var (kV + 3)) (.sort .zero))
    let f3 : DTm := .var (kV + 3)
    let f4 : DTm := .pi (.var (kV + 4)) (appList (.var 2) [.var 0, .var 0])
    let f5 : DTm := .pi (.var (kV + 5)) (.pi (.var (kV + 6)) (.pi (.var (kV + 7))
      (.pi (appList (.var 5) [.var 2, .var 1])
        (.pi (appList (.var 6) [.var 2, .var 1])
          (appList (.var 7) [.var 4, .var 2])))))
    let f6 : DTm := .pi (.var (kV + 6))
      (appList (.ind tagEq [u1]) [.var (kV + 7), appList (.var 5) [.var 6, .var 0], .var 0])
    let f7 : DTm := .pi (.var (kV + 7))
      (appList (.ind tagEq [u1]) [.var (kV + 8), appList (.var 6) [.var 0, .var 7], .var 0])
    let f8 : DTm := .pi (.var (kV + 8)) (.pi (.var (kV + 9)) (.pi (.var (kV + 10)) (.pi (.var (kV + 11))
      (.pi (appList (.var 9) [.var 3, .var 2])
        (.pi (appList (.var 10) [.var 2, .var 1])
          (appList (.var 11)
            [appList (.var 12) [.var 5, .var 3],
             appList (.var 12) [.var 4, .var 2]]))))))
    ∃ l, DHasType wenCoreDescEnv sig WallMask.li Γ
      (.pi f0 (.pi f1 (.pi f2 (.pi f3 (.pi f4 (.pi f5 (.pi f6 (.pi f7 (.pi f8 ret))))))))) (.sort l) := by
  have hShiftV : ∀ (xs : List DCtxEntry),
      lookupTy (xs ++ Γ) (xs.length + kV) = some (.sort (.succ u)) := by
    intro xs
    induction xs with
    | nil => simpa using hV
    | cons e xs ih =>
      simp only [List.cons_append, List.length_cons, Nat.succ_add]
      unfold lookupTy
      cases e <;> simp only [ih, Option.map, shift]
  have hShiftBind : ∀ (xs : List DCtxEntry) (A : DTm) (Δ : List DCtxEntry),
      lookupTy (xs ++ .bind A :: Δ) xs.length = some (shift (xs.length + 1) 0 A) := by
    intro xs A Δ
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      simp only [List.cons_append, List.length_cons]
      unfold lookupTy
      cases e <;> simp only [ih, Option.map, shiftAdd]
  have hLkV : ∀ (xs : List DCtxEntry),
      DHasType wenCoreDescEnv sig WallMask.li (xs ++ Γ) (.var (xs.length + kV)) (.sort (.succ u)) :=
    fun xs => .var (hShiftV xs)
  have hLkVar : ∀ (xs : List DCtxEntry) (n : Nat) (Δ : List DCtxEntry),
      DHasType wenCoreDescEnv sig WallMask.li (xs ++ .bind (.var n) :: Δ) (.var xs.length) (.var (n + (xs.length + 1))) := by
    intro xs n Δ
    have h := hShiftBind xs (.var n) Δ
    simp only [shift, natBle] at h
    exact .var h
  have hLkOp : ∀ (xs : List DCtxEntry) (Δ : List DCtxEntry),
      DHasType wenCoreDescEnv sig WallMask.li
        (xs ++ .bind (.pi (.var (kV + 1)) (.pi (.var (kV + 2)) (.var (kV + 3)))) :: Δ)
        (.var xs.length)
        (.pi (.var (kV + (xs.length + 2))) (.pi (.var (kV + (xs.length + 3))) (.var (kV + (xs.length + 4))))) := by
    intro xs Δ
    have h := hShiftBind xs (.pi (.var (kV + 1)) (.pi (.var (kV + 2)) (.var (kV + 3)))) Δ
    have h1 : natBle 0 (kV + 1) = true := rfl
    have h2 : natBle 1 (kV + 2) = true := by change natBle 0 (kV + 1) = true; rfl
    have h3 : natBle 2 (kV + 3) = true := by change natBle 0 (kV + 1) = true; rfl
    simp only [shift, h1, h2, h3] at h
    have heq1 : kV + 1 + (xs.length + 1) = kV + (xs.length + 2) := by omega
    have heq2 : kV + 2 + (xs.length + 1) = kV + (xs.length + 3) := by omega
    have heq3 : kV + 3 + (xs.length + 1) = kV + (xs.length + 4) := by omega
    rw [heq1, heq2, heq3] at h; exact .var h
  have hLkRel : ∀ (xs : List DCtxEntry) (Δ : List DCtxEntry),
      DHasType wenCoreDescEnv sig WallMask.li
        (xs ++ .bind (.pi (.var (kV + 2)) (.pi (.var (kV + 3)) (.sort .zero))) :: Δ)
        (.var xs.length)
        (.pi (.var (kV + (xs.length + 3))) (.pi (.var (kV + (xs.length + 4))) (.sort .zero))) := by
    intro xs Δ
    have h := hShiftBind xs (.pi (.var (kV + 2)) (.pi (.var (kV + 3)) (.sort .zero))) Δ
    have h1 : natBle 0 (kV + 2) = true := rfl
    have h2 : natBle 1 (kV + 3) = true := by change natBle 0 (kV + 2) = true; rfl
    simp only [shift, h1, h2] at h
    have heq1 : kV + 2 + (xs.length + 1) = kV + (xs.length + 3) := by omega
    have heq2 : kV + 3 + (xs.length + 1) = kV + (xs.length + 4) := by omega
    rw [heq1, heq2] at h; exact .var h
  dsimp only
  let u1 : XingLevel := .succ u
  let f0 : DTm := .var kV
  let f1 : DTm := .pi (.var (kV + 1)) (.pi (.var (kV + 2)) (.var (kV + 3)))
  let f2 : DTm := .pi (.var (kV + 2)) (.pi (.var (kV + 3)) (.sort .zero))
  let f3 : DTm := .var (kV + 3)
  let f4 : DTm := .pi (.var (kV + 4)) (appList (.var 2) [.var 0, .var 0])
  let f5 : DTm := .pi (.var (kV + 5)) (.pi (.var (kV + 6)) (.pi (.var (kV + 7))
    (.pi (appList (.var 5) [.var 2, .var 1])
      (.pi (appList (.var 6) [.var 2, .var 1])
        (appList (.var 7) [.var 4, .var 2])))))
  let f6 : DTm := .pi (.var (kV + 6))
    (appList (.ind tagEq [u1]) [.var (kV + 7), appList (.var 5) [.var 6, .var 0], .var 0])
  let f7 : DTm := .pi (.var (kV + 7))
    (appList (.ind tagEq [u1]) [.var (kV + 8), appList (.var 6) [.var 0, .var 7], .var 0])
  let f8 : DTm := .pi (.var (kV + 8)) (.pi (.var (kV + 9)) (.pi (.var (kV + 10)) (.pi (.var (kV + 11))
    (.pi (appList (.var 9) [.var 3, .var 2])
      (.pi (appList (.var 10) [.var 2, .var 1])
        (appList (.var 11)
          [appList (.var 12) [.var 5, .var 3],
           appList (.var 12) [.var 4, .var 2]]))))))
  have hF0 : DHasType wenCoreDescEnv sig WallMask.li Γ f0 (.sort u1) := .var hV
  have hF1 : DHasType wenCoreDescEnv sig WallMask.li (.bind f0 :: Γ) f1 (.sort (.imax u1 (.imax u1 u1))) :=
    .pi (by simpa [Nat.add_comm] using hLkV [.bind f0])
      (.pi (by simpa [Nat.add_comm] using hLkV [.bind (.var (kV + 1)), .bind f0])
        (by simpa [Nat.add_comm] using hLkV [.bind (.var (kV + 2)), .bind (.var (kV + 1)), .bind f0]))
  have hF2 : DHasType wenCoreDescEnv sig WallMask.li (.bind f1 :: .bind f0 :: Γ) f2 (.sort (.imax u1 (.imax u1 (.succ .zero)))) :=
    .pi (by simpa [Nat.add_comm] using hLkV [.bind f1, .bind f0])
      (.pi (by simpa [Nat.add_comm] using hLkV [.bind (.var (kV + 2)), .bind f1, .bind f0]) (.sort .zero))
  have hF3 : DHasType wenCoreDescEnv sig WallMask.li (.bind f2 :: .bind f1 :: .bind f0 :: Γ) f3 (.sort u1) := by
    simpa [Nat.add_comm] using hLkV [.bind f2, .bind f1, .bind f0]
  have hF4 : DHasType wenCoreDescEnv sig WallMask.li (.bind f3 :: .bind f2 :: .bind f1 :: .bind f0 :: Γ) f4 (.sort (.imax u1 .zero)) :=
    .pi (by simpa [Nat.add_comm] using hLkV [.bind f3, .bind f2, .bind f1, .bind f0])
      (wenBinRelAppD (V := .var (kV + 5))
        (hLkRel [.bind (.var (kV + 4)), .bind f3] (.bind f1 :: .bind f0 :: Γ))
        (hLkVar [] (kV + 4) _) (hLkVar [] (kV + 4) _))
  have hF5 : DHasType wenCoreDescEnv sig WallMask.li (.bind f4 :: .bind f3 :: .bind f2 :: .bind f1 :: .bind f0 :: Γ) f5 _ :=
    .pi (by simpa [Nat.add_comm] using hLkV [.bind f4, .bind f3, .bind f2, .bind f1, .bind f0])
      (.pi (by simpa [Nat.add_comm] using hLkV [.bind (.var (kV + 5)), .bind f4, .bind f3, .bind f2, .bind f1, .bind f0])
        (.pi (by simpa [Nat.add_comm] using hLkV [.bind (.var (kV + 6)), .bind (.var (kV + 5)), .bind f4, .bind f3, .bind f2, .bind f1, .bind f0])
          (.pi (wenBinRelAppD (V := .var (kV + 8))
              (hLkRel [.bind (.var (kV + 7)), .bind (.var (kV + 6)), .bind (.var (kV + 5)), .bind f4, .bind f3] _)
              (hLkVar [.bind (.var (kV + 7)), .bind (.var (kV + 6))] (kV + 5) _)
              (hLkVar [.bind (.var (kV + 7))] (kV + 6) _))
            (.pi (wenBinRelAppD (V := .var (kV + 9))
                (hLkRel [.bind (appList (.var 5) [.var 2, .var 1]), .bind (.var (kV + 7)), .bind (.var (kV + 6)), .bind (.var (kV + 5)), .bind f4, .bind f3] _)
                (hLkVar [.bind (appList (.var 5) [.var 2, .var 1]), .bind (.var (kV + 7))] (kV + 6) _)
                (hLkVar [.bind (appList (.var 5) [.var 2, .var 1])] (kV + 7) _))
              (wenBinRelAppD (V := .var (kV + 10))
                (hLkRel [.bind (appList (.var 6) [.var 2, .var 1]), .bind (appList (.var 5) [.var 2, .var 1]), .bind (.var (kV + 7)), .bind (.var (kV + 6)), .bind (.var (kV + 5)), .bind f4, .bind f3] _)
                (hLkVar [.bind (appList (.var 6) [.var 2, .var 1]), .bind (appList (.var 5) [.var 2, .var 1]), .bind (.var (kV + 7)), .bind (.var (kV + 6))] (kV + 5) _)
                (hLkVar [.bind (appList (.var 6) [.var 2, .var 1]), .bind (appList (.var 5) [.var 2, .var 1])] (kV + 7) _))))))
  have hF6 : DHasType wenCoreDescEnv sig WallMask.li (.bind f5 :: .bind f4 :: .bind f3 :: .bind f2 :: .bind f1 :: .bind f0 :: Γ) f6 _ :=
    .pi (by simpa [Nat.add_comm] using hLkV [.bind f5, .bind f4, .bind f3, .bind f2, .bind f1, .bind f0])
      (wenEqAppD (by simpa [Nat.add_comm] using hLkV [.bind (.var (kV + 6)), .bind f5, .bind f4, .bind f3, .bind f2, .bind f1, .bind f0])
        (wenBinOpAppD (V := .var (kV + 7))
          (hLkOp [.bind (.var (kV + 6)), .bind f5, .bind f4, .bind f3, .bind f2] _)
          (hLkVar [.bind (.var (kV + 6)), .bind f5, .bind f4, .bind f3, .bind f2, .bind f1] kV _)
          (hLkVar [] (kV + 6) _))
        (hLkVar [] (kV + 6) _))
  have hF7 : DHasType wenCoreDescEnv sig WallMask.li (.bind f6 :: .bind f5 :: .bind f4 :: .bind f3 :: .bind f2 :: .bind f1 :: .bind f0 :: Γ) f7 _ :=
    .pi (by simpa [Nat.add_comm] using hLkV [.bind f6, .bind f5, .bind f4, .bind f3, .bind f2, .bind f1, .bind f0])
      (wenEqAppD (by simpa [Nat.add_comm] using hLkV [.bind (.var (kV + 7)), .bind f6, .bind f5, .bind f4, .bind f3, .bind f2, .bind f1, .bind f0])
        (wenBinOpAppD (V := .var (kV + 8))
          (hLkOp [.bind (.var (kV + 7)), .bind f6, .bind f5, .bind f4, .bind f3, .bind f2] _)
          (hLkVar [] (kV + 7) _)
          (hLkVar [.bind (.var (kV + 7)), .bind f6, .bind f5, .bind f4, .bind f3, .bind f2, .bind f1] kV _))
        (hLkVar [] (kV + 7) _))
  have hF8 : DHasType wenCoreDescEnv sig WallMask.li (.bind f7 :: .bind f6 :: .bind f5 :: .bind f4 :: .bind f3 :: .bind f2 :: .bind f1 :: .bind f0 :: Γ) f8 _ :=
    .pi (by simpa [Nat.add_comm] using hLkV [.bind f7, .bind f6, .bind f5, .bind f4, .bind f3, .bind f2, .bind f1, .bind f0])
      (.pi (by simpa [Nat.add_comm] using hLkV [.bind (.var (kV + 8)), .bind f7, .bind f6, .bind f5, .bind f4, .bind f3, .bind f2, .bind f1, .bind f0])
        (.pi (by simpa [Nat.add_comm] using hLkV [.bind (.var (kV + 9)), .bind (.var (kV + 8)), .bind f7, .bind f6, .bind f5, .bind f4, .bind f3, .bind f2, .bind f1, .bind f0])
          (.pi (by simpa [Nat.add_comm] using hLkV [.bind (.var (kV + 10)), .bind (.var (kV + 9)), .bind (.var (kV + 8)), .bind f7, .bind f6, .bind f5, .bind f4, .bind f3, .bind f2, .bind f1, .bind f0])
            (.pi (wenBinRelAppD (V := .var (kV + 12))
                (hLkRel [.bind (.var (kV + 11)), .bind (.var (kV + 10)), .bind (.var (kV + 9)), .bind (.var (kV + 8)), .bind f7, .bind f6, .bind f5, .bind f4, .bind f3] _)
                (hLkVar [.bind (.var (kV + 11)), .bind (.var (kV + 10)), .bind (.var (kV + 9))] (kV + 8) _)
                (hLkVar [.bind (.var (kV + 11)), .bind (.var (kV + 10))] (kV + 9) _))
              (.pi (wenBinRelAppD (V := .var (kV + 13))
                  (hLkRel [.bind (appList (.var 9) [.var 3, .var 2]), .bind (.var (kV + 11)), .bind (.var (kV + 10)), .bind (.var (kV + 9)), .bind (.var (kV + 8)), .bind f7, .bind f6, .bind f5, .bind f4, .bind f3] _)
                  (hLkVar [.bind (appList (.var 9) [.var 3, .var 2]), .bind (.var (kV + 11))] (kV + 10) _)
                  (hLkVar [.bind (appList (.var 9) [.var 3, .var 2])] (kV + 11) _))
                (wenBinRelAppD (V := .var (kV + 14))
                  (hLkRel [.bind (appList (.var 10) [.var 2, .var 1]), .bind (appList (.var 9) [.var 3, .var 2]), .bind (.var (kV + 11)), .bind (.var (kV + 10)), .bind (.var (kV + 9)), .bind (.var (kV + 8)), .bind f7, .bind f6, .bind f5, .bind f4, .bind f3] _)
                  (wenBinOpAppD (V := .var (kV + 14))
                    (hLkOp [.bind (appList (.var 10) [.var 2, .var 1]), .bind (appList (.var 9) [.var 3, .var 2]), .bind (.var (kV + 11)), .bind (.var (kV + 10)), .bind (.var (kV + 9)), .bind (.var (kV + 8)), .bind f7, .bind f6, .bind f5, .bind f4, .bind f3, .bind f2] _)
                    (hLkVar [.bind (appList (.var 10) [.var 2, .var 1]), .bind (appList (.var 9) [.var 3, .var 2]), .bind (.var (kV + 11)), .bind (.var (kV + 10)), .bind (.var (kV + 9))] (kV + 8) _)
                    (hLkVar [.bind (appList (.var 10) [.var 2, .var 1]), .bind (appList (.var 9) [.var 3, .var 2]), .bind (.var (kV + 11))] (kV + 10) _))
                  (wenBinOpAppD (V := .var (kV + 14))
                    (hLkOp [.bind (appList (.var 10) [.var 2, .var 1]), .bind (appList (.var 9) [.var 3, .var 2]), .bind (.var (kV + 11)), .bind (.var (kV + 10)), .bind (.var (kV + 9)), .bind (.var (kV + 8)), .bind f7, .bind f6, .bind f5, .bind f4, .bind f3, .bind f2] _)
                    (hLkVar [.bind (appList (.var 10) [.var 2, .var 1]), .bind (appList (.var 9) [.var 3, .var 2]), .bind (.var (kV + 11)), .bind (.var (kV + 10))] (kV + 9) _)
                    (hLkVar [.bind (appList (.var 10) [.var 2, .var 1]), .bind (appList (.var 9) [.var 3, .var 2])] (kV + 11) _))))))))
  exact ⟨_, .pi hF0 (.pi hF1 (.pi hF2 (.pi hF3 (.pi hF4 (.pi hF5 (.pi hF6 (.pi hF7 (.pi hF8 hRet))))))))⟩

/-- All 15 flagship `wen-native` inductives in `wenCoreDescEnv` satisfy `DescEnvTypesWf`. -/
theorem wenCoreDescEnvTypesWf : DescEnvTypesWf wenCoreDescEnv emptyDSig where
  arityTyped := fun tag d lvls hd hlen => by
    match tag with
    | 0 => cases Option.some.inj hd; exact ⟨_, .sort .zero⟩
    | 1 => cases Option.some.inj hd; exact ⟨_, .sort .zero⟩
    | 2 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort u) (.pi (.var rfl) (.pi (.var rfl) (.sort .zero)))⟩
    | 3 => cases Option.some.inj hd; exact ⟨_, .sort (.succ .zero)⟩
    | 4 => cases Option.some.inj hd; exact ⟨_, .sort (.succ .zero)⟩
    | 5 => cases Option.some.inj hd; exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero) (.sort .zero))⟩
    | 6 => cases Option.some.inj hd; exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero) (.sort .zero))⟩
    | 7 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort (.succ u)) (.pi (.sort (.succ v)) (.sort (.succ (.max u v))))⟩
    | 8 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort (.succ u)) (.pi (.sort (.succ v)) (.sort (.succ (.max u v))))⟩
    | 9 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort u) (.pi (.pi (.var rfl) (.sort .zero)) (.sort .zero))⟩
    | 10 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort (.succ u)) (.pi (.pi (.var rfl) (.sort (.succ v))) (.sort (.succ (.max u v))))⟩
    | 11 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort (.succ u)) (.sort (.succ u))⟩
    | 12 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort (.succ u)) (.pi (.pi (.var rfl) (.pi (.var rfl) (.sort .zero))) (.pi (.var rfl) (.pi (.var rfl) (.sort .zero))))⟩
    | 13 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort (.succ u)) (.pi (.sort (.succ v))
        (.pi (.pi (.var rfl) (.pi (.var rfl) (.pi (.var rfl) (.sort .zero))))
          (.pi (.var rfl) (.pi (wenListAppD (.var rfl)) (.pi (.var rfl) (.sort .zero))))))⟩
    | 14 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort (.succ u)) (.sort (.succ u))⟩
    | _ + 15 => cases hd
  ctorTyped := fun tag ci d c lvls hd hgc hlen => by
    match tag with
    | 0 => cases Option.some.inj hd; cases ci <;> cases hgc
    | 1 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      cases ci with | zero => cases Option.some.inj hgc; exact ⟨_, .ind tagTrue [] descTrue rfl rfl⟩ | succ _ => cases hgc
    | 2 =>
      cases Option.some.inj hd
      cases ci with | succ _ => cases hgc | zero =>
      cases Option.some.inj hgc
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort u) (.pi (.var rfl) (wenEqAppD (.var rfl) (.var rfl) (.var rfl)))⟩
    | 3 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      cases ci with
      | zero => cases Option.some.inj hgc; exact ⟨_, .ind tagBool [] descBool rfl rfl⟩
      | succ ci' => cases ci' with | zero => cases Option.some.inj hgc; exact ⟨_, .ind tagBool [] descBool rfl rfl⟩ | succ _ => cases hgc
    | 4 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      cases ci with
      | zero => cases Option.some.inj hgc; exact ⟨_, .ind tagNat [] descNat rfl rfl⟩
      | succ ci' => cases ci' with | zero => cases Option.some.inj hgc; exact ⟨_, .pi (.ind tagNat [] descNat rfl rfl) (.ind tagNat [] descNat rfl rfl)⟩ | succ _ => cases hgc
    | 5 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      cases ci with | succ _ => cases hgc | zero =>
      cases Option.some.inj hgc
      exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero) (.pi (.var rfl) (.pi (.var rfl)
        (.app (.app (.ind tagAnd [] descAnd rfl rfl) (.var rfl)) (.var rfl)))))⟩
    | 6 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      cases ci with
      | zero =>
        cases Option.some.inj hgc
        exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero) (.pi (.var rfl)
          (.app (.app (.ind tagOr [] descOr rfl rfl) (.var rfl)) (.var rfl))))⟩
      | succ ci' =>
        cases ci' with
        | zero =>
          cases Option.some.inj hgc
          exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero) (.pi (.var rfl)
            (.app (.app (.ind tagOr [] descOr rfl rfl) (.var rfl)) (.var rfl))))⟩
        | succ _ => cases hgc
    | 7 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      cases ci with | succ _ => cases hgc | zero =>
      cases Option.some.inj hgc
      exact ⟨_, .pi (.sort (.succ u)) (.pi (.sort (.succ v)) (.pi (.var rfl) (.pi (.var rfl)
        (.app (.app (.ind tagProd [u, v] descProd rfl rfl) (.var rfl)) (.var rfl)))))⟩
    | 8 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      cases ci with
      | zero =>
        cases Option.some.inj hgc
        exact ⟨_, .pi (.sort (.succ u)) (.pi (.sort (.succ v)) (.pi (.var rfl)
          (.app (.app (.ind tagSum [u, v] descSum rfl rfl) (.var rfl)) (.var rfl))))⟩
      | succ ci' =>
        cases ci' with
        | zero =>
          cases Option.some.inj hgc
          exact ⟨_, .pi (.sort (.succ u)) (.pi (.sort (.succ v)) (.pi (.var rfl)
            (.app (.app (.ind tagSum [u, v] descSum rfl rfl) (.var rfl)) (.var rfl))))⟩
        | succ _ => cases hgc
    | 9 =>
      cases Option.some.inj hd
      cases ci with | succ _ => cases hgc | zero =>
      cases Option.some.inj hgc
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort u) (.pi (.pi (.var rfl) (.sort .zero)) (.pi (.var rfl)
        (.pi (.app (A := .var 2) (B := .sort .zero) (.var rfl) (.var rfl))
          (.app (.app (.ind tagExists [u] descExists rfl rfl) (.var rfl)) (.var rfl)))))⟩
    | 10 =>
      cases Option.some.inj hd
      cases ci with | succ _ => cases hgc | zero =>
      cases Option.some.inj hgc
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort (.succ u)) (.pi (.pi (.var rfl) (.sort (.succ v))) (.pi (.var rfl)
        (.pi (.app (A := .var 2) (B := .sort (.succ v)) (.var rfl) (.var rfl))
          (.app (.app (.ind tagSigma [u, v] descSigma rfl rfl) (.var rfl)) (.var rfl)))))⟩
    | 11 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      cases ci with
      | zero => cases Option.some.inj hgc; exact ⟨_, .pi (.sort (.succ u)) (wenListAppD (.var rfl))⟩
      | succ ci' =>
        cases ci' with
        | zero => cases Option.some.inj hgc; exact ⟨_, .pi (.sort (.succ u)) (.pi (.var rfl) (.pi (wenListAppD (.var rfl)) (wenListAppD (.var rfl))))⟩
        | succ _ => cases hgc
    | 12 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      cases ci with
      | zero =>
        cases Option.some.inj hgc
        exact ⟨_, .pi (.sort (.succ u)) (.pi (.pi (.var rfl) (.pi (.var rfl) (.sort .zero)))
          (.pi (.var rfl) (wenTraceAppD (.var rfl) (.var rfl) (.var rfl) (.var rfl))))⟩
      | succ ci' =>
        cases ci' with
        | zero =>
          cases Option.some.inj hgc
          exact ⟨_, .pi (.sort (.succ u)) (.pi (.pi (.var rfl) (.pi (.var rfl) (.sort .zero)))
            (.pi (.var rfl) (.pi (.var rfl) (.pi (.var rfl)
              (.pi (wenTraceAppD (.var rfl) (.var rfl) (.var rfl) (.var rfl))
                (.pi (wenBinRelAppD (V := .var 5) (.var rfl) (.var rfl) (.var rfl))
                  (wenTraceAppD (.var rfl) (.var rfl) (.var rfl) (.var rfl))))))))⟩
        | succ _ => cases hgc
    | 13 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      cases ci with
      | zero =>
        cases Option.some.inj hgc
        exact ⟨_, .pi (.sort (.succ u)) (.pi (.sort (.succ v))
          (.pi (.pi (.var rfl) (.pi (.var rfl) (.pi (.var rfl) (.sort .zero))))
            (.pi (.var rfl) (wenLTraceAppD (.var rfl) (.var rfl) (.var rfl) (.var rfl)
              (.app (.ctor tagList 0 [v] descList { fields := [], retIndices := [] } rfl rfl rfl) (.var rfl))
              (.var rfl)))))⟩
      | succ ci' =>
        cases ci' with
        | zero =>
          cases Option.some.inj hgc
          exact ⟨_, .pi (.sort (.succ u)) (.pi (.sort (.succ v))
            (.pi (.pi (.var rfl) (.pi (.var rfl) (.pi (.var rfl) (.sort .zero))))
              (.pi (.var rfl) (.pi (.var rfl) (.pi (.var rfl) (.pi (.var rfl)
                (.pi (wenListAppD (.var rfl))
                  (.pi (wenTriRelAppD (S := .var 7) (A := .var 6) (.var rfl) (.var rfl) (.var rfl) (.var rfl))
                    (.pi (wenLTraceAppD (.var rfl) (.var rfl) (.var rfl) (.var rfl) (.var rfl) (.var rfl))
                      (wenLTraceAppD (.var rfl) (.var rfl) (.var rfl) (.var rfl)
                        (wenListConsD (.var rfl) (.var rfl) (.var rfl)) (.var rfl)))))))))))⟩
        | succ _ => cases hgc
    | 14 =>
      cases Option.some.inj hd
      cases ci with | succ _ => cases hgc | zero =>
      cases Option.some.inj hgc
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have ⟨_, hBody⟩ := wenOrderedScaleFieldsD (sig := emptyDSig) (u := u) (Γ := [.bind (.sort (.succ u))]) (kV := 0)
        (ret := .app (.ind tagOrderedScale [u]) (.var 9)) (lRet := .succ u) rfl
        (.app (.ind tagOrderedScale [u] descOrderedScale rfl rfl) (.var (k := 9) rfl))
      exact ⟨_, .pi (.sort (.succ u)) hBody⟩
    | _ + 15 => cases hd
  recTyped := fun tag d recLvls hd hlen => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons v r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.pi (.ind tagFalse [] descFalse rfl rfl) (.sort v))
        (.pi (.ind tagFalse [] descFalse rfl rfl)
          (.app (A := .ind tagFalse []) (B := .sort v) (.var rfl) (.var rfl)))⟩
    | 1 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons v r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.pi (.ind tagTrue [] descTrue rfl rfl) (.sort v))
        (.pi (.app (A := .ind tagTrue []) (B := .sort v) (.var rfl) (.ctor tagTrue 0 [] descTrue _ rfl rfl rfl))
          (.pi (.ind tagTrue [] descTrue rfl rfl)
            (.app (A := .ind tagTrue []) (B := .sort v) (.var rfl) (.var rfl))))⟩
    | 2 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons v r1 => cases r1 with | nil => cases hlen | cons u r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      let ΓRet : List DCtxEntry :=
        [.bind (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]), .bind (.var 3),
         .bind (appList (.var 0) [.var 1, appList (.ctor tagEq 0 [u]) [.var 2, .var 1]]),
         .bind (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v))),
         .bind (.var 0), .bind (.sort u)]
      have hRet : DHasType wenCoreDescEnv emptyDSig WallMask.li ΓRet (appList (.var 3) [.var 1, .var 0]) (.sort v) := by
        have hm : DHasType wenCoreDescEnv emptyDSig WallMask.li ΓRet (.var 3)
            (.pi (.var 5) (.pi (appList (.ind tagEq [u]) [.var 6, .var 5, .var 0]) (.sort v))) := .var rfl
        exact .app (.app hm (.var rfl)) (.var rfl)
      let ΓMin : List DCtxEntry :=
        [.bind (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v))),
         .bind (.var 0), .bind (.sort u)]
      have hMin : DHasType wenCoreDescEnv emptyDSig WallMask.li ΓMin
          (appList (.var 0) [.var 1, appList (.ctor tagEq 0 [u]) [.var 2, .var 1]]) (.sort v) := by
        have hm : DHasType wenCoreDescEnv emptyDSig WallMask.li ΓMin (.var 0)
            (.pi (.var 2) (.pi (appList (.ind tagEq [u]) [.var 3, .var 2, .var 0]) (.sort v))) := .var rfl
        exact .app (.app hm (.var rfl)) (wenEqReflD (.var rfl) (.var rfl))
      have hMaj : DHasType wenCoreDescEnv emptyDSig WallMask.li
          [.bind (.var 3),
           .bind (appList (.var 0) [.var 1, appList (.ctor tagEq 0 [u]) [.var 2, .var 1]]),
           .bind (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v))),
           .bind (.var 0), .bind (.sort u)]
          (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) (.sort .zero) :=
        wenEqAppD (.var rfl) (.var rfl) (.var rfl)
      have hMot : DHasType wenCoreDescEnv emptyDSig WallMask.li [.bind (.var 0), .bind (.sort u)]
          (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v)))
          (.sort (.imax u (.imax .zero (.succ v)))) :=
        .pi (.var rfl) (.pi (wenEqAppD (.var rfl) (.var rfl) (.var rfl)) (.sort v))
      exact ⟨_, .pi (.sort u) (.pi (.var rfl) (.pi hMot (.pi hMin (.pi (.var rfl) (.pi hMaj hRet)))))⟩
    | 3 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons v r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.pi (.ind tagBool [] descBool rfl rfl) (.sort v))
        (.pi (.app (A := .ind tagBool []) (B := .sort v) (.var rfl) (.ctor tagBool 0 [] descBool _ rfl rfl rfl))
          (.pi (.app (A := .ind tagBool []) (B := .sort v) (.var rfl) (.ctor tagBool 1 [] descBool _ rfl rfl rfl))
            (.pi (.ind tagBool [] descBool rfl rfl)
              (.app (A := .ind tagBool []) (B := .sort v) (.var rfl) (.var rfl)))))⟩
    | 4 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons v r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.pi (.ind tagNat [] descNat rfl rfl) (.sort v))
        (.pi (.app (A := .ind tagNat []) (B := .sort v) (.var rfl) (.ctor tagNat 0 [] descNat _ rfl rfl rfl))
          (.pi (.pi (.ind tagNat [] descNat rfl rfl)
            (.pi (.app (A := .ind tagNat []) (B := .sort v) (.var rfl) (.var rfl))
              (.app (A := .ind tagNat []) (B := .sort v) (.var rfl)
                (.app (.ctor tagNat 1 [] descNat _ rfl rfl rfl) (.var rfl)))))
            (.pi (.ind tagNat [] descNat rfl rfl)
              (.app (A := .ind tagNat []) (B := .sort v) (.var rfl) (.var rfl)))))⟩
    | 5 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons v r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero)
        (.pi (.pi (.app (.app (.ind tagAnd [] descAnd rfl rfl) (.var rfl)) (.var rfl)) (.sort v))
          (.pi (.pi (.var rfl) (.pi (.var rfl)
            (.app (A := appList (.ind tagAnd []) [.var 4, .var 3]) (B := .sort v) (.var rfl)
              (.app (.app (.app (.app (.ctor tagAnd 0 [] descAnd _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl)) (.var rfl)))))
            (.pi (.app (.app (.ind tagAnd [] descAnd rfl rfl) (.var rfl)) (.var rfl))
              (.app (A := appList (.ind tagAnd []) [.var 4, .var 3]) (B := .sort v) (.var rfl) (.var rfl))))))⟩
    | 6 =>
      cases Option.some.inj hd; cases recLvls with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero)
        (.pi (.pi (.app (.app (.ind tagOr [] descOr rfl rfl) (.var rfl)) (.var rfl)) (.sort .zero))
          (.pi (.pi (.var rfl)
            (.app (A := appList (.ind tagOr []) [.var 3, .var 2]) (B := .sort .zero) (.var rfl)
              (.app (.app (.app (.ctor tagOr 0 [] descOr _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl))))
            (.pi (.pi (.var rfl)
              (.app (A := appList (.ind tagOr []) [.var 4, .var 3]) (B := .sort .zero) (.var rfl)
                (.app (.app (.app (.ctor tagOr 1 [] descOr _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl))))
              (.pi (.app (.app (.ind tagOr [] descOr rfl rfl) (.var rfl)) (.var rfl))
                (.app (A := appList (.ind tagOr []) [.var 5, .var 4]) (B := .sort .zero) (.var rfl) (.var rfl)))))))⟩
    | 7 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons m r1 => cases r1 with | nil => cases hlen | cons u r2 => cases r2 with | nil => cases hlen | cons v r3 => cases r3 with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort (.succ u)) (.pi (.sort (.succ v))
        (.pi (.pi (.app (.app (.ind tagProd [u, v] descProd rfl rfl) (.var rfl)) (.var rfl)) (.sort m))
          (.pi (.pi (.var rfl) (.pi (.var rfl)
            (.app (A := appList (.ind tagProd [u, v]) [.var 4, .var 3]) (B := .sort m) (.var rfl)
              (.app (.app (.app (.app (.ctor tagProd 0 [u, v] descProd _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl)) (.var rfl)))))
            (.pi (.app (.app (.ind tagProd [u, v] descProd rfl rfl) (.var rfl)) (.var rfl))
              (.app (A := appList (.ind tagProd [u, v]) [.var 4, .var 3]) (B := .sort m) (.var rfl) (.var rfl))))))⟩
    | 8 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons m r1 => cases r1 with | nil => cases hlen | cons u r2 => cases r2 with | nil => cases hlen | cons v r3 => cases r3 with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort (.succ u)) (.pi (.sort (.succ v))
        (.pi (.pi (.app (.app (.ind tagSum [u, v] descSum rfl rfl) (.var rfl)) (.var rfl)) (.sort m))
          (.pi (.pi (.var rfl)
            (.app (A := appList (.ind tagSum [u, v]) [.var 3, .var 2]) (B := .sort m) (.var rfl)
              (.app (.app (.app (.ctor tagSum 0 [u, v] descSum _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl))))
            (.pi (.pi (.var rfl)
              (.app (A := appList (.ind tagSum [u, v]) [.var 4, .var 3]) (B := .sort m) (.var rfl)
                (.app (.app (.app (.ctor tagSum 1 [u, v] descSum _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl))))
              (.pi (.app (.app (.ind tagSum [u, v] descSum rfl rfl) (.var rfl)) (.var rfl))
                (.app (A := appList (.ind tagSum [u, v]) [.var 5, .var 4]) (B := .sort m) (.var rfl) (.var rfl)))))))⟩
    | 9 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort u) (.pi (.pi (.var rfl) (.sort .zero))
        (.pi (.pi (.app (.app (.ind tagExists [u] descExists rfl rfl) (.var rfl)) (.var rfl)) (.sort .zero))
          (.pi (.pi (.var rfl) (.pi (.app (A := .var 3) (B := .sort .zero) (.var rfl) (.var rfl))
            (.app (A := appList (.ind tagExists [u]) [.var 4, .var 3]) (B := .sort .zero) (.var rfl)
              (.app (.app (.app (.app (.ctor tagExists 0 [u] descExists _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl)) (.var rfl)))))
            (.pi (.app (.app (.ind tagExists [u] descExists rfl rfl) (.var rfl)) (.var rfl))
              (.app (A := appList (.ind tagExists [u]) [.var 4, .var 3]) (B := .sort .zero) (.var rfl) (.var rfl))))))⟩
    | 10 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons m r1 => cases r1 with | nil => cases hlen | cons u r2 => cases r2 with | nil => cases hlen | cons v r3 => cases r3 with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort (.succ u)) (.pi (.pi (.var rfl) (.sort (.succ v)))
        (.pi (.pi (.app (.app (.ind tagSigma [u, v] descSigma rfl rfl) (.var rfl)) (.var rfl)) (.sort m))
          (.pi (.pi (.var rfl) (.pi (.app (A := .var 3) (B := .sort (.succ v)) (.var rfl) (.var rfl))
            (.app (A := appList (.ind tagSigma [u, v]) [.var 4, .var 3]) (B := .sort m) (.var rfl)
              (.app (.app (.app (.app (.ctor tagSigma 0 [u, v] descSigma _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl)) (.var rfl)))))
            (.pi (.app (.app (.ind tagSigma [u, v] descSigma rfl rfl) (.var rfl)) (.var rfl))
              (.app (A := appList (.ind tagSigma [u, v]) [.var 4, .var 3]) (B := .sort m) (.var rfl) (.var rfl))))))⟩
    | 11 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons m r1 => cases r1 with | nil => cases hlen | cons u r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      exact ⟨_, .pi (.sort (.succ u))
        (.pi (.pi (wenListAppD (.var rfl)) (.sort m))
          (.pi (.app (A := .app (.ind tagList [u]) (.var 1)) (B := .sort m) (.var rfl)
            (.app (.ctor tagList 0 [u] descList _ rfl rfl rfl) (.var rfl)))
            (.pi (.pi (.var rfl) (.pi (wenListAppD (.var rfl))
              (.pi (.app (A := .app (.ind tagList [u]) (.var 4)) (B := .sort m) (.var rfl) (.var rfl))
                (.app (A := .app (.ind tagList [u]) (.var 5)) (B := .sort m) (.var rfl)
                  (wenListConsD (.var rfl) (.var rfl) (.var rfl))))))
              (.pi (wenListAppD (.var rfl))
                (.app (A := .app (.ind tagList [u]) (.var 4)) (B := .sort m) (.var rfl) (.var rfl))))))⟩
    | 12 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hAppMot : ∀ {Γ : List DCtxEntry} {S R s m t tr : DTm},
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ m
            (.pi S (.pi (appList (.ind tagTrace [u]) [shift 1 0 S, shift 1 0 R, shift 1 0 s, .var 0]) (.sort .zero))) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ t S →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ tr (appList (.ind tagTrace [u]) [S, R, s, t]) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (appList m [t, tr]) (.sort .zero) := by
        intro Γ S R s m t tr hm ht htr
        have h1 := DHasType.app hm ht
        change DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.app m t)
          (.pi (appList (.ind tagTrace [u]) [substAt 0 t (shift 1 0 S), substAt 0 t (shift 1 0 R), substAt 0 t (shift 1 0 s), t]) (.sort .zero)) at h1
        rw [substShift 0 t S, substShift 0 t R, substShift 0 t s] at h1
        exact .app h1 htr
      have hC0 : ∀ {Γ : List DCtxEntry} {S R s : DTm},
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ S (.sort (.succ u)) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ R (.pi S (.pi (shift 1 0 S) (.sort .zero))) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ s S →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (appList (.ctor tagTrace 0 [u]) [S, R, s])
            (appList (.ind tagTrace [u]) [S, R, s, s]) := by
        intro Γ S R s hS hR hs
        have h0 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.ctor tagTrace 0 [u])
            (.pi (.sort (.succ u)) (.pi (.pi (.var 0) (.pi (.var 1) (.sort .zero)))
              (.pi (.var 1) (appList (.ind tagTrace [u]) [.var 2, .var 1, .var 0, .var 0])))) :=
          .ctor tagTrace 0 [u] descTrace _ rfl rfl rfl
        have h1 := DHasType.app h0 hS
        change DHasType wenCoreDescEnv emptyDSig WallMask.li Γ _
          (.pi (.pi S (.pi (shift 1 0 S) (.sort .zero)))
            (.pi (shift 1 0 S) (appList (.ind tagTrace [u]) [shift 1 0 (shift 1 0 S), .var 1, .var 0, .var 0]))) at h1
        rw [shift1Twice] at h1
        have h2 := DHasType.app h1 hR
        change DHasType wenCoreDescEnv emptyDSig WallMask.li Γ _
          (.pi (substAt 0 R (shift 1 0 S))
            (appList (.ind tagTrace [u]) [substAt 1 (shift 1 0 R) (shift 2 0 S), shift 1 0 R, .var 0, .var 0])) at h2
        rw [substShift 0 R S, substShiftZero 1 R S] at h2
        have h3 := DHasType.app h2 hs
        change DHasType wenCoreDescEnv emptyDSig WallMask.li Γ _
          (appList (.ind tagTrace [u]) [substAt 0 s (shift 1 0 S), substAt 0 s (shift 1 0 R), s, s]) at h3
        rw [substShift 0 s S, substShift 0 s R] at h3; exact h3
      have hC1 : ∀ {Γ : List DCtxEntry},
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 9) (.sort (.succ u)) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 8) (.pi (.var 9) (.pi (.var 10) (.sort .zero))) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 7) (.var 9) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 4) (.var 9) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 3) (.var 9) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 2) (appList (.ind tagTrace [u]) [.var 9, .var 8, .var 7, .var 4]) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 1) (appList (.var 8) [.var 4, .var 3]) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ
            (appList (.ctor tagTrace 1 [u]) [.var 9, .var 8, .var 7, .var 4, .var 3, .var 2, .var 1])
            (appList (.ind tagTrace [u]) [.var 9, .var 8, .var 7, .var 3]) := by
        intro Γ hS hR hs ha hb htr hrab
        have h0 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.ctor tagTrace 1 [u])
            (.pi (.sort (.succ u)) (.pi (.pi (.var 0) (.pi (.var 1) (.sort .zero)))
              (.pi (.var 1) (.pi (.var 2) (.pi (.var 3)
                (.pi (appList (.ind tagTrace [u]) [.var 4, .var 3, .var 2, .var 1])
                  (.pi (appList (.var 4) [.var 2, .var 1])
                    (appList (.ind tagTrace [u]) [.var 6, .var 5, .var 4, .var 2])))))))) :=
          .ctor tagTrace 1 [u] descTrace _ rfl rfl rfl
        exact .app (.app (.app (.app (.app (.app (.app h0 hS) hR) hs) ha) hb) htr) hrab
      exact ⟨_, .pi (.sort (.succ u)) (.pi (.pi (.var rfl) (.pi (.var rfl) (.sort .zero))) (.pi (.var rfl)
        (.pi (.pi (.var rfl) (.pi (wenTraceAppD (.var rfl) (.var rfl) (.var rfl) (.var rfl)) (.sort .zero)))
          (.pi (hAppMot (.var rfl) (.var rfl) (hC0 (.var rfl) (.var rfl) (.var rfl)))
            (.pi (.pi (.var rfl) (.pi (.var rfl) (.pi (wenTraceAppD (.var rfl) (.var rfl) (.var rfl) (.var rfl))
              (.pi (wenBinRelAppD (V := .var 7) (.var rfl) (.var rfl) (.var rfl))
                (.pi (hAppMot (.var rfl) (.var rfl) (.var rfl))
                  (hAppMot (.var rfl) (.var rfl) (hC1 (.var rfl) (.var rfl) (.var rfl) (.var rfl) (.var rfl) (.var rfl) (.var rfl))))))))
              (.pi (.var rfl) (.pi (wenTraceAppD (.var rfl) (.var rfl) (.var rfl) (.var rfl))
                (hAppMot (.var rfl) (.var rfl) (.var rfl)))))))))⟩
    | 13 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have hAppMot : ∀ {Γ : List DCtxEntry} {S A L m s xs t tr : DTm},
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ m
            (.pi S (.pi (.app (.ind tagList [v]) (shift 1 0 A)) (.pi (shift 2 0 S)
              (.pi (appList (.ind tagLTrace [u, v]) [shift 3 0 S, shift 3 0 A, shift 3 0 L, .var 2, .var 1, .var 0]) (.sort .zero))))) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ s S →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ xs (.app (.ind tagList [v]) A) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ t S →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ tr (appList (.ind tagLTrace [u, v]) [S, A, L, s, xs, t]) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (appList m [s, xs, t, tr]) (.sort .zero) := by
        intro Γ S A L m s xs t tr hm hs hxs ht htr
        have h1 := DHasType.app hm hs
        change DHasType wenCoreDescEnv emptyDSig WallMask.li Γ _
          (.pi (.app (.ind tagList [v]) (substAt 0 s (shift 1 0 A)))
            (.pi (substAt 1 (shift 1 0 s) (shift 2 0 S))
              (.pi (appList (.ind tagLTrace [u, v])
                [substAt 2 (shift 1 0 (shift 1 0 s)) (shift 3 0 S), substAt 2 (shift 1 0 (shift 1 0 s)) (shift 3 0 A),
                 substAt 2 (shift 1 0 (shift 1 0 s)) (shift 3 0 L), shift 1 0 (shift 1 0 s), .var 1, .var 0]) (.sort .zero)))) at h1
        rw [shift1Twice, substShift 0 s A, substShiftZero 1 s S, substShiftZero 2 s S, substShiftZero 2 s A, substShiftZero 2 s L] at h1
        have h2 := DHasType.app h1 hxs
        change DHasType wenCoreDescEnv emptyDSig WallMask.li Γ _
          (.pi (substAt 0 xs (shift 1 0 S))
            (.pi (appList (.ind tagLTrace [u, v])
              [substAt 1 (shift 1 0 xs) (shift 2 0 S), substAt 1 (shift 1 0 xs) (shift 2 0 A),
               substAt 1 (shift 1 0 xs) (shift 2 0 L), substAt 1 (shift 1 0 xs) (shift 2 0 s), shift 1 0 xs, .var 0]) (.sort .zero))) at h2
        rw [substShift 0 xs S, substShiftZero 1 xs S, substShiftZero 1 xs A, substShiftZero 1 xs L, substShiftZero 1 xs s] at h2
        have h3 := DHasType.app h2 ht
        change DHasType wenCoreDescEnv emptyDSig WallMask.li Γ _
          (.pi (appList (.ind tagLTrace [u, v])
            [substAt 0 t (shift 1 0 S), substAt 0 t (shift 1 0 A), substAt 0 t (shift 1 0 L),
             substAt 0 t (shift 1 0 s), substAt 0 t (shift 1 0 xs), t]) (.sort .zero)) at h3
        rw [substShift 0 t S, substShift 0 t A, substShift 0 t L, substShift 0 t s, substShift 0 t xs] at h3
        exact .app h3 htr
      have hC0 : ∀ {Γ : List DCtxEntry},
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 4) (.sort (.succ u)) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 3) (.sort (.succ v)) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 2) (.pi (.var 4) (.pi (.var 4) (.pi (.var 6) (.sort .zero)))) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 0) (.var 4) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (appList (.ctor tagLTrace 0 [u, v]) [.var 4, .var 3, .var 2, .var 0])
            (appList (.ind tagLTrace [u, v]) [.var 4, .var 3, .var 2, .var 0, .app (.ctor tagList 0 [v]) (.var 3), .var 0]) := by
        intro Γ hS hA hL hs
        have h0 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.ctor tagLTrace 0 [u, v])
            (.pi (.sort (.succ u)) (.pi (.sort (.succ v))
              (.pi (.pi (.var 1) (.pi (.var 1) (.pi (.var 3) (.sort .zero))))
                (.pi (.var 2) (appList (.ind tagLTrace [u, v]) [.var 3, .var 2, .var 1, .var 0, .app (.ctor tagList 0 [v]) (.var 2), .var 0]))))) :=
          .ctor tagLTrace 0 [u, v] descLTrace _ rfl rfl rfl
        have ha1 := DHasType.app h0 hS; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha1
        have ha2 := DHasType.app ha1 hA; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha2
        have ha3 := DHasType.app ha2 hL; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha3
        exact .app ha3 hs
      have hC1 : ∀ {Γ : List DCtxEntry},
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 12) (.sort (.succ u)) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 11) (.sort (.succ v)) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 10) (.pi (.var 12) (.pi (.var 12) (.pi (.var 14) (.sort .zero)))) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 7) (.var 12) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 6) (.var 12) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 5) (.var 12) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 4) (.var 11) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 3) (.app (.ind tagList [v]) (.var 11)) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 2) (appList (.var 10) [.var 7, .var 4, .var 6]) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 1) (appList (.ind tagLTrace [u, v]) [.var 12, .var 11, .var 10, .var 6, .var 3, .var 5]) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ
            (appList (.ctor tagLTrace 1 [u, v]) [.var 12, .var 11, .var 10, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1])
            (appList (.ind tagLTrace [u, v]) [.var 12, .var 11, .var 10, .var 7, appList (.ctor tagList 1 [v]) [.var 11, .var 4, .var 3], .var 5]) := by
        intro Γ hS hA hL hs1 hs2 hs3 ha hxs hrel htr
        have h0 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.ctor tagLTrace 1 [u, v])
            (.pi (.sort (.succ u)) (.pi (.sort (.succ v))
              (.pi (.pi (.var 1) (.pi (.var 1) (.pi (.var 3) (.sort .zero))))
                (.pi (.var 2) (.pi (.var 3) (.pi (.var 4) (.pi (.var 4)
                  (.pi (.app (.ind tagList [v]) (.var 5))
                    (.pi (appList (.var 5) [.var 4, .var 1, .var 3])
                      (.pi (appList (.ind tagLTrace [u, v]) [.var 8, .var 7, .var 6, .var 4, .var 1, .var 3])
                        (appList (.ind tagLTrace [u, v]) [.var 9, .var 8, .var 7, .var 6, appList (.ctor tagList 1 [v]) [.var 8, .var 3, .var 2], .var 4]))))))))))) :=
          .ctor tagLTrace 1 [u, v] descLTrace _ rfl rfl rfl
        have ha1 := DHasType.app h0 hS; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha1
        have ha2 := DHasType.app ha1 hA; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha2
        have ha3 := DHasType.app ha2 hL; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha3
        have ha4 := DHasType.app ha3 hs1; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha4
        have ha5 := DHasType.app ha4 hs2; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha5
        have ha6 := DHasType.app ha5 hs3; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha6
        have ha7 := DHasType.app ha6 ha; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha7
        have ha8 := DHasType.app ha7 hxs; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha8
        have ha9 := DHasType.app ha8 hrel; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha9
        exact .app ha9 htr
      let Γ3 : List DCtxEntry :=
        [.bind (.pi (.var 1) (.pi (.var 1) (.pi (.var 3) (.sort .zero)))),
         .bind (.sort (.succ v)), .bind (.sort (.succ u))]
      let tMot : DTm :=
        .pi (.var 2) (.pi (.app (.ind tagList [v]) (.var 2)) (.pi (.var 4)
          (.pi (appList (.ind tagLTrace [u, v]) [.var 5, .var 4, .var 3, .var 2, .var 1, .var 0]) (.sort .zero))))
      have hMot : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ3 tMot _ :=
        .pi (.var (k := 2) rfl) (.pi (wenListAppD (.var (k := 2) rfl)) (.pi (.var (k := 4) rfl)
          (.pi (wenLTraceAppD (.var (k := 5) rfl) (.var (k := 4) rfl) (.var (k := 3) rfl) (.var (k := 2) rfl) (.var (k := 1) rfl) (.var (k := 0) rfl)) (.sort .zero))))
      let tMin0 : DTm :=
        .pi (.var 3) (appList (.var 1) [.var 0, .app (.ctor tagList 0 [v]) (.var 3), .var 0,
          appList (.ctor tagLTrace 0 [u, v]) [.var 4, .var 3, .var 2, .var 0]])
      have hMin0 : DHasType wenCoreDescEnv emptyDSig WallMask.li (.bind tMot :: Γ3) tMin0 _ :=
        .pi (.var (k := 3) rfl) (hAppMot (S := .var 4) (A := .var 3) (L := .var 2) (.var (k := 1) rfl) (.var (k := 0) rfl)
          (.app (.ctor tagList 0 [v] descList _ rfl rfl rfl) (.var (k := 3) rfl)) (.var (k := 0) rfl)
          (hC0 (.var (k := 4) rfl) (.var (k := 3) rfl) (.var (k := 2) rfl) (.var (k := 0) rfl)))
      let tMin1 : DTm :=
        .pi (.var 4) (.pi (.var 5) (.pi (.var 6) (.pi (.var 6) (.pi (.app (.ind tagList [v]) (.var 7))
          (.pi (appList (.var 7) [.var 4, .var 1, .var 3])
            (.pi (appList (.ind tagLTrace [u, v]) [.var 10, .var 9, .var 8, .var 4, .var 1, .var 3])
              (.pi (appList (.var 8) [.var 5, .var 2, .var 4, .var 0])
                (appList (.var 9) [.var 7, appList (.ctor tagList 1 [v]) [.var 11, .var 4, .var 3], .var 5,
                  appList (.ctor tagLTrace 1 [u, v]) [.var 12, .var 11, .var 10, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1]]))))))))
      have hMin1 : DHasType wenCoreDescEnv emptyDSig WallMask.li (.bind tMin0 :: .bind tMot :: Γ3) tMin1 _ :=
        .pi (.var (k := 4) rfl) (.pi (.var (k := 5) rfl) (.pi (.var (k := 6) rfl) (.pi (.var (k := 6) rfl)
          (.pi (wenListAppD (.var (k := 7) rfl))
            (.pi (wenTriRelAppD (S := .var 9) (A := .var 8) (.var (k := 7) rfl) (.var (k := 4) rfl) (.var (k := 1) rfl) (.var (k := 3) rfl))
              (.pi (wenLTraceAppD (.var (k := 10) rfl) (.var (k := 9) rfl) (.var (k := 8) rfl) (.var (k := 4) rfl) (.var (k := 1) rfl) (.var (k := 3) rfl))
                (.pi (hAppMot (S := .var 11) (A := .var 10) (L := .var 9) (.var (k := 8) rfl) (.var (k := 5) rfl) (.var (k := 2) rfl) (.var (k := 4) rfl) (.var (k := 0) rfl))
                  (hAppMot (S := .var 12) (A := .var 11) (L := .var 10) (.var (k := 9) rfl) (.var (k := 7) rfl) (wenListConsD (.var (k := 11) rfl) (.var (k := 4) rfl) (.var (k := 3) rfl)) (.var (k := 5) rfl)
                    (hC1 (.var (k := 12) rfl) (.var (k := 11) rfl) (.var (k := 10) rfl) (.var (k := 7) rfl) (.var (k := 6) rfl) (.var (k := 5) rfl) (.var (k := 4) rfl) (.var (k := 3) rfl) (.var (k := 2) rfl) (.var (k := 1) rfl))))))))))
      have hRest : DHasType wenCoreDescEnv emptyDSig WallMask.li (.bind tMin1 :: .bind tMin0 :: .bind tMot :: Γ3)
          (.pi (.var 5) (.pi (.app (.ind tagList [v]) (.var 5)) (.pi (.var 7)
            (.pi (appList (.ind tagLTrace [u, v]) [.var 8, .var 7, .var 6, .var 2, .var 1, .var 0])
              (appList (.var 6) [.var 3, .var 2, .var 1, .var 0]))))) _ :=
        .pi (.var (k := 5) rfl) (.pi (wenListAppD (.var (k := 5) rfl)) (.pi (.var (k := 7) rfl)
          (.pi (wenLTraceAppD (.var (k := 8) rfl) (.var (k := 7) rfl) (.var (k := 6) rfl) (.var (k := 2) rfl) (.var (k := 1) rfl) (.var (k := 0) rfl))
            (hAppMot (S := .var 9) (A := .var 8) (L := .var 7) (.var (k := 6) rfl) (.var (k := 3) rfl) (.var (k := 2) rfl) (.var (k := 1) rfl) (.var (k := 0) rfl)))))
      exact ⟨_, .pi (.sort (.succ u)) (.pi (.sort (.succ v))
        (.pi (.pi (.var rfl) (.pi (.var rfl) (.pi (.var rfl) (.sort .zero))))
          (.pi hMot (.pi hMin0 (.pi hMin1 hRest)))))⟩
    | 14 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons m r1 => cases r1 with | nil => cases hlen | cons u r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      let ΓMot : List DCtxEntry :=
        [.bind (.pi (.app (.ind tagOrderedScale [u]) (.var 0)) (.sort m)), .bind (.sort (.succ u))]
      have hCtor0 : ∀ {Γ : List DCtxEntry},
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 10) (.sort (.succ u)) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 8) (.var 10) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 7) (.pi (.var 10) (.pi (.var 11) (.var 12))) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 6) (.pi (.var 10) (.pi (.var 11) (.sort .zero))) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 5) (.var 10) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 4) (.pi (.var 10) (appList (.var 7) [.var 0, .var 0])) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 3)
            (.pi (.var 10) (.pi (.var 11) (.pi (.var 12)
              (.pi (appList (.var 9) [.var 2, .var 1])
                (.pi (appList (.var 10) [.var 2, .var 1])
                  (appList (.var 11) [.var 4, .var 2])))))) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 2)
            (.pi (.var 10) (appList (.ind tagEq [.succ u]) [.var 11, appList (.var 8) [.var 9, .var 0], .var 0])) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 1)
            (.pi (.var 10) (appList (.ind tagEq [.succ u]) [.var 11, appList (.var 8) [.var 0, .var 9], .var 0])) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 0)
            (.pi (.var 10) (.pi (.var 11) (.pi (.var 12) (.pi (.var 13)
              (.pi (appList (.var 10) [.var 3, .var 2])
                (.pi (appList (.var 11) [.var 2, .var 1])
                  (appList (.var 12)
                    [appList (.var 13) [.var 5, .var 3],
                     appList (.var 13) [.var 4, .var 2]]))))))) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ
            (appList (.ctor tagOrderedScale 0 [u]) [.var 10, .var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0])
            (.app (.ind tagOrderedScale [u]) (.var 10)) := by
        intro Γ hV h0 h1 h2 h3 h4 h5 h6 h7 h8
        have hc := DHasType.ctor (env := wenCoreDescEnv) (sig := emptyDSig) (w := WallMask.li) (Γ := Γ)
          tagOrderedScale 0 [u] descOrderedScale _ rfl rfl rfl
        dsimp only [ctorType, descOrderedScale, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
          instLevel, levelAt, appList, paramVars, List.map, List.append, List.length] at hc
        have ha0 := DHasType.app hc hV; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha0
        have ha1 := DHasType.app ha0 h0; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha1
        have ha2 := DHasType.app ha1 h1; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha2
        have ha3 := DHasType.app ha2 h2; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha3
        have ha4 := DHasType.app ha3 h3; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha4
        have ha5 := DHasType.app ha4 h4; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha5
        have ha6 := DHasType.app ha5 h5; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha6
        have ha7 := DHasType.app ha6 h6; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha7
        have ha8 := DHasType.app ha7 h7; dsimp only [substTop, substAt, shift, natBle, natEqBool, appList] at ha8
        exact .app ha8 h8
      have ⟨_, hMin0⟩ := wenOrderedScaleFieldsD (sig := emptyDSig) (u := u) (Γ := ΓMot) (kV := 1)
        (ret := .app (.var 9) (appList (.ctor tagOrderedScale 0 [u]) [.var 10, .var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0]))
        (lRet := m) rfl
        (.app (A := .app (.ind tagOrderedScale [u]) (.var 10)) (B := .sort m) (.var (k := 9) rfl)
          (hCtor0 (.var (k := 10) rfl) (.var (k := 8) rfl) (.var (k := 7) rfl) (.var (k := 6) rfl) (.var (k := 5) rfl)
            (.var (k := 4) rfl) (.var (k := 3) rfl) (.var (k := 2) rfl) (.var (k := 1) rfl) (.var (k := 0) rfl)))
      exact ⟨_, .pi (.sort (.succ u))
        (.pi (.pi (.app (.ind tagOrderedScale [u] descOrderedScale rfl rfl) (.var rfl)) (.sort m))
          (.pi hMin0
            (.pi (.app (.ind tagOrderedScale [u] descOrderedScale rfl rfl) (.var rfl))
              (.app (A := .app (.ind tagOrderedScale [u]) (.var 3)) (B := .sort m) (.var rfl) (.var rfl)))))⟩
    | _ + 15 => cases hd
  fieldsTyped := fun tag ci d c lvls hd hgc hlen => by
    match tag with
    | 0 => cases Option.some.inj hd; cases ci <;> cases hgc
    | 1 => cases Option.some.inj hd; cases ci with | zero => cases Option.some.inj hgc; trivial | succ _ => cases hgc
    | 2 => cases Option.some.inj hd; cases ci with | zero => cases Option.some.inj hgc; trivial | succ _ => cases hgc
    | 3 =>
      cases Option.some.inj hd
      cases ci with | zero => cases Option.some.inj hgc; trivial | succ ci' => cases ci' with | zero => cases Option.some.inj hgc; trivial | succ _ => cases hgc
    | 4 =>
      cases Option.some.inj hd
      cases ci with
      | zero => cases Option.some.inj hgc; trivial
      | succ ci' => cases ci' with | zero => cases Option.some.inj hgc; exact ⟨trivial, trivial⟩ | succ _ => cases hgc
    | 5 =>
      cases Option.some.inj hd
      cases lvls with | cons _ _ => cases hlen | nil =>
      cases ci with | succ _ => cases hgc | zero => cases Option.some.inj hgc; exact ⟨.var rfl, .var rfl, trivial⟩
    | 6 =>
      cases Option.some.inj hd
      cases lvls with | cons _ _ => cases hlen | nil =>
      cases ci with
      | zero => cases Option.some.inj hgc; exact ⟨.var rfl, trivial⟩
      | succ ci' => cases ci' with | zero => cases Option.some.inj hgc; exact ⟨.var rfl, trivial⟩ | succ _ => cases hgc
    | 7 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      cases ci with | succ _ => cases hgc | zero => cases Option.some.inj hgc; exact ⟨.var rfl, .var rfl, trivial⟩
    | 8 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      cases ci with
      | zero => cases Option.some.inj hgc; exact ⟨.var rfl, trivial⟩
      | succ ci' => cases ci' with | zero => cases Option.some.inj hgc; exact ⟨.var rfl, trivial⟩ | succ _ => cases hgc
    | 9 =>
      cases Option.some.inj hd
      cases ci with | succ _ => cases hgc | zero =>
      cases Option.some.inj hgc
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      exact ⟨.var rfl, .app (A := .var 2) (B := .sort .zero) (.var rfl) (.var rfl), trivial⟩
    | 10 =>
      cases Option.some.inj hd
      cases ci with | succ _ => cases hgc | zero =>
      cases Option.some.inj hgc
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      exact ⟨.var rfl, .app (A := .var 2) (B := .sort (.succ v)) (.var rfl) (.var rfl), trivial⟩
    | 11 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      cases ci with
      | zero => cases Option.some.inj hgc; trivial
      | succ ci' => cases ci' with | zero => cases Option.some.inj hgc; exact ⟨.var rfl, trivial, trivial⟩ | succ _ => cases hgc
    | 12 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      cases ci with
      | zero => cases Option.some.inj hgc; trivial
      | succ ci' =>
        cases ci' with
        | zero => cases Option.some.inj hgc; exact ⟨.var rfl, .var rfl, trivial, wenBinRelAppD (V := .var 5) (.var rfl) (.var rfl) (.var rfl), trivial⟩
        | succ _ => cases hgc
    | 13 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      cases ci with
      | zero => cases Option.some.inj hgc; exact ⟨.var rfl, trivial⟩
      | succ ci' =>
        cases ci' with
        | zero =>
          cases Option.some.inj hgc
          exact ⟨.var rfl, .var rfl, .var rfl, .var rfl, wenListAppD (.var rfl),
            wenTriRelAppD (S := .var 7) (A := .var 6) (.var rfl) (.var rfl) (.var rfl) (.var rfl), trivial, trivial⟩
        | succ _ => cases hgc
    | 14 =>
      cases Option.some.inj hd
      cases ci with | succ _ => cases hgc | zero =>
      cases Option.some.inj hgc
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hConvZero : ∀ {Γ : List DCtxEntry} {t : DTm} {l : XingLevel},
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ t (.sort (.imax l .zero)) →
          DHasType wenCoreDescEnv emptyDSig WallMask.li Γ t (.sort .zero) :=
        fun h => .conv h (.sort .zero) (.symm (.sortLvl (fun _ => rfl)))
      have hShiftBind : ∀ (xs : List DCtxEntry) (A : DTm) (Δ : List DCtxEntry),
          lookupTy (xs ++ .bind A :: Δ) xs.length = some (shift (xs.length + 1) 0 A) := by
        intro xs A Δ
        induction xs with
        | nil => rfl
        | cons e xs ih =>
          simp only [List.cons_append, List.length_cons]
          unfold lookupTy
          cases e <;> simp only [ih, Option.map, shiftAdd]
      have hLkOp14 : ∀ (xs Δ : List DCtxEntry) (n : Nat), xs.length = n →
          DHasType wenCoreDescEnv emptyDSig WallMask.li
            (xs ++ .bind (.pi (.var 1) (.pi (.var 2) (.var 3))) :: Δ)
            (.var n) (.pi (.var (n + 2)) (.pi (.var (n + 3)) (.var (n + 4)))) := by
        intro xs Δ n hn; subst hn
        have h := hShiftBind xs (.pi (.var 1) (.pi (.var 2) (.var 3))) Δ
        have hb1 : natBle 0 1 = true := rfl
        have hb2 : natBle 1 2 = true := rfl
        have hb3 : natBle 2 3 = true := rfl
        simp only [shift, hb1, hb2, hb3] at h
        have e1 : 1 + (xs.length + 1) = xs.length + 2 := by omega
        have e2 : 2 + (xs.length + 1) = xs.length + 3 := by omega
        have e3 : 3 + (xs.length + 1) = xs.length + 4 := by omega
        rw [e1, e2, e3] at h; exact .var h
      have hLkRel14 : ∀ (xs Δ : List DCtxEntry) (n : Nat), xs.length = n →
          DHasType wenCoreDescEnv emptyDSig WallMask.li
            (xs ++ .bind (.pi (.var 2) (.pi (.var 3) (.sort .zero))) :: Δ)
            (.var n) (.pi (.var (n + 3)) (.pi (.var (n + 4)) (.sort .zero))) := by
        intro xs Δ n hn; subst hn
        have h := hShiftBind xs (.pi (.var 2) (.pi (.var 3) (.sort .zero))) Δ
        have hb1 : natBle 0 2 = true := rfl
        have hb2 : natBle 1 3 = true := rfl
        simp only [shift, hb1, hb2] at h
        have e1 : 2 + (xs.length + 1) = xs.length + 3 := by omega
        have e2 : 3 + (xs.length + 1) = xs.length + 4 := by omega
        rw [e1, e2] at h; exact .var h
      have hLkV14 : ∀ (xs Δ : List DCtxEntry) (k n : Nat), xs.length = n →
          DHasType wenCoreDescEnv emptyDSig WallMask.li (xs ++ .bind (.var k) :: Δ) (.var n) (.var (k + (n + 1))) := by
        intro xs Δ k n hn; subst hn
        have h := hShiftBind xs (.var k) Δ
        simp only [shift, natBle] at h; exact .var h
      exact ⟨.var rfl,
        .pi (.var rfl) (.pi (.var rfl) (.var rfl)),
        .pi (.var rfl) (.pi (.var rfl) (.sort .zero)),
        .var rfl,
        .pi (.var rfl) (wenBinRelAppD (V := .var 5) (.var rfl) (.var rfl) (.var rfl)),
        hConvZero (.pi (.var rfl) (hConvZero (.pi (.var rfl) (hConvZero (.pi (.var rfl)
          (hConvZero (.pi (wenBinRelAppD (V := .var 8) (.var rfl) (.var rfl) (.var rfl))
            (hConvZero (.pi (wenBinRelAppD (V := .var 9) (.var rfl) (.var rfl) (.var rfl))
              (wenBinRelAppD (V := .var 10) (.var rfl) (.var rfl) (.var rfl))))))))))),
        hConvZero (.pi (.var (k := 6) rfl) (wenEqAppD (.var (k := 7) rfl) (wenBinOpAppD (V := .var 7) (.var (k := 5) rfl) (.var (k := 6) rfl) (.var (k := 0) rfl)) (.var (k := 0) rfl))),
        hConvZero (.pi (.var (k := 7) rfl) (wenEqAppD (.var (k := 8) rfl) (wenBinOpAppD (V := .var 8) (.var (k := 6) rfl) (.var (k := 0) rfl) (.var (k := 7) rfl)) (.var (k := 0) rfl))),
        hConvZero (.pi (.var (k := 8) rfl) (hConvZero (.pi (.var (k := 9) rfl) (hConvZero (.pi (.var (k := 10) rfl) (hConvZero (.pi (.var (k := 11) rfl)
          (hConvZero (.pi (wenBinRelAppD (V := .var 12) (hLkRel14 [_, _, _, _, _, _, _, _, _] _ 9 rfl) (hLkV14 [_, _, _] _ 8 3 rfl) (hLkV14 [_, _] _ 9 2 rfl))
            (hConvZero (.pi (wenBinRelAppD (V := .var 13) (hLkRel14 [_, _, _, _, _, _, _, _, _, _] _ 10 rfl) (hLkV14 [_, _] _ 10 2 rfl) (hLkV14 [_] _ 11 1 rfl))
              (wenBinRelAppD (V := .var 14) (hLkRel14 [_, _, _, _, _, _, _, _, _, _, _] _ 11 rfl)
                (wenBinOpAppD (V := .var 14) (hLkOp14 [_, _, _, _, _, _, _, _, _, _, _, _] _ 12 rfl) (hLkV14 [_, _, _, _, _] _ 8 5 rfl) (hLkV14 [_, _, _] _ 10 3 rfl))
                (wenBinOpAppD (V := .var 14) (hLkOp14 [_, _, _, _, _, _, _, _, _, _, _, _] _ 12 rfl) (hLkV14 [_, _, _, _] _ 9 4 rfl) (hLkV14 [_, _] _ 11 2 rfl)))))))))))))),
        trivial⟩
    | _ + 15 => cases hd

private theorem wenBinRelAppV {val : Nat → Nat} {env : DescIndEnv} {sig : DSig} {Γ : List DCtxEntry} {V R a b : DTm}
    (hR : DHasTypeVal val 5 env sig WallMask.li Γ R (.pi V (.pi (shift 1 0 V) (.sort .zero))))
    (ha : DHasTypeVal val 5 env sig WallMask.li Γ a V)
    (hb : DHasTypeVal val 5 env sig WallMask.li Γ b V) :
    DHasTypeVal val 5 env sig WallMask.li Γ (appList R [a, b]) (.sort .zero) := by
  have h1 := DHasTypeVal.app hR ha
  change DHasTypeVal val 5 env sig WallMask.li Γ (.app R a)
    (.pi (substAt 0 a (shift 1 0 V)) (.sort .zero)) at h1
  rw [substShift 0 a V] at h1; exact .app h1 hb

private theorem wenBinOpAppV {val : Nat → Nat} {env : DescIndEnv} {sig : DSig} {Γ : List DCtxEntry} {V f a b : DTm}
    (hf : DHasTypeVal val 5 env sig WallMask.li Γ f (.pi V (.pi (shift 1 0 V) (shift 2 0 V))))
    (ha : DHasTypeVal val 5 env sig WallMask.li Γ a V)
    (hb : DHasTypeVal val 5 env sig WallMask.li Γ b V) :
    DHasTypeVal val 5 env sig WallMask.li Γ (appList f [a, b]) V := by
  have h1 := DHasTypeVal.app hf ha
  change DHasTypeVal val 5 env sig WallMask.li Γ (.app f a)
    (.pi (substAt 0 a (shift 1 0 V)) (substAt 1 (shift 1 0 a) (shift 2 0 V))) at h1
  rw [substShift 0 a V, substShiftZero 1 a V] at h1
  have h2 := DHasTypeVal.app h1 hb
  change DHasTypeVal val 5 env sig WallMask.li Γ (appList f [a, b]) (substAt 0 b (shift 1 0 V)) at h2
  rw [substShift 0 b V] at h2; exact h2

private theorem wenTriRelAppV {val : Nat → Nat} {env : DescIndEnv} {sig : DSig} {Γ : List DCtxEntry}
    {S A L s1 a s2 : DTm}
    (hL : DHasTypeVal val 5 env sig WallMask.li Γ L (.pi S (.pi (shift 1 0 A) (.pi (shift 2 0 S) (.sort .zero)))))
    (hs1 : DHasTypeVal val 5 env sig WallMask.li Γ s1 S)
    (ha : DHasTypeVal val 5 env sig WallMask.li Γ a A)
    (hs2 : DHasTypeVal val 5 env sig WallMask.li Γ s2 S) :
    DHasTypeVal val 5 env sig WallMask.li Γ (appList L [s1, a, s2]) (.sort .zero) := by
  have h1 := DHasTypeVal.app hL hs1
  change DHasTypeVal val 5 env sig WallMask.li Γ (.app L s1)
    (.pi (substAt 0 s1 (shift 1 0 A)) (.pi (substAt 1 (shift 1 0 s1) (shift 2 0 S)) (.sort .zero))) at h1
  rw [substShift 0 s1 A, substShiftZero 1 s1 S] at h1
  have h2 := DHasTypeVal.app h1 ha
  change DHasTypeVal val 5 env sig WallMask.li Γ (appList L [s1, a])
    (.pi (substAt 0 a (shift 1 0 S)) (.sort .zero)) at h2
  rw [substShift 0 a S] at h2; exact .app h2 hs2

private theorem indInstLevelsOkList {val : Nat → Nat} {u : XingLevel}
    (hu : evalLevel val (.succ (.succ u)) ≤ 5) : IndInstLevelsOk val 5 descList [u] := by
  have hu1 : evalLevel val (.succ u) ≤ 5 := Nat.le_trans (Nat.le_succ _) hu
  have hu0 : evalLevel val u ≤ 5 := Nat.le_trans (Nat.le_succ _) hu1
  unfold IndInstLevelsOk
  refine And.intro (fun l hl => by cases hl with | head => exact hu0 | tail _ h => cases h)
    (And.intro hu1 (And.intro ⟨hu, trivial⟩ (And.intro trivial ?_)))
  intro c hc f hf
  cases hc with
  | head => cases hf
  | tail _ hc =>
    cases hc with
    | head => cases hf with | head => exact hu1 | tail _ hf => cases hf with | head => exact trivial | tail _ h => cases h
    | tail _ h => cases h

/-- All 15/15 flagship `wenCoreDescEnv` inductives satisfy `PureLiEnvWf 5 wenCoreDescEnv emptyDSig`. -/
theorem wenCorePureLiEnvWf : PureLiEnvWf 5 wenCoreDescEnv emptyDSig where
  envWf := wenCoreDescEnvWf
  envTypesWf := wenCoreDescEnvTypesWf
  envWallLi := wenCoreDescEnvWallLi emptyDSig
  noRecRef := fun tag d hd => by
    match tag with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => cases Option.some.inj hd; rfl
    | _ + 15 => cases hd
  indConstDeps := fun tag d hd cid hm => by
    match tag with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => cases Option.some.inj hd; exact Bool.noConfusion hm
    | _ + 15 => cases hd
  indTypedVal := fun tag d hd val hok => by
    match tag with
    | 0 => cases Option.some.inj hd; exact ⟨trivial, trivial, fun _ hc => nomatch hc⟩
    | 1 =>
      cases Option.some.inj hd
      refine ⟨trivial, trivial, fun c hc => ?_⟩
      cases hc with | head => exact ⟨trivial, trivial⟩ | tail _ h => cases h
    | 2 =>
      cases Option.some.inj hd
      have h0 : evalLevel val (.succ (.param 0)) ≤ 5 := hok.2.1.1
      refine ⟨⟨.sort (.param 0) h0, .var rfl, trivial⟩, ⟨.var rfl, trivial⟩, fun c hc => ?_⟩
      cases hc with | head => exact ⟨trivial, .var rfl, trivial⟩ | tail _ h => cases h
    | 3 =>
      cases Option.some.inj hd
      refine ⟨trivial, trivial, fun c hc => ?_⟩
      cases hc with | head => exact ⟨trivial, trivial⟩ | tail _ hc => cases hc with | head => exact ⟨trivial, trivial⟩ | tail _ h => cases h
    | 4 =>
      cases Option.some.inj hd
      refine ⟨trivial, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨trivial, trivial⟩
      | tail _ hc => cases hc with | head => exact ⟨⟨trivial, trivial, trivial⟩, trivial⟩ | tail _ h => cases h
    | 5 =>
      cases Option.some.inj hd
      have h15 : evalLevel val (.succ .zero) ≤ 5 := show 1 ≤ 5 by omega
      refine ⟨⟨.sort .zero h15, .sort .zero h15, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with | head => exact ⟨⟨.var rfl, .var rfl, trivial⟩, trivial⟩ | tail _ h => cases h
    | 6 =>
      cases Option.some.inj hd
      have h15 : evalLevel val (.succ .zero) ≤ 5 := show 1 ≤ 5 by omega
      refine ⟨⟨.sort .zero h15, .sort .zero h15, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨⟨.var rfl, trivial⟩, trivial⟩
      | tail _ hc => cases hc with | head => exact ⟨⟨.var rfl, trivial⟩, trivial⟩ | tail _ h => cases h
    | 7 =>
      cases Option.some.inj hd
      have hu2 : evalLevel val (.succ (.succ (.param 0))) ≤ 5 := hok.2.1.1
      have hv2 : evalLevel val (.succ (.succ (.param 1))) ≤ 5 := hok.2.1.2.1
      refine ⟨⟨.sort (.succ (.param 0)) hu2, .sort (.succ (.param 1)) hv2, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with | head => exact ⟨⟨.var rfl, .var rfl, trivial⟩, trivial⟩ | tail _ h => cases h
    | 8 =>
      cases Option.some.inj hd
      have hu2 : evalLevel val (.succ (.succ (.param 0))) ≤ 5 := hok.2.1.1
      have hv2 : evalLevel val (.succ (.succ (.param 1))) ≤ 5 := hok.2.1.2.1
      refine ⟨⟨.sort (.succ (.param 0)) hu2, .sort (.succ (.param 1)) hv2, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨⟨.var rfl, trivial⟩, trivial⟩
      | tail _ hc => cases hc with | head => exact ⟨⟨.var rfl, trivial⟩, trivial⟩ | tail _ h => cases h
    | 9 =>
      cases Option.some.inj hd
      have h0 : evalLevel val (.succ (.param 0)) ≤ 5 := hok.2.1.1
      have h0' : evalLevel val (.param 0) ≤ 5 := Nat.le_trans (Nat.le_succ _) h0
      have h15 : evalLevel val (.succ .zero) ≤ 5 := show 1 ≤ 5 by omega
      refine ⟨⟨.sort (.param 0) h0, .pi (.var rfl) (.sort .zero h15) h0' h15, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨⟨.var rfl, .app (A := .var 2) (B := .sort .zero) (.var rfl) (.var rfl), trivial⟩, trivial⟩
      | tail _ h => cases h
    | 10 =>
      cases Option.some.inj hd
      have hu2 : evalLevel val (.succ (.succ (.param 0))) ≤ 5 := hok.2.1.1
      have hu1 : evalLevel val (.succ (.param 0)) ≤ 5 := Nat.le_trans (Nat.le_succ _) hu2
      have hIm : evalLevel val (.imax (.succ (.param 0)) (.succ (.succ (.param 1)))) ≤ 5 := hok.2.1.2.1
      have hv2 : evalLevel val (.succ (.succ (.param 1))) ≤ 5 := by
        change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (val 0 + 1) (val 1 + 2) ≤ 5 at hIm
        rw [imaxNatBridge] at hIm; unfold AczelUniverse.imaxNat at hIm
        exact Nat.le_trans (Nat.le_max_right _ _) hIm
      refine ⟨⟨.sort (.succ (.param 0)) hu2, .pi (.var rfl) (.sort (.succ (.param 1)) hv2) hu1 hv2, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨⟨.var rfl, .app (A := .var 2) (B := .sort (.succ (.param 1))) (.var rfl) (.var rfl), trivial⟩, trivial⟩
      | tail _ h => cases h
    | 11 =>
      cases Option.some.inj hd
      have hu2 : evalLevel val (.succ (.succ (.param 0))) ≤ 5 := hok.2.1.1
      refine ⟨⟨.sort (.succ (.param 0)) hu2, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨trivial, trivial⟩
      | tail _ hc => cases hc with | head => exact ⟨⟨.var rfl, trivial, trivial, trivial⟩, trivial⟩ | tail _ h => cases h
    | 12 =>
      cases Option.some.inj hd
      have hu2 : evalLevel val (.succ (.succ (.param 0))) ≤ 5 := hok.2.1.1
      have hu1 : evalLevel val (.succ (.param 0)) ≤ 5 := Nat.le_trans (Nat.le_succ _) hu2
      have h15 : evalLevel val (.succ .zero) ≤ 5 := show 1 ≤ 5 by omega
      have hIm1 : evalLevel val (.imax (.succ (.param 0)) (.succ .zero)) ≤ 5 := by
        change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (val 0 + 1) 1 ≤ 5
        rw [imaxNatBridge]; unfold AczelUniverse.imaxNat; exact Nat.max_le.mpr ⟨hu1, by omega⟩
      refine ⟨⟨.sort (.succ (.param 0)) hu2,
          .pi (.var rfl) (.pi (.var rfl) (.sort .zero h15) hu1 h15) hu1 hIm1,
          .var rfl, trivial⟩, ⟨.var rfl, trivial⟩, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨trivial, .var rfl, trivial⟩
      | tail _ hc =>
        cases hc with
        | head =>
          exact ⟨⟨.var rfl, .var rfl, trivial, ⟨.var rfl, trivial⟩,
            wenBinRelAppV (V := .var 5) (.var rfl) (.var rfl) (.var rfl), trivial⟩, .var rfl, trivial⟩
        | tail _ h => cases h
    | 13 =>
      cases Option.some.inj hd
      have hu2 : evalLevel val (.succ (.succ (.param 0))) ≤ 5 := hok.2.1.1
      have hu1 : evalLevel val (.succ (.param 0)) ≤ 5 := Nat.le_trans (Nat.le_succ _) hu2
      have hv2 : evalLevel val (.succ (.succ (.param 1))) ≤ 5 := hok.2.1.2.1
      have hv1 : evalLevel val (.succ (.param 1)) ≤ 5 := Nat.le_trans (Nat.le_succ _) hv2
      have h15 : evalLevel val (.succ .zero) ≤ 5 := show 1 ≤ 5 by omega
      have hIm1 : evalLevel val (.imax (.succ (.param 0)) (.succ .zero)) ≤ 5 := by
        change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (val 0 + 1) 1 ≤ 5
        rw [imaxNatBridge]; unfold AczelUniverse.imaxNat; exact Nat.max_le.mpr ⟨hu1, by omega⟩
      have hIm2 : evalLevel val (.imax (.succ (.param 1)) (.imax (.succ (.param 0)) (.succ .zero))) ≤ 5 := by
        change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (val 1 + 1) (Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (val 0 + 1) 1) ≤ 5
        rw [imaxNatBridge]; unfold AczelUniverse.imaxNat
        split
        · exact Nat.zero_le 5
        · exact Nat.max_le.mpr ⟨hv1, hIm1⟩
      have hListBelow : envBelow tagLTrace wenCoreDescEnv tagList = some descList := rfl
      have hListOk : IndInstLevelsOk val 5 descList [.param 1] := indInstLevelsOkList hv2
      have hListAppV : ∀ {Γ : List DCtxEntry} {A : DTm},
          DHasTypeVal val 5 (envBelow tagLTrace wenCoreDescEnv) (sigAtTag emptyDSig tagLTrace) WallMask.li Γ A (.sort (.succ (.param 1))) →
          DHasTypeVal val 5 (envBelow tagLTrace wenCoreDescEnv) (sigAtTag emptyDSig tagLTrace) WallMask.li Γ
            (.app (.ind tagList [.param 1]) A) (.sort (.succ (.param 1))) :=
        fun hA => .app (.ind tagList [.param 1] descList hListBelow rfl hListOk) hA
      have hListConsV : ∀ {Γ : List DCtxEntry} {A x xs : DTm},
          DHasTypeVal val 5 (envBelow tagLTrace wenCoreDescEnv) (sigAtTag emptyDSig tagLTrace) WallMask.li Γ A (.sort (.succ (.param 1))) →
          DHasTypeVal val 5 (envBelow tagLTrace wenCoreDescEnv) (sigAtTag emptyDSig tagLTrace) WallMask.li Γ x A →
          DHasTypeVal val 5 (envBelow tagLTrace wenCoreDescEnv) (sigAtTag emptyDSig tagLTrace) WallMask.li Γ xs (.app (.ind tagList [.param 1]) A) →
          DHasTypeVal val 5 (envBelow tagLTrace wenCoreDescEnv) (sigAtTag emptyDSig tagLTrace) WallMask.li Γ
            (appList (.ctor tagList 1 [.param 1]) [A, x, xs]) (.app (.ind tagList [.param 1]) A) := by
        intro Γ A x xs hA hx hxs
        have h0 : DHasTypeVal val 5 (envBelow tagLTrace wenCoreDescEnv) (sigAtTag emptyDSig tagLTrace) WallMask.li Γ (.ctor tagList 1 [.param 1])
            (.pi (.sort (.succ (.param 1))) (.pi (.var 0) (.pi (.app (.ind tagList [.param 1]) (.var 1)) (.app (.ind tagList [.param 1]) (.var 2))))) :=
          .ctor tagList 1 [.param 1] descList _ hListBelow rfl rfl hListOk
        have h1 := DHasTypeVal.app h0 hA
        change DHasTypeVal val 5 _ _ WallMask.li Γ (.app (.ctor tagList 1 [.param 1]) A)
          (.pi A (.pi (.app (.ind tagList [.param 1]) (shift 1 0 A)) (.app (.ind tagList [.param 1]) (shift 1 0 (shift 1 0 A))))) at h1
        rw [shift1Twice] at h1
        have h2 := DHasTypeVal.app h1 hx
        change DHasTypeVal val 5 _ _ WallMask.li Γ (appList (.ctor tagList 1 [.param 1]) [A, x])
          (.pi (.app (.ind tagList [.param 1]) (substAt 0 x (shift 1 0 A)))
            (.app (.ind tagList [.param 1]) (substAt 1 (shift 1 0 x) (shift 2 0 A)))) at h2
        rw [substShift 0 x A, substShiftZero 1 x A] at h2
        have h3 := DHasTypeVal.app h2 hxs
        change DHasTypeVal val 5 _ _ WallMask.li Γ (appList (.ctor tagList 1 [.param 1]) [A, x, xs])
          (.app (.ind tagList [.param 1]) (substAt 0 xs (shift 1 0 A))) at h3
        rw [substShift 0 xs A] at h3; exact h3
      refine ⟨⟨.sort (.succ (.param 0)) hu2, .sort (.succ (.param 1)) hv2,
          .pi (.var rfl) (.pi (.var rfl) (.pi (.var rfl) (.sort .zero h15) hu1 h15) hv1 hIm1) hu1 hIm2, trivial⟩,
        ⟨.var rfl, hListAppV (.var rfl), .var rfl, trivial⟩, fun c hc => ?_⟩
      cases hc with
      | head =>
        exact ⟨⟨.var rfl, trivial⟩,
          ⟨.var rfl, .app (.ctor tagList 0 [.param 1] descList _ hListBelow rfl rfl hListOk) (.var rfl), .var rfl, trivial⟩⟩
      | tail _ hc =>
        cases hc with
        | head =>
          exact ⟨⟨.var rfl, .var rfl, .var rfl, .var rfl, hListAppV (.var rfl),
              wenTriRelAppV (S := .var 7) (A := .var 6) (.var rfl) (.var rfl) (.var rfl) (.var rfl),
              trivial, ⟨.var rfl, .var rfl, .var rfl, trivial⟩, trivial⟩,
            ⟨.var rfl, hListConsV (.var rfl) (.var rfl) (.var rfl), .var rfl, trivial⟩⟩
        | tail _ h => cases h
    | 14 =>
      cases Option.some.inj hd
      have hu2 : evalLevel val (.succ (.succ (.param 0))) ≤ 5 := hok.2.1.1
      have hu1 : evalLevel val (.succ (.param 0)) ≤ 5 := Nat.le_trans (Nat.le_succ _) hu2
      have h15 : evalLevel val (.succ .zero) ≤ 5 := show 1 ≤ 5 by omega
      have h05 : evalLevel val .zero ≤ 5 := Nat.zero_le 5
      have hImUU : evalLevel val (.imax (.succ (.param 0)) (.succ (.param 0))) ≤ 5 := by
        change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (val 0 + 1) (val 0 + 1) ≤ 5
        rw [imaxNatBridge]; unfold AczelUniverse.imaxNat; exact Nat.max_le.mpr ⟨hu1, hu1⟩
      have hImU1 : evalLevel val (.imax (.succ (.param 0)) (.succ .zero)) ≤ 5 := by
        change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (val 0 + 1) 1 ≤ 5
        rw [imaxNatBridge]; unfold AczelUniverse.imaxNat; exact Nat.max_le.mpr ⟨hu1, by omega⟩
      have hEqBelow : envBelow tagOrderedScale wenCoreDescEnv tagEq = some descEq := rfl
      have hConvZero : ∀ {Γ : List DCtxEntry} {t : DTm} {l : XingLevel},
          DHasTypeVal val 5 (envBelow tagOrderedScale wenCoreDescEnv) (sigAtTag emptyDSig tagOrderedScale) WallMask.li Γ t (.sort (.imax l .zero)) →
          DHasTypeVal val 5 (envBelow tagOrderedScale wenCoreDescEnv) (sigAtTag emptyDSig tagOrderedScale) WallMask.li Γ t (.sort .zero) :=
        fun h => .conv h (.sort .zero h15) (.symm (.sortLvl (fun _ => rfl) h15))
      refine ⟨⟨.sort (.succ (.param 0)) hu2, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with
      | head =>
        refine ⟨⟨.var rfl,
          .pi (.var rfl) (.pi (.var rfl) (.var rfl) hu1 hu1) hu1 hImUU,
          .pi (.var rfl) (.pi (.var rfl) (.sort .zero h15) hu1 h15) hu1 hImU1,
          .var rfl,
          .pi (.var rfl) (wenBinRelAppV (V := .var 5) (.var rfl) (.var rfl) (.var rfl)) hu1 h05,
          hConvZero (.pi (.var rfl) (hConvZero (.pi (.var rfl) (hConvZero (.pi (.var rfl)
            (hConvZero (.pi (wenBinRelAppV (V := .var 8) (.var rfl) (.var rfl) (.var rfl))
              (hConvZero (.pi (wenBinRelAppV (V := .var 9) (.var rfl) (.var rfl) (.var rfl))
                (wenBinRelAppV (V := .var 10) (.var rfl) (.var rfl) (.var rfl)) h05 h05)) h05 h05)) hu1 h05)) hu1 h05)) hu1 h05),
          hConvZero (.pi (.var (k := 6) rfl) (dValEqAppTyped hEqBelow hu2 (.var (k := 7) rfl) (wenBinOpAppV (V := .var 7) (.var (k := 5) rfl) (.var (k := 6) rfl) (.var (k := 0) rfl)) (.var (k := 0) rfl)) hu1 h05),
          hConvZero (.pi (.var (k := 7) rfl) (dValEqAppTyped hEqBelow hu2 (.var (k := 8) rfl) (wenBinOpAppV (V := .var 8) (.var (k := 6) rfl) (.var (k := 0) rfl) (.var (k := 7) rfl)) (.var (k := 0) rfl)) hu1 h05),
          hConvZero (.pi (.var (k := 8) rfl) (hConvZero (.pi (.var (k := 9) rfl) (hConvZero (.pi (.var (k := 10) rfl) (hConvZero (.pi (.var (k := 11) rfl)
            (hConvZero (.pi (wenBinRelAppV (V := .var 12) (.var (k := 9) rfl) (.var (k := 3) rfl) (.var (k := 2) rfl))
              (hConvZero (.pi (wenBinRelAppV (V := .var 13) (.var (k := 10) rfl) (.var (k := 2) rfl) (.var (k := 1) rfl))
                (wenBinRelAppV (V := .var 14) (.var (k := 11) rfl)
                  (wenBinOpAppV (V := .var 14) (.var (k := 12) rfl) (.var (k := 5) rfl) (.var (k := 3) rfl))
                  (wenBinOpAppV (V := .var 14) (.var (k := 12) rfl) (.var (k := 4) rfl) (.var (k := 2) rfl))) h05 h05)) h05 h05)) hu1 h05)) hu1 h05)) hu1 h05)) hu1 h05),
          trivial⟩, trivial⟩
      | tail _ h => cases h
    | _ + 15 => cases hd

/-- `emptyDSig` trivially satisfies `PureLiSigWf 5 wenCoreDescEnv emptyDSig`. -/
theorem wenCoreEmptyPureLiSigWf : PureLiSigWf 5 wenCoreDescEnv emptyDSig where
  sigWf := emptyDSigWf wenCoreDescEnv
  sigDefsWf := emptyDSigDefsWf wenCoreDescEnv
  wallLi := fun _ => rfl
  declTyped := ⟨fun id => id,
    (fun _ _ h => by cases h with | inl h1 => cases h1 | inr h2 => cases h2),
    (fun _ _ _ _ _ hty => by cases hty)⟩

private theorem imaxNatLeOfLe {a b m : Nat} (ha : a ≤ m) (hb : b ≤ m) :
    Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat a b ≤ m := by
  rw [imaxNatBridge]; unfold AczelUniverse.imaxNat
  split
  · exact Nat.zero_le m
  · exact Nat.max_le.mpr ⟨ha, hb⟩

private theorem natMaxLeOfLe {a b m : Nat} (ha : a ≤ m) (hb : b ≤ m) : natMax a b ≤ m := by
  rw [natMaxEqMax]; exact Nat.max_le.mpr ⟨ha, hb⟩

private theorem natBleZeroLe {l : XingLevel} {a b : Nat} (h : evalLevelZero l ≤ a) (hab : a ≤ b) :
    natBle (evalLevelZero l) b = true :=
  natBleOfLe (Nat.le_trans h hab)

private theorem natBleSuccZeroLe {l : XingLevel} {a b : Nat} (h : evalLevelZero l ≤ a) (hab : a + 1 ≤ b) :
    natBle (evalLevelZero (.succ l)) b = true :=
  natBleOfLe (Nat.le_trans (Nat.succ_le_succ h) hab)

/-- **All 15/15 flagship `wenCoreDescEnv` inductives satisfy `SmallEnvSig2` (`SmallEnvSig 2 5`)!**
    This lifts the previous `SmallEnvSig1` exclusion of `List`, `Prod`, `Sum`, `Sigma`, `Trace`,
    `LTrace`, and `OrderedScale`. -/
theorem wenCoreSmallEnvSig2 : SmallEnvSig2 wenCoreDescEnv emptyDSig := by
  have hInd2 : ∀ tag d lvls, wenCoreDescEnv tag = some d → lvls.length = d.univParams →
      levelsLeZeroBool 3 lvls = true → IndInstLevelsOk (fun _ => 0) 5 d lvls := by
    intro tag d lvls hd hlen hlvls
    match tag with
    | 0 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      exact And.intro (fun _ h => nomatch h) (And.intro (Nat.zero_le 5) (And.intro trivial (And.intro trivial (fun _ hc => nomatch hc))))
    | 1 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      exact And.intro (fun _ h => nomatch h) (And.intro (Nat.zero_le 5) (And.intro trivial (And.intro trivial
        (fun c hc f hf => by cases hc with | head => cases hf | tail _ h => cases h))))
    | 2 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hu3 : evalLevel (fun _ => 0) u ≤ 3 := natBleTrue (boolAndTrue hlvls).1
      exact indInstLevelsOkEq (show evalLevel (fun _ => 0) u + 1 ≤ 5 by omega)
    | 3 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      exact And.intro (fun _ h => nomatch h) (And.intro (show 1 ≤ 5 by omega) (And.intro trivial (And.intro trivial
        (fun c hc f hf => by cases hc with | head => cases hf | tail _ hc => cases hc with | head => cases hf | tail _ h => cases h))))
    | 4 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      exact And.intro (fun _ h => nomatch h) (And.intro (show 1 ≤ 5 by omega) (And.intro trivial (And.intro trivial
        (fun c hc f hf => by
          cases hc with
          | head => cases hf
          | tail _ hc => cases hc with
            | head => cases hf with | head => trivial | tail _ h => cases h
            | tail _ h => cases h))))
    | 5 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      exact And.intro (fun _ h => nomatch h) (And.intro (Nat.zero_le 5) (And.intro ⟨show 1 ≤ 5 by omega, show 1 ≤ 5 by omega, trivial⟩ (And.intro trivial
        (fun c hc f hf => by
          cases hc with
          | head => cases hf with | head => exact Nat.zero_le 5 | tail _ hf => cases hf with | head => exact Nat.zero_le 5 | tail _ h => cases h
          | tail _ h => cases h))))
    | 6 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      exact And.intro (fun _ h => nomatch h) (And.intro (Nat.zero_le 5) (And.intro ⟨show 1 ≤ 5 by omega, show 1 ≤ 5 by omega, trivial⟩ (And.intro trivial
        (fun c hc f hf => by
          cases hc with
          | head => cases hf with | head => exact Nat.zero_le 5 | tail _ h => cases h
          | tail _ hc => cases hc with
            | head => cases hf with | head => exact Nat.zero_le 5 | tail _ h => cases h
            | tail _ h => cases h))))
    | 7 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have ⟨hu, hr⟩ := boolAndTrue hlvls
      have hu3 : evalLevel (fun _ => 0) u ≤ 3 := natBleTrue hu
      have hv3 : evalLevel (fun _ => 0) v ≤ 3 := natBleTrue (boolAndTrue hr).1
      refine And.intro (fun l hl => by cases hl with | head => omega | tail _ hl => cases hl with | head => omega | tail _ h => cases h)
        (And.intro (Nat.succ_le_succ (natMaxLeOfLe (show evalLevel (fun _ => 0) u ≤ 4 by omega) (show evalLevel (fun _ => 0) v ≤ 4 by omega)))
          (And.intro ⟨by change evalLevel (fun _ => 0) u + 2 ≤ 5; omega, by change evalLevel (fun _ => 0) v + 2 ≤ 5; omega, trivial⟩
            (And.intro trivial ?_)))
      intro c hc f hf
      cases hc with
      | head => cases hf with | head => change evalLevel (fun _ => 0) u + 1 ≤ 5; omega | tail _ hf => cases hf with | head => change evalLevel (fun _ => 0) v + 1 ≤ 5; omega | tail _ h => cases h
      | tail _ h => cases h
    | 8 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have ⟨hu, hr⟩ := boolAndTrue hlvls
      have hu3 : evalLevel (fun _ => 0) u ≤ 3 := natBleTrue hu
      have hv3 : evalLevel (fun _ => 0) v ≤ 3 := natBleTrue (boolAndTrue hr).1
      refine And.intro (fun l hl => by cases hl with | head => omega | tail _ hl => cases hl with | head => omega | tail _ h => cases h)
        (And.intro (Nat.succ_le_succ (natMaxLeOfLe (show evalLevel (fun _ => 0) u ≤ 4 by omega) (show evalLevel (fun _ => 0) v ≤ 4 by omega)))
          (And.intro ⟨by change evalLevel (fun _ => 0) u + 2 ≤ 5; omega, by change evalLevel (fun _ => 0) v + 2 ≤ 5; omega, trivial⟩
            (And.intro trivial ?_)))
      intro c hc f hf
      cases hc with
      | head => cases hf with | head => change evalLevel (fun _ => 0) u + 1 ≤ 5; omega | tail _ h => cases h
      | tail _ hc => cases hc with
        | head => cases hf with | head => change evalLevel (fun _ => 0) v + 1 ≤ 5; omega | tail _ h => cases h
        | tail _ h => cases h
    | 9 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hu3 : evalLevel (fun _ => 0) u ≤ 3 := natBleTrue (boolAndTrue hlvls).1
      refine And.intro (fun l hl => by cases hl with | head => omega | tail _ h => cases h)
        (And.intro (Nat.zero_le 5)
          (And.intro ⟨by change evalLevel (fun _ => 0) u + 1 ≤ 5; omega, imaxNatLeOfLe (show evalLevel (fun _ => 0) u ≤ 5 by omega) (show 1 ≤ 5 by omega), trivial⟩
            (And.intro trivial ?_)))
      intro c hc f hf
      cases hc with
      | head => cases hf with | head => exact Nat.le_trans hu3 (by omega) | tail _ hf => cases hf with | head => exact Nat.zero_le 5 | tail _ h => cases h
      | tail _ h => cases h
    | 10 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have ⟨hu, hr⟩ := boolAndTrue hlvls
      have hu3 : evalLevel (fun _ => 0) u ≤ 3 := natBleTrue hu
      have hv3 : evalLevel (fun _ => 0) v ≤ 3 := natBleTrue (boolAndTrue hr).1
      refine And.intro (fun l hl => by cases hl with | head => omega | tail _ hl => cases hl with | head => omega | tail _ h => cases h)
        (And.intro (Nat.succ_le_succ (natMaxLeOfLe (show evalLevel (fun _ => 0) u ≤ 4 by omega) (show evalLevel (fun _ => 0) v ≤ 4 by omega)))
          (And.intro ⟨by change evalLevel (fun _ => 0) u + 2 ≤ 5; omega, imaxNatLeOfLe (show evalLevel (fun _ => 0) u + 1 ≤ 5 by omega) (show evalLevel (fun _ => 0) v + 2 ≤ 5 by omega), trivial⟩
            (And.intro trivial ?_)))
      intro c hc f hf
      cases hc with
      | head => cases hf with | head => change evalLevel (fun _ => 0) u + 1 ≤ 5; omega | tail _ hf => cases hf with | head => change evalLevel (fun _ => 0) v + 1 ≤ 5; omega | tail _ h => cases h
      | tail _ h => cases h
    | 11 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hu3 : evalLevel (fun _ => 0) u ≤ 3 := natBleTrue (boolAndTrue hlvls).1
      exact indInstLevelsOkList (show evalLevel (fun _ => 0) u + 2 ≤ 5 by omega)
    | 12 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hu3 : evalLevel (fun _ => 0) u ≤ 3 := natBleTrue (boolAndTrue hlvls).1
      refine And.intro (fun l hl => by cases hl with | head => omega | tail _ h => cases h)
        (And.intro (Nat.zero_le 5)
          (And.intro ⟨by change evalLevel (fun _ => 0) u + 2 ≤ 5; omega,
              imaxNatLeOfLe (show evalLevel (fun _ => 0) u + 1 ≤ 5 by omega) (imaxNatLeOfLe (show evalLevel (fun _ => 0) u + 1 ≤ 5 by omega) (show 1 ≤ 5 by omega)),
              by change evalLevel (fun _ => 0) u + 1 ≤ 5; omega, trivial⟩
            (And.intro ⟨by change evalLevel (fun _ => 0) u + 1 ≤ 5; omega, trivial⟩ ?_)))
      intro c hc f hf
      cases hc with
      | head => cases hf
      | tail _ hc =>
        cases hc with
        | head =>
          cases hf with
          | head => change evalLevel (fun _ => 0) u + 1 ≤ 5; omega
          | tail _ hf => cases hf with
            | head => change evalLevel (fun _ => 0) u + 1 ≤ 5; omega
            | tail _ hf => cases hf with
              | head => exact trivial
              | tail _ hf => cases hf with | head => exact Nat.zero_le 5 | tail _ h => cases h
        | tail _ h => cases h
    | 13 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have ⟨hu, hr⟩ := boolAndTrue hlvls
      have hu3 : evalLevel (fun _ => 0) u ≤ 3 := natBleTrue hu
      have hv3 : evalLevel (fun _ => 0) v ≤ 3 := natBleTrue (boolAndTrue hr).1
      refine And.intro (fun l hl => by cases hl with | head => omega | tail _ hl => cases hl with | head => omega | tail _ h => cases h)
        (And.intro (Nat.zero_le 5)
          (And.intro ⟨by change evalLevel (fun _ => 0) u + 2 ≤ 5; omega,
              by change evalLevel (fun _ => 0) v + 2 ≤ 5; omega,
              imaxNatLeOfLe (show evalLevel (fun _ => 0) u + 1 ≤ 5 by omega) (imaxNatLeOfLe (show evalLevel (fun _ => 0) v + 1 ≤ 5 by omega) (imaxNatLeOfLe (show evalLevel (fun _ => 0) u + 1 ≤ 5 by omega) (show 1 ≤ 5 by omega))), trivial⟩
            (And.intro ⟨by change evalLevel (fun _ => 0) u + 1 ≤ 5; omega,
              by change evalLevel (fun _ => 0) v + 1 ≤ 5; omega,
              by change evalLevel (fun _ => 0) u + 1 ≤ 5; omega, trivial⟩ ?_)))
      intro c hc f hf
      cases hc with
      | head => cases hf with | head => change evalLevel (fun _ => 0) u + 1 ≤ 5; omega | tail _ h => cases h
      | tail _ hc =>
        cases hc with
        | head =>
          cases hf with | head => change evalLevel (fun _ => 0) u + 1 ≤ 5; omega | tail _ hf =>
          cases hf with | head => change evalLevel (fun _ => 0) u + 1 ≤ 5; omega | tail _ hf =>
          cases hf with | head => change evalLevel (fun _ => 0) u + 1 ≤ 5; omega | tail _ hf =>
          cases hf with | head => change evalLevel (fun _ => 0) v + 1 ≤ 5; omega | tail _ hf =>
          cases hf with | head => change evalLevel (fun _ => 0) v + 1 ≤ 5; omega | tail _ hf =>
          cases hf with | head => exact Nat.zero_le 5 | tail _ hf =>
          cases hf with | head => exact trivial | tail _ h => cases h
        | tail _ h => cases h
    | 14 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hu3 : evalLevel (fun _ => 0) u ≤ 3 := natBleTrue (boolAndTrue hlvls).1
      refine And.intro (fun l hl => by cases hl with | head => omega | tail _ h => cases h)
        (And.intro (by change evalLevel (fun _ => 0) u + 1 ≤ 5; omega)
          (And.intro ⟨by change evalLevel (fun _ => 0) u + 2 ≤ 5; omega, trivial⟩ (And.intro trivial ?_)))
      intro c hc f hf
      cases hc with
      | tail _ h => cases h
      | head =>
        cases hf with | head => change evalLevel (fun _ => 0) u + 1 ≤ 5; omega | tail _ hf =>
        cases hf with | head => exact imaxNatLeOfLe (show evalLevel (fun _ => 0) u + 1 ≤ 5 by omega) (imaxNatLeOfLe (show evalLevel (fun _ => 0) u + 1 ≤ 5 by omega) (show evalLevel (fun _ => 0) u + 1 ≤ 5 by omega)) | tail _ hf =>
        cases hf with | head => exact imaxNatLeOfLe (show evalLevel (fun _ => 0) u + 1 ≤ 5 by omega) (imaxNatLeOfLe (show evalLevel (fun _ => 0) u + 1 ≤ 5 by omega) (show 1 ≤ 5 by omega)) | tail _ hf =>
        cases hf with | head => change evalLevel (fun _ => 0) u + 1 ≤ 5; omega | tail _ hf =>
        cases hf with | head => exact imaxNatLeOfLe (show evalLevel (fun _ => 0) u + 1 ≤ 5 by omega) (show 0 ≤ 5 by omega) | tail _ hf =>
        cases hf with | head => exact Nat.zero_le 5 | tail _ hf =>
        cases hf with | head => exact Nat.zero_le 5 | tail _ hf =>
        cases hf with | head => exact Nat.zero_le 5 | tail _ hf =>
        cases hf with | head => exact Nat.zero_le 5 | tail _ h => cases h
    | _ + 15 => cases hd
  refine {
    indInst := fun tag d lvls hd hlen hlvls => ⟨hInd2 tag d lvls hd hlen hlvls, ?_⟩
    ctorInst := fun tag d lvls hd hlen hlvls =>
      ⟨hInd2 tag d lvls hd hlen (levelsLeZeroBoolMono (by omega) hlvls), ?_⟩
    recInst := fun tag d recLvls hd hlen hlvls => ?_
    constInst := fun _ ls hlen _ => by
      cases ls with
      | cons _ _ => cases hlen
      | nil =>
        exact ⟨And.intro (fun _ h => nomatch h) (And.intro (fun _ h => by cases h) (fun _ h => by cases h)),
          (fun _ h => by cases h), (fun _ h => by cases h)⟩
  }
  · -- indInst: tyLvlsOk 2 (indArity d lvls) = true
    match tag with
    | 0 | 1 | 3 | 4 | 5 | 6 => cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil => rfl
    | 2 | 9 | 11 | 12 | 14 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hu3 : evalLevelZero u ≤ 3 := natBleTrue (boolAndTrue hlvls).1
      simp only [indArity, descEq, descExists, descList, descTrace, descOrderedScale,
        mkPis, instUnivList, instUnivTm, instLevel, levelAt, List.map, List.cons_append, List.nil_append,
        tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
        natBleZeroLe hu3 (by omega : 3 ≤ 2 + 2), natBleSuccZeroLe hu3 (by omega : 3 + 1 ≤ 2 + 2),
        Bool.and_true, Bool.true_and]
      try rfl
    | 7 | 8 | 10 | 13 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have ⟨hu, hr⟩ := boolAndTrue hlvls
      have hu3 : evalLevelZero u ≤ 3 := natBleTrue hu
      have hv3 : evalLevelZero v ≤ 3 := natBleTrue (boolAndTrue hr).1
      have hMax4 : natBle (evalLevelZero (.succ (.max u v))) (2 + 2) = true :=
        natBleOfLe (Nat.succ_le_succ (natMaxLeOfLe hu3 hv3))
      simp only [indArity, descProd, descSum, descSigma, descLTrace,
        mkPis, instUnivList, instUnivTm, instLevel, levelAt, List.map, List.cons_append, List.nil_append,
        tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
        natBleSuccZeroLe hu3 (by omega : 3 + 1 ≤ 2 + 2), natBleSuccZeroLe hv3 (by omega : 3 + 1 ≤ 2 + 2),
        natBleZeroLe hv3 (by omega : 3 ≤ 2 + 1), hMax4, Bool.and_true, Bool.true_and]
      try rfl
    | _ + 15 => cases hd
  · -- ctorInst
    intro c hc
    match tag with
    | 0 => cases Option.some.inj hd; cases hc
    | 1 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      cases hc with | head => exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ hf => nomatch hf)⟩ | tail _ h => cases h
    | 3 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      cases hc with
      | head => exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ hf => nomatch hf)⟩
      | tail _ hc => cases hc with | head => exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ hf => nomatch hf)⟩ | tail _ h => cases h
    | 4 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      cases hc with
      | head => exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ hf => nomatch hf)⟩
      | tail _ hc =>
        cases hc with
        | head => exact ⟨rfl, (fun _ h => nomatch h), fun _ _ hf => by cases hf with | head => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩ | tail _ h => cases h⟩
        | tail _ h => cases h
    | 5 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      cases hc with
      | head => exact ⟨rfl, (fun _ h => nomatch h), fun _ _ hf => by cases hf with | tail _ hf => cases hf with | tail _ h => cases h⟩
      | tail _ h => cases h
    | 6 =>
      cases Option.some.inj hd; cases lvls with | cons _ _ => cases hlen | nil =>
      cases hc with
      | head => exact ⟨rfl, (fun _ h => nomatch h), fun _ _ hf => by cases hf with | tail _ h => cases h⟩
      | tail _ hc => cases hc with | head => exact ⟨rfl, (fun _ h => nomatch h), fun _ _ hf => by cases hf with | tail _ h => cases h⟩ | tail _ h => cases h
    | 2 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue (boolAndTrue hlvls).1
      cases hc with
      | tail _ h => cases h
      | head =>
        refine ⟨?_, (fun _ ht => by cases ht with | head => rfl | tail _ h => cases h), (fun _ _ hf => nomatch hf)⟩
        simp only [ctorType, descEq, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
          instLevel, levelAt, appList, paramVars, List.map, List.cons_append, List.nil_append, List.length,
          tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
          natBleZeroLe hu2 (by omega : 2 ≤ 2 + 2), natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), Bool.and_true, Bool.true_and]
        try rfl
    | 7 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have ⟨hu, hr⟩ := boolAndTrue hlvls
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue hu
      have hv2 : evalLevelZero v ≤ 2 := natBleTrue (boolAndTrue hr).1
      cases hc with
      | tail _ h => cases h
      | head =>
        refine ⟨?_, (fun _ h => nomatch h), fun _ _ hf => by cases hf with | tail _ hf => cases hf with | tail _ h => cases h⟩
        simp only [ctorType, descProd, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
          instLevel, levelAt, appList, paramVars, List.map, List.cons_append, List.nil_append, List.length,
          tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
          natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleSuccZeroLe hv2 (by omega : 2 + 1 ≤ 2 + 2),
          natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), natBleZeroLe hv2 (by omega : 2 ≤ 2 + 1), Bool.and_true, Bool.true_and]
        try rfl
    | 8 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have ⟨hu, hr⟩ := boolAndTrue hlvls
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue hu
      have hv2 : evalLevelZero v ≤ 2 := natBleTrue (boolAndTrue hr).1
      cases hc with
      | head =>
        refine ⟨?_, (fun _ h => nomatch h), fun _ _ hf => by cases hf with | tail _ h => cases h⟩
        simp only [ctorType, descSum, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
          instLevel, levelAt, appList, paramVars, List.map, List.cons_append, List.nil_append, List.length,
          tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
          natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleSuccZeroLe hv2 (by omega : 2 + 1 ≤ 2 + 2),
          natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), natBleZeroLe hv2 (by omega : 2 ≤ 2 + 1), Bool.and_true, Bool.true_and]
        try rfl
      | tail _ hc =>
        cases hc with
        | tail _ h => cases h
        | head =>
          refine ⟨?_, (fun _ h => nomatch h), fun _ _ hf => by cases hf with | tail _ h => cases h⟩
          simp only [ctorType, descSum, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
            instLevel, levelAt, appList, paramVars, List.map, List.cons_append, List.nil_append, List.length,
            tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
            natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleSuccZeroLe hv2 (by omega : 2 + 1 ≤ 2 + 2),
            natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), natBleZeroLe hv2 (by omega : 2 ≤ 2 + 1), Bool.and_true, Bool.true_and]
          try rfl
    | 9 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue (boolAndTrue hlvls).1
      cases hc with
      | tail _ h => cases h
      | head =>
        refine ⟨?_, (fun _ h => nomatch h), fun _ _ hf => by cases hf with | tail _ hf => cases hf with | tail _ h => cases h⟩
        simp only [ctorType, descExists, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
          instLevel, levelAt, appList, paramVars, List.map, List.cons_append, List.nil_append, List.length,
          tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
          natBleZeroLe hu2 (by omega : 2 ≤ 2 + 2), natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), Bool.and_true, Bool.true_and]
        try rfl
    | 10 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have ⟨hu, hr⟩ := boolAndTrue hlvls
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue hu
      have hv2 : evalLevelZero v ≤ 2 := natBleTrue (boolAndTrue hr).1
      cases hc with
      | tail _ h => cases h
      | head =>
        refine ⟨?_, (fun _ h => nomatch h), fun _ _ hf => by cases hf with | tail _ hf => cases hf with | tail _ h => cases h⟩
        simp only [ctorType, descSigma, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
          instLevel, levelAt, appList, paramVars, List.map, List.cons_append, List.nil_append, List.length,
          tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
          natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleSuccZeroLe hv2 (by omega : 2 + 1 ≤ 2 + 2),
          natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), natBleZeroLe hv2 (by omega : 2 ≤ 2 + 1), Bool.and_true, Bool.true_and]
        try rfl
    | 11 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue (boolAndTrue hlvls).1
      cases hc with
      | head =>
        refine ⟨?_, (fun _ h => nomatch h), (fun _ _ hf => nomatch hf)⟩
        simp only [ctorType, descList, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
          instLevel, levelAt, appList, paramVars, List.map, List.cons_append, List.nil_append, List.length,
          tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
          natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), Bool.and_true, Bool.true_and]
        try rfl
      | tail _ hc =>
        cases hc with
        | tail _ h => cases h
        | head =>
          refine ⟨?_, (fun _ h => nomatch h), fun _ _ hf => by cases hf with | tail _ hf => cases hf with | head => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩ | tail _ h => cases h⟩
          simp only [ctorType, descList, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
            instLevel, levelAt, appList, paramVars, List.map, List.cons_append, List.nil_append, List.length,
            tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
            natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), Bool.and_true, Bool.true_and]
          try rfl
    | 12 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue (boolAndTrue hlvls).1
      cases hc with
      | head =>
        refine ⟨?_, (fun _ ht => by cases ht with | head => rfl | tail _ h => cases h), (fun _ _ hf => nomatch hf)⟩
        simp only [ctorType, descTrace, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
          instLevel, levelAt, appList, paramVars, List.map, List.cons_append, List.nil_append, List.length,
          tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
          natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), Bool.and_true, Bool.true_and]
        try rfl
      | tail _ hc =>
        cases hc with
        | tail _ h => cases h
        | head =>
          refine ⟨?_, (fun _ ht => by cases ht with | head => rfl | tail _ h => cases h),
            fun _ _ hf => by cases hf with | tail _ hf => cases hf with | tail _ hf => cases hf with | head => exact ⟨(fun _ h => nomatch h), (fun _ hr => by cases hr with | head => rfl | tail _ h => cases h)⟩ | tail _ hf => cases hf with | tail _ h => cases h⟩
          simp only [ctorType, descTrace, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
            instLevel, levelAt, appList, paramVars, List.map, List.cons_append, List.nil_append, List.length,
            tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
            natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), Bool.and_true, Bool.true_and]
          try rfl
    | 13 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have ⟨hu, hr⟩ := boolAndTrue hlvls
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue hu
      have hv2 : evalLevelZero v ≤ 2 := natBleTrue (boolAndTrue hr).1
      cases hc with
      | head =>
        refine ⟨?_, (fun _ ht => by cases ht with | head => rfl | tail _ ht => cases ht with | head => simp only [instUnivList, instUnivTm, instLevel, levelAt, List.map, tmLevelsLe, levelsLeZeroBool, natBleZeroLe hv2 (by omega : 2 ≤ 2), Bool.and_true, Bool.true_and] | tail _ ht => cases ht with | head => rfl | tail _ h => cases h), (fun _ _ hf => by cases hf with | tail _ h => cases h)⟩
        simp only [ctorType, descLTrace, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
          instLevel, levelAt, appList, paramVars, List.map, List.cons_append, List.nil_append, List.length,
          tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
          natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleSuccZeroLe hv2 (by omega : 2 + 1 ≤ 2 + 2),
          natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), natBleZeroLe hv2 (by omega : 2 ≤ 2 + 1),
          natBleZeroLe hv2 (by omega : 2 ≤ 2), Bool.and_true, Bool.true_and]
        try rfl
      | tail _ hc =>
        cases hc with
        | tail _ h => cases h
        | head =>
          refine ⟨?_,
            (fun _ ht => by cases ht with | head => rfl | tail _ ht => cases ht with | head => simp only [appList, instUnivList, instUnivTm, instLevel, levelAt, List.map, tmLevelsLe, levelsLeZeroBool, natBleZeroLe hv2 (by omega : 2 ≤ 2), Bool.and_true, Bool.true_and] | tail _ ht => cases ht with | head => rfl | tail _ h => cases h),
            fun _ _ hf => by
              cases hf with | tail _ hf => cases hf with | tail _ hf => cases hf with | tail _ hf =>
              cases hf with | tail _ hf => cases hf with | tail _ hf => cases hf with | tail _ hf =>
              cases hf with | head => exact ⟨(fun _ h => nomatch h), (fun _ hr => by cases hr with | head => rfl | tail _ hr => cases hr with | head => rfl | tail _ hr => cases hr with | head => rfl | tail _ h => cases h)⟩ | tail _ h => cases h⟩
          simp only [ctorType, descLTrace, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
            instLevel, levelAt, appList, paramVars, List.map, List.cons_append, List.nil_append, List.length,
            tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
            natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleSuccZeroLe hv2 (by omega : 2 + 1 ≤ 2 + 2),
            natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), natBleZeroLe hv2 (by omega : 2 ≤ 2 + 1),
            natBleZeroLe hv2 (by omega : 2 ≤ 2), Bool.and_true, Bool.true_and]
          try rfl
    | 14 =>
      cases Option.some.inj hd
      cases lvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue (boolAndTrue hlvls).1
      cases hc with
      | tail _ h => cases h
      | head =>
        refine ⟨?_, (fun _ h => nomatch h), fun _ _ hf => by
          cases hf with | tail _ hf => cases hf with | tail _ hf => cases hf with | tail _ hf =>
          cases hf with | tail _ hf => cases hf with | tail _ hf => cases hf with | tail _ hf =>
          cases hf with | tail _ hf => cases hf with | tail _ hf => cases hf with | tail _ h => cases h⟩
        simp only [ctorType, descOrderedScale, ctorFieldTypes, ctorFieldType, mkPis, instUnivList, instUnivTm,
          instLevel, levelAt, appList, paramVars, List.map, List.cons_append, List.nil_append, List.length,
          tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
          natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 1),
          natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), Bool.and_true, Bool.true_and]
        try rfl
    | _ + 15 => cases hd
  · -- recInst
    match tag with
    | 0 | 1 | 3 | 4 | 5 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons m r => cases r with | cons _ _ => cases hlen | nil =>
      have hm2 : evalLevelZero m ≤ 2 := natBleTrue (boolAndTrue hlvls).1
      refine ⟨⟨hInd2 _ _ [] hd rfl rfl, Nat.le_trans hm2 (by omega)⟩, ?_⟩
      simp only [recType, descFalse, descTrue, descBool, descNat, descAnd, recIndLvls, recMotiveLvl,
        motiveType, minorTypes, minorType, minorFieldTypes, minorIhTypes, Dao.Core.WenSemantics.XingDesc.countRecFields, ctorFieldType,
        mkPis, instUnivList, instUnivTm, instLevel, shiftTel, shiftList, shift, appList, paramVars,
        levelAt, natBle, List.map, List.cons_append, List.nil_append, List.length,
        tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
        natBleZeroLe hm2 (by omega : 2 ≤ 2 + 2), Bool.and_true, Bool.true_and]
      try rfl
    | 6 =>
      cases Option.some.inj hd; cases recLvls with | cons _ _ => cases hlen | nil =>
      exact ⟨⟨hInd2 6 descOr [] hd rfl rfl, Nat.zero_le 5⟩, rfl⟩
    | 2 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons m r1 => cases r1 with | nil => cases hlen | cons u r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have ⟨hm, hr⟩ := boolAndTrue hlvls
      have hm2 : evalLevelZero m ≤ 2 := natBleTrue hm
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue (boolAndTrue hr).1
      refine ⟨⟨hInd2 2 descEq [u] hd rfl (boolAndIntro (natBleZeroLe hu2 (by omega : 2 ≤ 3)) rfl), Nat.le_trans hm2 (by omega)⟩, ?_⟩
      simp only [recType, descEq, recIndLvls, recMotiveLvl, motiveType, minorTypes, minorType,
        minorFieldTypes, minorIhTypes, Dao.Core.WenSemantics.XingDesc.countRecFields, ctorFieldType, mkPis, instUnivList, instUnivTm,
        instLevel, shiftTel, shiftList, shift, appList, paramVars, levelAt,
        List.map, List.cons_append, List.nil_append, List.length,
        tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
        natBleZeroLe hm2 (by omega : 2 ≤ 2 + 2), natBleZeroLe hu2 (by omega : 2 ≤ 2 + 2),
        natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), natBleZeroLe hu2 (by omega : 2 ≤ 2), Bool.and_true, Bool.true_and]
      try rfl
    | 7 | 8 | 10 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons m r1 => cases r1 with | nil => cases hlen | cons u r2 => cases r2 with | nil => cases hlen | cons v r3 => cases r3 with | cons _ _ => cases hlen | nil =>
      have ⟨hm, hr1⟩ := boolAndTrue hlvls; have ⟨hu, hr2⟩ := boolAndTrue hr1
      have hm2 : evalLevelZero m ≤ 2 := natBleTrue hm
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue hu
      have hv2 : evalLevelZero v ≤ 2 := natBleTrue (boolAndTrue hr2).1
      refine ⟨⟨hInd2 _ _ [u, v] hd rfl (boolAndIntro (natBleZeroLe hu2 (by omega : 2 ≤ 3)) (boolAndIntro (natBleZeroLe hv2 (by omega : 2 ≤ 3)) rfl)), Nat.le_trans hm2 (by omega)⟩, ?_⟩
      simp only [recType, descProd, descSum, descSigma, recIndLvls, recMotiveLvl, motiveType, minorTypes, minorType,
        minorFieldTypes, minorIhTypes, Dao.Core.WenSemantics.XingDesc.countRecFields, ctorFieldType, mkPis, instUnivList, instUnivTm,
        instLevel, shiftTel, shiftList, shift, appList, paramVars, levelAt,
        List.map, List.cons_append, List.nil_append, List.length,
        tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
        natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleSuccZeroLe hv2 (by omega : 2 + 1 ≤ 2 + 2),
        natBleZeroLe hm2 (by omega : 2 ≤ 2 + 2), natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), natBleZeroLe hv2 (by omega : 2 ≤ 2 + 1),
        natBleZeroLe hu2 (by omega : 2 ≤ 2), natBleZeroLe hv2 (by omega : 2 ≤ 2), Bool.and_true, Bool.true_and]
      try rfl
    | 9 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue (boolAndTrue hlvls).1
      refine ⟨⟨hInd2 9 descExists [u] hd rfl (boolAndIntro (natBleZeroLe hu2 (by omega : 2 ≤ 3)) rfl), Nat.zero_le 5⟩, ?_⟩
      simp only [recType, descExists, recIndLvls, recMotiveLvl, motiveType, minorTypes, minorType,
        minorFieldTypes, minorIhTypes, Dao.Core.WenSemantics.XingDesc.countRecFields, ctorFieldType, mkPis, instUnivList, instUnivTm,
        instLevel, shiftTel, shiftList, shift, appList, paramVars, levelAt,
        List.map, List.cons_append, List.nil_append, List.length,
        tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
        natBleZeroLe hu2 (by omega : 2 ≤ 2 + 2), natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1),
        natBleZeroLe hu2 (by omega : 2 ≤ 2), Bool.and_true, Bool.true_and]
      try rfl
    | 11 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons m r1 => cases r1 with | nil => cases hlen | cons u r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have ⟨hm, hr⟩ := boolAndTrue hlvls
      have hm2 : evalLevelZero m ≤ 2 := natBleTrue hm
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue (boolAndTrue hr).1
      refine ⟨⟨hInd2 11 descList [u] hd rfl (boolAndIntro (natBleZeroLe hu2 (by omega : 2 ≤ 3)) rfl), Nat.le_trans hm2 (by omega)⟩, ?_⟩
      simp only [recType, descList, recIndLvls, recMotiveLvl, motiveType, minorTypes, minorType,
        minorFieldTypes, minorIhTypes, Dao.Core.WenSemantics.XingDesc.countRecFields, ctorFieldType, mkPis, instUnivList, instUnivTm,
        instLevel, shiftTel, shiftList, shift, appList, paramVars, levelAt,
        List.map, List.cons_append, List.nil_append, List.length,
        tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
        natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleZeroLe hm2 (by omega : 2 ≤ 2 + 2),
        natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), natBleZeroLe hu2 (by omega : 2 ≤ 2), Bool.and_true, Bool.true_and]
      try rfl
    | 12 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons u r => cases r with | cons _ _ => cases hlen | nil =>
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue (boolAndTrue hlvls).1
      refine ⟨⟨hInd2 12 descTrace [u] hd rfl (boolAndIntro (natBleZeroLe hu2 (by omega : 2 ≤ 3)) rfl), Nat.zero_le 5⟩, ?_⟩
      simp only [recType, descTrace, recIndLvls, recMotiveLvl, motiveType, minorTypes, minorType,
        minorFieldTypes, minorIhTypes, Dao.Core.WenSemantics.XingDesc.countRecFields, ctorFieldType, mkPis, instUnivList, instUnivTm,
        instLevel, shiftTel, shiftList, shift, appList, paramVars, levelAt,
        List.map, List.cons_append, List.nil_append, List.length,
        tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
        natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1),
        natBleZeroLe hu2 (by omega : 2 ≤ 2), Bool.and_true, Bool.true_and]
      try rfl
    | 13 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons u r1 => cases r1 with | nil => cases hlen | cons v r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have ⟨hu, hr⟩ := boolAndTrue hlvls
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue hu
      have hv2 : evalLevelZero v ≤ 2 := natBleTrue (boolAndTrue hr).1
      refine ⟨⟨hInd2 13 descLTrace [u, v] hd rfl (boolAndIntro (natBleZeroLe hu2 (by omega : 2 ≤ 3)) (boolAndIntro (natBleZeroLe hv2 (by omega : 2 ≤ 3)) rfl)), Nat.zero_le 5⟩, ?_⟩
      simp only [recType, descLTrace, recIndLvls, recMotiveLvl, motiveType, minorTypes, minorType,
        minorFieldTypes, minorIhTypes, Dao.Core.WenSemantics.XingDesc.countRecFields, ctorFieldType, mkPis, instUnivList, instUnivTm,
        instLevel, shiftTel, shiftList, shift, appList, paramVars, levelAt,
        List.map, List.cons_append, List.nil_append, List.length,
        tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
        natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleSuccZeroLe hv2 (by omega : 2 + 1 ≤ 2 + 2),
        natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1), natBleZeroLe hv2 (by omega : 2 ≤ 2 + 1),
        natBleZeroLe hu2 (by omega : 2 ≤ 2), natBleZeroLe hv2 (by omega : 2 ≤ 2), Bool.and_true, Bool.true_and]
      try rfl
    | 14 =>
      cases Option.some.inj hd
      cases recLvls with | nil => cases hlen | cons m r1 => cases r1 with | nil => cases hlen | cons u r2 => cases r2 with | cons _ _ => cases hlen | nil =>
      have ⟨hm, hr⟩ := boolAndTrue hlvls
      have hm2 : evalLevelZero m ≤ 2 := natBleTrue hm
      have hu2 : evalLevelZero u ≤ 2 := natBleTrue (boolAndTrue hr).1
      refine ⟨⟨hInd2 14 descOrderedScale [u] hd rfl (boolAndIntro (natBleZeroLe hu2 (by omega : 2 ≤ 3)) rfl), Nat.le_trans hm2 (by omega)⟩, ?_⟩
      simp only [recType, descOrderedScale, recIndLvls, recMotiveLvl, motiveType, minorTypes, minorType,
        minorFieldTypes, minorIhTypes, Dao.Core.WenSemantics.XingDesc.countRecFields, ctorFieldType, mkPis, instUnivList, instUnivTm,
        instLevel, shiftTel, shiftList, shift, appList, paramVars, levelAt,
        List.map, List.cons_append, List.nil_append, List.length,
        tyLvlsOk, tmLevelsLe, levelsLeZeroBool,
        natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 2), natBleSuccZeroLe hu2 (by omega : 2 + 1 ≤ 2 + 1),
        natBleZeroLe hm2 (by omega : 2 ≤ 2 + 2), natBleZeroLe hu2 (by omega : 2 ≤ 2 + 1),
        natBleZeroLe hu2 (by omega : 2 ≤ 2), Bool.and_true, Bool.true_and]
      try rfl
    | _ + 15 => cases hd

/-- **Full 15/15 `wenCoreDescEnv` Declarative Consistency (`wenCorePureLiConsistent`)**:
    No closed term inhabits `descFalse` in `DHasTypeBound 5` over the entire 15-inductive
    `wenCoreDescEnv` (`False`, `True`, `Eq`, `Bool`, `Nat`, `And`, `Or`, `Prod`, `Sum`, `Exists`,
    `Sigma`, `List`, `Trace`, `LTrace`, `OrderedScale`). -/
theorem wenCorePureLiConsistent :
    ¬ ∃ t, DHasTypeBound 5 wenCoreDescEnv emptyDSig WallMask.li [] t (.ind tagFalse []) :=
  xingPureLiConsistent wenCorePureLiEnvWf wenCoreEmptyPureLiSigWf rfl

/-- **Full 15/15 `wenCoreDescEnv` Bounded-Checker Consistency (`wenCoreCheckerBoundConsistent`)**. -/
theorem wenCoreCheckerBoundConsistent :
    ∀ fuel t, dCheckFuelBound 5 wenCoreDescEnv emptyDSig WallMask.li [] fuel t (.ind tagFalse []) = false :=
  xingCheckerBoundConsistent wenCorePureLiEnvWf wenCoreEmptyPureLiSigWf rfl

/-- **Full 15/15 `wenCoreDescEnv` Unmodified-Checker Consistency (`wenCoreCheckerConsistent2`)**:
    Unmodified `XingDescCheck.dCheckFuel` rejects every level-`≤ 2` closed term (`tmLevelsLe 2 t = true`)
    at `descFalse` over all 15 flagship `wenCoreDescEnv` inductives! -/
theorem wenCoreCheckerConsistent2 :
    ∀ fuel t, tmLevelsLe 2 t = true →
      dCheckFuel wenCoreDescEnv emptyDSig WallMask.li [] fuel t (.ind tagFalse []) = false :=
  xingCheckerConsistent2 wenCorePureLiEnvWf wenCoreEmptyPureLiSigWf wenCoreSmallEnvSig2 rfl

end Dao.Analysis.Logic.XingConsistency
