import Dao.Analysis.Logic.XingConsistency.CheckerDirect

/-!
# Relative Consistency of the Bounded Pure-Wall Descriptive Inductive Calculus

Establishes relative consistency of the pure-wall (`WallMask.li`, excluding `fix`), bounded
universe (`Sort 0..3`) fragment of the descriptive inductive calculus (`XingDesc`, `XingDescTyping`,
and `XingDescCheck`) inside `AczelUniverse.ZFCSet.{3}`.

Modular structure under `Dao.Analysis.Logic.XingConsistency`:
- `Semantics`: arithmetic/level/`ZFCSet.{3}` helpers, `DHasTypeBound 3`, and `semTm` tables.
- `Soundness`: `IndDesc` → `AczelUniverse.IndShape` telescope translation and `semSoundTy`/`semSoundEq`.
- `StratifiedModel`: `PureLiEnvWf 3`, `PureLiSigWf 3`, and `xingPureLiConsistent`.
- `CheckerBound`: `dCheckFuelBound 3` and `xingCheckerBoundConsistent` (Theorem 2a).
- `CheckerDirect`: `SmallEnvSig1` and unmodified `dCheckFuel` `xingCheckerConsistent` (Theorem 2b).
- This top module: concrete non-vacuity witnesses on `concreteEnv` and `concreteSig`.

**Main theorem.** `concretePureLiConsistent`: unconditional non-vacuity instantiation of
`StratifiedModel.xingPureLiConsistent` on a concrete pure-wall environment containing `descFalse`, `descEq`,
`descNat`, `descAnd`, `descExists`, and checked `Hidden` definitions.
**Main theorem.** `concreteCheckerBoundConsistent`: unconditional non-vacuity instantiation of
`CheckerBound.xingCheckerBoundConsistent` on the same concrete environment and signature.
**Main theorem.** `concreteCheckerConsistent`: unconditional non-vacuity instantiation of
`CheckerDirect.xingCheckerConsistent` on the same concrete environment and signature.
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
    (hu : evalLevel val (.succ u) ≤ 3) : IndInstLevelsOk val 3 descEq [u] := by
  have hu0 : evalLevel val u ≤ 3 := Nat.le_trans (Nat.le_succ _) hu
  unfold IndInstLevelsOk
  refine And.intro ?_ (And.intro (Nat.zero_le 3) (And.intro ?_ (And.intro ?_ ?_)))
  · intro l hm; cases hm with | head => exact hu0 | tail _ h => cases h
  · exact ⟨hu, hu0, trivial⟩
  · exact ⟨hu0, trivial⟩
  · intro c hc f hf
    cases hc with
    | head => cases hf
    | tail _ h => cases h

private theorem recInstLevelsOkEq {val : Nat → Nat} {v u : XingLevel}
    (hv : evalLevel val v ≤ 3) (hu : evalLevel val (.succ u) ≤ 3) :
    RecInstLevelsOk val 3 descEq [v, u] :=
  ⟨indInstLevelsOkEq hu, hv⟩

private theorem dValEqAppTyped {val : Nat → Nat} {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {u : XingLevel} {A a b : DTm}
    (hEq : env tagEq = some descEq) (hu : evalLevel val (.succ u) ≤ 3)
    (hA : DHasTypeVal val 3 env sig w Γ A (.sort u))
    (ha : DHasTypeVal val 3 env sig w Γ a A)
    (hb : DHasTypeVal val 3 env sig w Γ b A) :
    DHasTypeVal val 3 env sig w Γ (appList (.ind tagEq [u]) [A, a, b]) (.sort .zero) := by
  have h1 := DHasTypeVal.app (.ind tagEq [u] descEq hEq rfl (indInstLevelsOkEq hu)) hA
  change DHasTypeVal val 3 env sig w Γ (.app (.ind tagEq [u]) A)
    (.pi A (.pi (shift 1 0 A) (.sort .zero))) at h1
  have h2 := DHasTypeVal.app h1 ha
  change DHasTypeVal val 3 env sig w Γ (appList (.ind tagEq [u]) [A, a])
    (.pi (substAt 0 a (shift 1 0 A)) (.sort .zero)) at h2
  rw [substShift 0 a A] at h2
  exact .app h2 hb

private theorem dValEqReflTyped {val : Nat → Nat} {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {u : XingLevel} {A a : DTm}
    (hEq : env tagEq = some descEq) (hu : evalLevel val (.succ u) ≤ 3)
    (hA : DHasTypeVal val 3 env sig w Γ A (.sort u))
    (ha : DHasTypeVal val 3 env sig w Γ a A) :
    DHasTypeVal val 3 env sig w Γ
      (appList (.ctor tagEq 0 [u]) [A, a])
      (appList (.ind tagEq [u]) [A, a, a]) := by
  have h1 := DHasTypeVal.app
    (.ctor tagEq 0 [u] descEq { fields := [], retIndices := [.var 0] } hEq rfl rfl (indInstLevelsOkEq hu)) hA
  change DHasTypeVal val 3 env sig w Γ (.app (.ctor tagEq 0 [u]) A)
    (.pi A (appList (.ind tagEq [u]) [shift 1 0 A, .var 0, .var 0])) at h1
  have h2 := DHasTypeVal.app h1 ha
  change DHasTypeVal val 3 env sig w Γ (appList (.ctor tagEq 0 [u]) [A, a])
    (appList (.ind tagEq [u]) [substAt 0 a (shift 1 0 A), a, a]) at h2
  rw [substShift 0 a A] at h2
  exact h2

private theorem dValEqSymmTyped {val : Nat → Nat} {env : DescIndEnv} {sig : DSig}
    {u : XingLevel} (hEq : env tagEq = some descEq) (hu : evalLevel val (.succ u) ≤ 3) :
    DHasTypeVal val 3 env sig WallMask.li [] (eqSymmTm u) (eqSymmTy u) := by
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
    have hA : DHasTypeVal val 3 env sig WallMask.li Γ₄ (.var 3) (.sort u) := .var rfl
    have ha : DHasTypeVal val 3 env sig WallMask.li Γ₄ (.var 2) (.var 3) := .var rfl
    have hb : DHasTypeVal val 3 env sig WallMask.li Γ₄ (.var 1) (.var 3) := .var rfl
    have hh : DHasTypeVal val 3 env sig WallMask.li Γ₄ (.var 0)
        (appList (.ind tagEq [u]) [.var 3, .var 2, .var 1]) := .var rfl
    have hE : DHasTypeVal val 3 env sig WallMask.li (.bind (.var 3) :: Γ₄)
        (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) (.sort .zero) :=
      dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)
    have hR : DHasTypeVal val 3 env sig WallMask.li
        (.bind (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) :: .bind (.var 3) :: Γ₄)
        (appList (.ind tagEq [u]) [.var 5, .var 1, .var 4]) (.sort .zero) :=
      dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)
    have hm : DHasTypeVal val 3 env sig WallMask.li Γ₄ m
        (.pi (.var 3) (.pi (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) (.sort .zero))) :=
      .lam hA (.lam hE hR)
    have hRefl : DHasTypeVal val 3 env sig WallMask.li Γ₄ refl
        (appList (.ind tagEq [u]) [.var 3, .var 2, .var 2]) :=
      dValEqReflTyped hEq hu hA ha
    have hBetaRefl : DEqTmVal val 3 env sig WallMask.li Γ₄
        (appList m [.var 2, refl]) (appList (.ind tagEq [u]) [.var 3, .var 2, .var 2]) (.sort .zero) :=
      .trans (.appCong (.beta hA (.lam hE hR) ha) (.refl hRefl))
        (.beta (dValEqAppTyped hEq hu hA ha ha)
          (dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)) hRefl)
    have hMin0 : DHasTypeVal val 3 env sig WallMask.li Γ₄ refl (appList m [.var 2, refl]) :=
      .conv hRefl (.app (.app hm ha) hRefl) (.symm hBetaRefl)
    have hRec : DHasTypeVal val 3 env sig WallMask.li Γ₄
        (.recTm tagEq [.zero, u]) (recType tagEq descEq [.zero, u]) :=
      .recTm tagEq [.zero, u] descEq hEq rfl (recInstLevelsOkEq (Nat.zero_le 3) hu)
    have hRecApp : DHasTypeVal val 3 env sig WallMask.li Γ₄
        (appList (.recTm tagEq [.zero, u]) [.var 3, .var 2, m, refl, .var 1, .var 0])
        (appList m [.var 1, .var 0]) :=
      .app (.app (.app (.app (.app (.app hRec hA) ha) hm) hMin0) hb) hh
    have hBetaRes : DEqTmVal val 3 env sig WallMask.li Γ₄
        (appList m [.var 1, .var 0]) (appList (.ind tagEq [u]) [.var 3, .var 1, .var 2]) (.sort .zero) :=
      .trans (.appCong (.beta hA (.lam hE hR) hb) (.refl hh))
        (.beta (dValEqAppTyped hEq hu hA ha hb)
          (dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)) hh)
    exact .conv hRecApp (dValEqAppTyped hEq hu hA hb ha) hBetaRes

private theorem dValEqSubstTyped {val : Nat → Nat} {env : DescIndEnv} {sig : DSig}
    {u v : XingLevel} (hEq : env tagEq = some descEq)
    (hu : evalLevel val (.succ u) ≤ 3) (hv : evalLevel val (.succ v) ≤ 3) :
    DHasTypeVal val 3 env sig WallMask.li [] (eqSubstTm u v) (eqSubstTy u v) := by
  have hu0 : evalLevel val u ≤ 3 := Nat.le_trans (Nat.le_succ _) hu
  have hv0 : evalLevel val v ≤ 3 := Nat.le_trans (Nat.le_succ _) hv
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
    have hA : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 5) (.sort u) := .var rfl
    have hP : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 4) (.pi (.var 5) (.sort v)) := .var rfl
    have ha : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 3) (.var 5) := .var rfl
    have hb : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 2) (.var 5) := .var rfl
    have hh : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 1)
        (appList (.ind tagEq [u]) [.var 5, .var 3, .var 2]) := .var rfl
    have hpa : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 0) (.app (.var 4) (.var 3)) := .var rfl
    have hE : DHasTypeVal val 3 env sig WallMask.li (.bind (.var 5) :: Γ₆)
        (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) (.sort .zero) :=
      dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)
    have hR : DHasTypeVal val 3 env sig WallMask.li
        (.bind (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) :: .bind (.var 5) :: Γ₆)
        (.app (.var 6) (.var 1)) (.sort v) :=
      .app (A := .var 7) (B := .sort v) (.var rfl) (.var rfl)
    have hm : DHasTypeVal val 3 env sig WallMask.li Γ₆ m
        (.pi (.var 5) (.pi (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) (.sort v))) :=
      .lam hA (.lam hE hR)
    have hReflA : DHasTypeVal val 3 env sig WallMask.li Γ₆
        (appList (.ctor tagEq 0 [u]) [.var 5, .var 3])
        (appList (.ind tagEq [u]) [.var 5, .var 3, .var 3]) :=
      dValEqReflTyped hEq hu hA ha
    have hBetaMin : DEqTmVal val 3 env sig WallMask.li Γ₆
        (appList m [.var 3, appList (.ctor tagEq 0 [u]) [.var 5, .var 3]])
        (.app (.var 4) (.var 3)) (.sort v) :=
      .trans (.appCong (.beta hA (.lam hE hR) ha) (.refl hReflA))
        (.beta (dValEqAppTyped hEq hu hA ha ha)
          (.app (A := .var 6) (B := .sort v) (.var rfl) (.var rfl)) hReflA)
    have hMin0 : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 0)
        (appList m [.var 3, appList (.ctor tagEq 0 [u]) [.var 5, .var 3]]) :=
      .conv hpa (.app (.app hm ha) hReflA) (.symm hBetaMin)
    have hRec : DHasTypeVal val 3 env sig WallMask.li Γ₆
        (.recTm tagEq [v, u]) (recType tagEq descEq [v, u]) :=
      .recTm tagEq [v, u] descEq hEq rfl (recInstLevelsOkEq hv0 hu)
    have hRecApp : DHasTypeVal val 3 env sig WallMask.li Γ₆
        (appList (.recTm tagEq [v, u]) [.var 5, .var 3, m, .var 0, .var 2, .var 1])
        (appList m [.var 2, .var 1]) :=
      .app (.app (.app (.app (.app (.app hRec hA) ha) hm) hMin0) hb) hh
    have hBetaRes : DEqTmVal val 3 env sig WallMask.li Γ₆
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

/-- Unconditional proof that `concreteEnv` satisfies `PureLiEnvWf 3 concreteEnv concreteSig`. -/
theorem concretePureLiEnvWf : PureLiEnvWf 3 concreteEnv concreteSig where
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
      have h0 : evalLevel val (.succ (.param 0)) ≤ 3 := hok.2.1.1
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
      have h13 : evalLevel val (.succ .zero) ≤ 3 := show 1 ≤ 3 by omega
      refine ⟨⟨.sort .zero h13, .sort .zero h13, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨⟨.var rfl, .var rfl, trivial⟩, trivial⟩
      | tail _ h => cases h
    | 9 =>
      cases Option.some.inj hd
      have h0 : evalLevel val (.succ (.param 0)) ≤ 3 := hok.2.1.1
      have h0' : evalLevel val (.param 0) ≤ 3 := Nat.le_trans (Nat.le_succ _) h0
      have h13 : evalLevel val (.succ .zero) ≤ 3 := show 1 ≤ 3 by omega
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
        exact dHasTypeValToDHasType (dValEqSymmTyped (val := fun _ => 0) (u := .succ .zero) rfl (show 2 ≤ 3 by omega))
      | succ _ => cases hty

/-- Unconditional proof that `concreteSig` satisfies `PureLiSigWf 3 concreteEnv concreteSig`. -/
theorem concretePureLiSigWf : PureLiSigWf 3 concreteEnv concreteSig where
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
        exact .lam (.sort .zero (show 1 ≤ 3 by omega)) (.var rfl)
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
            exact dValEqSymmTyped hEqBelow (show 2 ≤ 3 by omega)
        | succ _ => cases hty)⟩

private theorem levelsLeValSing13 {val : Nat → Nat} :
    levelsLeVal val 3 [.succ .zero] := fun _ hl => by
  cases hl with | head => exact show 1 ≤ 3 by omega | tail _ h => cases h

private theorem levelsLeValPair013 {val : Nat → Nat} :
    levelsLeVal val 3 [.zero, .succ .zero] := fun _ hl => by
  cases hl with
  | head => exact Nat.zero_le 3
  | tail _ hl => cases hl with | head => exact show 1 ≤ 3 by omega | tail _ h => cases h

/-- Unconditional proof that `(concreteEnv, concreteSig)` satisfies `SmallEnvSig1`. -/
theorem concreteSmallEnvSig1 : SmallEnvSig1 concreteEnv concreteSig where
  indInst := fun tag d lvls hd hlen hlvls => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        refine ⟨?_, rfl, fun _ hc => nomatch hc⟩
        unfold IndInstLevelsOk
        exact And.intro (fun _ h => nomatch h) (And.intro (Nat.zero_le 3) (And.intro trivial (And.intro trivial (fun _ hc => nomatch hc))))
    | 2 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hu1 : natBle (evalLevelZero u) 1 = true := (boolAndTrue hlvls).1
          have huLe : evalLevel (fun _ => 0) (.succ u) ≤ 3 :=
            Nat.le_trans (Nat.succ_le_succ (natBleTrue hu1)) (by omega)
          refine ⟨indInstLevelsOkEq huLe, ?_, fun c hc => ?_⟩
          · change (natBle (evalLevelZero u) 1 && true) = true
            rw [hu1]; rfl
          · cases hc with
            | head =>
              refine ⟨?_, (fun t ht => by cases ht with | head => rfl | tail _ h => cases h), (fun _ _ hf => nomatch hf)⟩
              change tyLvlsLe2 (.pi (.sort u) (.pi (.var 0) (appList (.ind 2 [u]) [.var 1, .var 0, .var 0]))) = true
              dsimp only [appList, tyLvlsLe2, tmLevelsLe, levelsLeZeroBool]
              rw [hu1]; rfl
            | tail _ h => cases h
    | 4 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        refine ⟨?_, rfl, fun c hc => ?_⟩
        · unfold IndInstLevelsOk
          refine And.intro (fun _ h => nomatch h) (And.intro (show 1 ≤ 3 by omega) (And.intro trivial (And.intro trivial ?_)))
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
        refine ⟨?_, rfl, fun c hc => ?_⟩
        · unfold IndInstLevelsOk
          refine And.intro (fun _ h => nomatch h)
            (And.intro (Nat.zero_le 3) (And.intro ⟨show 1 ≤ 3 by omega, show 1 ≤ 3 by omega, trivial⟩ (And.intro trivial ?_)))
          intro c hc f hf
          cases hc with
          | head => cases hf with | head => exact Nat.zero_le 3 | tail _ hf => cases hf with | head => exact Nat.zero_le 3 | tail _ h => cases h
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
          have huSucc : evalLevel (fun _ => 0) (.succ u) ≤ 3 := Nat.le_trans (Nat.succ_le_succ huLe1) (by omega)
          have hImax : evalLevel (fun p => evalLevel (fun _ => 0) (levelAt [u] p)) (.imax (.param 0) (.succ .zero)) ≤ 3 := by
            change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (evalLevel (fun _ => 0) u) 1 ≤ 3
            rw [imaxNatBridge]; unfold AczelUniverse.imaxNat
            exact Nat.max_le.mpr ⟨Nat.le_trans huLe1 (by omega), by omega⟩
          refine ⟨?_, ?_, fun c hc => ?_⟩
          · unfold IndInstLevelsOk
            refine And.intro (fun l hl => by cases hl with | head => exact Nat.le_trans huLe1 (by omega) | tail _ h => cases h)
              (And.intro (Nat.zero_le 3) (And.intro ⟨huSucc, hImax, trivial⟩ (And.intro trivial ?_)))
            intro c hc f hf
            cases hc with
            | head => cases hf with | head => exact Nat.le_trans huLe1 (by omega) | tail _ hf => cases hf with | head => exact Nat.zero_le 3 | tail _ h => cases h
            | tail _ h => cases h
          · change (natBle (evalLevelZero u) 1 && true) = true
            rw [hu1]; rfl
          · cases hc with
            | head =>
              refine ⟨?_, (fun _ ht => nomatch ht), fun _ _ hf => ?_⟩
              · change tyLvlsLe2 (.pi (.sort u) (.pi (.pi (.var 0) (.sort .zero))
                  (.pi (.var 1) (.pi (.app (.var 1) (.var 0)) (appList (.ind 9 [u]) [.var 3, .var 2]))))) = true
                dsimp only [appList, tyLvlsLe2, tmLevelsLe, levelsLeZeroBool]
                rw [hu1]; rfl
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
            exact And.intro (fun _ h => nomatch h) (And.intro (Nat.zero_le 3) (And.intro trivial (And.intro trivial (fun _ hc => nomatch hc))))
          · change (natBle (evalLevelZero v) 1 && true) = true
            rw [hv1]; rfl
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
            change tyLvlsLe2 (.pi (.sort u) (.pi (.var 0)
              (.pi (.pi (.var 1) (.pi (appList (.ind 2 [u]) [.var 2, .var 1, .var 0]) (.sort v)))
                (.pi (appList (.var 0) [.var 1, appList (.ctor 2 0 [u]) [.var 2, .var 1]])
                  (.pi (.var 3) (.pi (appList (.ind 2 [u]) [.var 4, .var 3, .var 0])
                    (appList (.var 3) [.var 1, .var 0]))))))) = true
            dsimp only [appList, tyLvlsLe2, tmLevelsLe, levelsLeZeroBool]
            rw [hu1, hv1]; rfl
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
            refine And.intro (fun _ h => nomatch h) (And.intro (show 1 ≤ 3 by omega) (And.intro trivial (And.intro trivial ?_)))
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
              tyLvlsLe2, tmLevelsLe, levelsLeZeroBool]
            rw [hv1]; rfl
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
              (And.intro (Nat.zero_le 3) (And.intro ⟨show 1 ≤ 3 by omega, show 1 ≤ 3 by omega, trivial⟩ (And.intro trivial ?_)))
            intro c hc f hf
            cases hc with
            | head => cases hf with | head => exact Nat.zero_le 3 | tail _ hf => cases hf with | head => exact Nat.zero_le 3 | tail _ h => cases h
            | tail _ h => cases h
          · dsimp only [recType, descAnd, recIndLvls, recMotiveLvl, motiveType, minorTypes, minorType,
              mkPis, instUnivList, instUnivTm, shiftTel, shiftList, shift, appList, paramVars,
              levelAt, substArgs, substArgsTel, List.map, List.append, List.length,
              tyLvlsLe2, tmLevelsLe, levelsLeZeroBool]
            rw [hv1]; rfl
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
          have huSucc : evalLevel (fun _ => 0) (.succ u) ≤ 3 := Nat.le_trans (Nat.succ_le_succ huLe1) (by omega)
          have hImax : evalLevel (fun p => evalLevel (fun _ => 0) (levelAt [u] p)) (.imax (.param 0) (.succ .zero)) ≤ 3 := by
            change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (evalLevel (fun _ => 0) u) 1 ≤ 3
            rw [imaxNatBridge]; unfold AczelUniverse.imaxNat
            exact Nat.max_le.mpr ⟨Nat.le_trans huLe1 (by omega), by omega⟩
          refine ⟨⟨?_, Nat.zero_le 3⟩, ?_⟩
          · unfold IndInstLevelsOk
            refine And.intro (fun l hl => by cases hl with | head => exact Nat.le_trans huLe1 (by omega) | tail _ h => cases h)
              (And.intro (Nat.zero_le 3) (And.intro ⟨huSucc, hImax, trivial⟩ (And.intro trivial ?_)))
            intro c hc f hf
            cases hc with
            | head => cases hf with | head => exact Nat.le_trans huLe1 (by omega) | tail _ hf => cases hf with | head => exact Nat.zero_le 3 | tail _ h => cases h
            | tail _ h => cases h
          · change tyLvlsLe2 (.pi (.sort u) (.pi (.pi (.var 0) (.sort .zero))
              (.pi (.pi (appList (.ind 9 [u]) [.var 1, .var 0]) (.sort .zero))
                (.pi (.pi (.var 2) (.pi (.app (.var 2) (.var 0))
                  (.app (.var 2) (appList (.ctor 9 0 [u]) [.var 4, .var 3, .var 1, .var 0]))))
                  (.pi (appList (.ind 9 [u]) [.var 3, .var 2])
                    (.app (.var 2) (.var 0))))))) = true
            dsimp only [appList, tyLvlsLe2, tmLevelsLe, levelsLeZeroBool]
            rw [hu1]; rfl
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  constInst := fun id ls hlen _ => by
    cases ls with
    | cons _ _ => cases hlen
    | nil =>
      refine ⟨?_, ?_, ?_⟩
      · unfold ConstInstLevelsOk
        refine And.intro (fun _ h => nomatch h) (And.intro ?_ ?_)
        · intro ty hty
          cases id with
          | zero => cases Option.some.inj hty; exact ⟨show 1 ≤ 3 by omega, show 1 ≤ 3 by omega⟩
          | succ id' =>
            cases id' with
            | zero =>
              cases Option.some.inj hty
              exact ⟨show 2 ≤ 3 by omega, trivial, trivial,
                ⟨⟨⟨levelsLeValSing13, trivial⟩, trivial⟩, trivial⟩,
                ⟨⟨⟨levelsLeValSing13, trivial⟩, trivial⟩, trivial⟩⟩
            | succ _ => cases hty
        · intro body hdef
          cases id with
          | zero => cases Option.some.inj hdef; exact ⟨show 1 ≤ 3 by omega, trivial⟩
          | succ id' =>
            cases id' with
            | zero =>
              cases Option.some.inj hdef
              exact ⟨show 2 ≤ 3 by omega, trivial, trivial,
                ⟨⟨⟨levelsLeValSing13, trivial⟩, trivial⟩, trivial⟩,
                ⟨⟨⟨⟨⟨⟨levelsLeValPair013, trivial⟩, trivial⟩,
                  ⟨trivial, ⟨⟨⟨levelsLeValSing13, trivial⟩, trivial⟩, trivial⟩,
                    ⟨⟨⟨levelsLeValSing13, trivial⟩, trivial⟩, trivial⟩⟩⟩,
                  ⟨⟨levelsLeValSing13, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩
            | succ _ => cases hdef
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
    ¬ ∃ t, DHasTypeBound 3 concreteEnv concreteSig WallMask.li [] t (.ind tagFalse []) :=
  xingPureLiConsistent concretePureLiEnvWf concretePureLiSigWf rfl

/-- **Concrete Non-Vacuity Theorem 2a (`concreteCheckerBoundConsistent`)**: Unconditional
    instantiation of `xingCheckerBoundConsistent` on `concreteEnv` and `concreteSig`. -/
theorem concreteCheckerBoundConsistent :
    ∀ fuel t, dCheckFuelBound 3 concreteEnv concreteSig WallMask.li [] fuel t (.ind tagFalse []) = false :=
  xingCheckerBoundConsistent concretePureLiEnvWf concretePureLiSigWf rfl

/-- **Concrete Non-Vacuity Theorem 2b (`concreteCheckerConsistent`)**: Unconditional instantiation
    of `xingCheckerConsistent` on unmodified `XingDescCheck.dCheckFuel` over `concreteEnv` and
    `concreteSig`. -/
theorem concreteCheckerConsistent :
    ∀ fuel t, tmLevelsLe 1 t = true →
      dCheckFuel concreteEnv concreteSig WallMask.li [] fuel t (.ind tagFalse []) = false :=
  xingCheckerConsistent concretePureLiEnvWf concretePureLiSigWf concreteSmallEnvSig1 rfl

/-! ### Positive Acceptance Witnesses on `(concreteEnv, concreteSig)` -/

/-- Positive typing witness: `Eq.symm` at `Type 0` is accepted by `DHasTypeBound 3` in
    `(concreteEnv, concreteSig)`. -/
theorem concreteEqSymmTypedBound :
    DHasTypeBound 3 concreteEnv concreteSig WallMask.li []
      (eqSymmTm (.succ .zero)) (eqSymmTy (.succ .zero)) :=
  dValEqSymmTyped rfl (show 2 ≤ 3 by omega)

/-- Positive large-elimination typing witness: `Eq.subst` at `(Type 0, Type 0)` is accepted by
    `DHasTypeBound 3` in `(concreteEnv, concreteSig)`. -/
theorem concreteEqSubstTypedBound :
    DHasTypeBound 3 concreteEnv concreteSig WallMask.li []
      (eqSubstTm (.succ .zero) (.succ .zero)) (eqSubstTy (.succ .zero) (.succ .zero)) :=
  dValEqSubstTyped rfl (show 2 ≤ 3 by omega) (show 2 ≤ 3 by omega)

/-- Positive opaque-definition typing witness: checked `Hidden` constant `const 1 []`
    (`hiddenEqSymm`) is accepted by `DHasTypeBound 3` while refusing `δ`-unfolding. -/
theorem concreteHiddenEqSymmTypedBound :
    DHasTypeBound 3 concreteEnv concreteSig WallMask.li []
      (.const 1 []) (eqSymmTy (.succ .zero)) :=
  .const 1 [] (eqSymmTy (.succ .zero)) rfl rfl (wallLeRefl WallMask.li)
    (concreteSmallEnvSig1.constInst 1 [] rfl rfl).1

theorem concreteHiddenEqSymmOpaque : concreteSig.unfoldOf 1 = none := rfl

/-- Executable bounded-checker acceptance witnesses (`dCheckFuelBound 3`). -/
theorem concreteCheckerBoundAcceptsEqSymm :
    dCheckFuelBound 3 concreteEnv concreteSig WallMask.li [] 24
      (eqSymmTm (.succ .zero)) (eqSymmTy (.succ .zero)) = true := rfl

theorem concreteCheckerBoundAcceptsEqSubst :
    dCheckFuelBound 3 concreteEnv concreteSig WallMask.li [] 24
      (eqSubstTm (.succ .zero) (.succ .zero)) (eqSubstTy (.succ .zero) (.succ .zero)) = true := rfl

theorem concreteCheckerBoundAcceptsHiddenEqSymm :
    dCheckFuelBound 3 concreteEnv concreteSig WallMask.li [] 12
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

end Dao.Analysis.Logic.XingConsistency
