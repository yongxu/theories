import Dao.Analysis.Logic.XingConsistency.StratifiedModel

/-!
# Universe-Bounded Fuel Checker Consistency for Xing

**Main theorem.** `xingCheckerBoundConsistent`: The universe-bounded fuel checker `dCheckFuelBound 5` rejects every closed term at `descFalse` for all fuel budgets over any `PureLiEnvWf 5` and `PureLiSigWf 5`.

Defines computable universe-bound predicates, proves semantic soundness of `dCheckFuelBound 5`, and establishes Theorem 2a (`xingCheckerBoundConsistent`).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Analysis.Logic.XingConsistency.CheckerBound

open Dao.Core.WenSemantics.XingUnifiedMeta (
  XingLevel evalLevel instLevel levelAt LevelEq LevelListEq
  levelLeq levelIsAlwaysZero levelNeverZero
  instLevelId instLevelComp instLevelEval instLevelZeroPreserved levelAtMap
  levelEqRefl levelEqSymm levelEqTrans levelEqSucc levelEqMax levelEqImax
  levelListEqRefl levelListEqSymm levelListEqTrans levelListEqLen levelListEqAt levelListEqMap
  WallMask wallJoin wallLe wallLeBool wallLeBoolSound
  wallLeRefl wallLeTrans wallLeAntisymm wallLeLi wallLeJoinLeft wallLeJoinRight
  wallJoinLub wallJoinMono wallJoinComm wallJoinAssoc wallJoinLiLeft wallJoinLiRight
  natBle natBlt natEqBool natCmp NatCmp natMax imaxNat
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

/-! ## 7. Checker Consistency (`dCheckFuelBound` and Direct Unmodified `XingDescCheck.dCheckFuel`) -/

/-! ### 7.0 Computable Universe-Bound Predicates and Shared Semantic Combinators -/

/-- Structural Boolean `≤` on `Nat`. -/
def natBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBle a b

theorem evalLevelZeroEq (l : XingLevel) : evalLevelZero l = evalLevel (fun _ => 0) l := rfl

theorem natBleTrue : ∀ {a b : Nat}, natBle a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (natBleTrue (a := a) (b := b) h)

theorem natBleOfLe : ∀ {a b : Nat}, a ≤ b → natBle a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => (Nat.not_succ_le_zero _ h).elim
  | a + 1, b + 1, h => natBleOfLe (a := a) (b := b) (Nat.le_of_succ_le_succ h)

/-- Computable check that every level in `ls` evaluates to `≤ bound` at valuation `0`. -/
def levelsLeZeroBool (bound : Nat) : List XingLevel → Bool
  | [] => true
  | l :: ls => natBle (evalLevelZero l) bound && levelsLeZeroBool bound ls

private theorem levelsLeZeroBoolSound {bound : Nat} :
    ∀ {ls : List XingLevel}, levelsLeZeroBool bound ls = true → levelsLeVal (fun _ => 0) bound ls
  | [], _, _, hm => nomatch hm
  | l :: ls, h, x, hm => by
    have ⟨h1, h2⟩ := boolAndTrue h
    cases hm with
    | head => exact (evalLevelZeroEq l) ▸ natBleTrue h1
    | tail _ hmr => exact levelsLeZeroBoolSound h2 x hmr

theorem levelsLeZeroBoolMono {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {ls : List XingLevel}, levelsLeZeroBool b₁ ls = true → levelsLeZeroBool b₂ ls = true
  | [], _ => rfl
  | _ :: _, h =>
    let ⟨h1, h2⟩ := boolAndTrue h
    boolAndIntro (natBleOfLe (Nat.le_trans (natBleTrue h1) hle)) (levelsLeZeroBoolMono hle h2)

/-- Computable check that every level in a telescope evaluates to `≤ bound` under `val`. -/
def telLevelsLeBool (val : Nat → Nat) (bound : Nat) : List (DTm × XingLevel) → Bool
  | [] => true
  | (_, l) :: rest => natBle (evalLevel val l) bound && telLevelsLeBool val bound rest

private theorem telLevelsLeBoolSound {val : Nat → Nat} {bound : Nat} :
    ∀ {ts : List (DTm × XingLevel)}, telLevelsLeBool val bound ts = true → telLevelsLeVal val bound ts
  | [], _ => trivial
  | (_, _) :: _, h =>
    let ⟨h1, h2⟩ := boolAndTrue h
    ⟨natBleTrue h1, telLevelsLeBoolSound h2⟩

/-- Computable check that every declared field level evaluates to `≤ bound` under `val`. -/
def descFieldLevelsLeBool (val : Nat → Nat) (bound : Nat) : DescField → Bool
  | .plain _ l => natBle (evalLevel val l) bound
  | .recField binders _ => telLevelsLeBool val bound binders

private theorem descFieldLevelsLeBoolSound {val : Nat → Nat} {bound : Nat} :
    ∀ {f : DescField}, descFieldLevelsLeBool val bound f = true → descFieldLevelsLeVal val bound f
  | .plain _ _, h => natBleTrue h
  | .recField _ _, h => telLevelsLeBoolSound h

def descFieldsLevelsLeBool (val : Nat → Nat) (bound : Nat) : List DescField → Bool
  | [] => true
  | f :: fs => descFieldLevelsLeBool val bound f && descFieldsLevelsLeBool val bound fs

private theorem descFieldsLevelsLeBoolSound {val : Nat → Nat} {bound : Nat} :
    ∀ {fs : List DescField}, descFieldsLevelsLeBool val bound fs = true →
      ∀ f, f ∈ fs → descFieldLevelsLeVal val bound f
  | [], _, _, hm => nomatch hm
  | _ :: _, h, _, hm => by
    have ⟨h1, h2⟩ := boolAndTrue h
    cases hm with
    | head => exact descFieldLevelsLeBoolSound h1
    | tail _ hmr => exact descFieldsLevelsLeBoolSound h2 _ hmr

def ctorsLevelsLeBool (val : Nat → Nat) (bound : Nat) : List CtorDesc → Bool
  | [] => true
  | c :: cs => descFieldsLevelsLeBool val bound c.fields && ctorsLevelsLeBool val bound cs

private theorem ctorsLevelsLeBoolSound {val : Nat → Nat} {bound : Nat} :
    ∀ {cs : List CtorDesc}, ctorsLevelsLeBool val bound cs = true →
      ∀ c, c ∈ cs → ∀ f, f ∈ c.fields → descFieldLevelsLeVal val bound f
  | [], _, _, hm => nomatch hm
  | _ :: _, h, _, hm => by
    have ⟨h1, h2⟩ := boolAndTrue h
    cases hm with
    | head => exact descFieldsLevelsLeBoolSound h1
    | tail _ hmr => exact ctorsLevelsLeBoolSound h2 _ hmr

/-- Computable check of `IndInstLevelsOk (fun _ => 0) bound d lvls`. -/
def indInstLevelsOkBool (bound : Nat) (d : IndDesc) (lvls : List XingLevel) : Bool :=
  let subVal : Nat → Nat := fun p => evalLevelZero (levelAt lvls p)
  levelsLeZeroBool bound lvls &&
  natBle (evalLevel subVal d.resultLvl) bound &&
  telLevelsLeBool subVal bound d.params &&
  telLevelsLeBool subVal bound d.indices &&
  ctorsLevelsLeBool subVal bound d.ctors

private theorem indInstLevelsOkBoolSound {bound : Nat} {d : IndDesc} {lvls : List XingLevel}
    (h : indInstLevelsOkBool bound d lvls = true) :
    IndInstLevelsOk (fun _ => 0) bound d lvls := by
  unfold indInstLevelsOkBool at h
  have ⟨h1234, h5⟩ := boolAndTrue h
  have ⟨h123, h4⟩ := boolAndTrue h1234
  have ⟨h12, h3⟩ := boolAndTrue h123
  have ⟨h1, h2⟩ := boolAndTrue h12
  have hsubEq : (fun p => evalLevelZero (levelAt lvls p)) = (fun p => evalLevel (fun _ => 0) (levelAt lvls p)) := by
    funext p; exact evalLevelZeroEq (levelAt lvls p)
  unfold IndInstLevelsOk; dsimp only
  rw [← hsubEq]
  exact ⟨levelsLeZeroBoolSound h1, natBleTrue h2, telLevelsLeBoolSound h3,
         telLevelsLeBoolSound h4, ctorsLevelsLeBoolSound h5⟩

/-- Computable check of `RecInstLevelsOk (fun _ => 0) bound d recLvls`. -/
def recInstLevelsOkBool (bound : Nat) (d : IndDesc) (recLvls : List XingLevel) : Bool :=
  indInstLevelsOkBool bound d (recIndLvls d recLvls) &&
  natBle (evalLevelZero (recMotiveLvl d recLvls)) bound

private theorem recInstLevelsOkBoolSound {bound : Nat} {d : IndDesc} {recLvls : List XingLevel}
    (h : recInstLevelsOkBool bound d recLvls = true) :
    RecInstLevelsOk (fun _ => 0) bound d recLvls := by
  have ⟨h1, h2⟩ := boolAndTrue h
  exact ⟨indInstLevelsOkBoolSound h1, (evalLevelZeroEq _) ▸ natBleTrue h2⟩

/-- Computable check of `IndInstLevelsOk val bound d lvls`. -/
def indInstLevelsOkBoolVal (val : Nat → Nat) (bound : Nat) (d : IndDesc) (lvls : List XingLevel) : Bool :=
  let subVal : Nat → Nat := fun p => evalLevel val (levelAt lvls p)
  lvls.all (fun l => natBle (evalLevel val l) bound) &&
  natBle (evalLevel subVal d.resultLvl) bound &&
  telLevelsLeBool subVal bound d.params &&
  telLevelsLeBool subVal bound d.indices &&
  ctorsLevelsLeBool subVal bound d.ctors

private theorem indInstLevelsOkBoolValSound {val : Nat → Nat} {bound : Nat} {d : IndDesc}
    {lvls : List XingLevel} (h : indInstLevelsOkBoolVal val bound d lvls = true) :
    IndInstLevelsOk val bound d lvls := by
  unfold indInstLevelsOkBoolVal at h
  have ⟨h1234, h5⟩ := boolAndTrue h
  have ⟨h123, h4⟩ := boolAndTrue h1234
  have ⟨h12, h3⟩ := boolAndTrue h123
  have ⟨h1, h2⟩ := boolAndTrue h12
  exact ⟨fun l hl => natBleTrue (List.all_eq_true.mp h1 l hl), natBleTrue h2,
         telLevelsLeBoolSound h3, telLevelsLeBoolSound h4, ctorsLevelsLeBoolSound h5⟩

/-- Computable check of `RecInstLevelsOk val bound d recLvls`. -/
def recInstLevelsOkBoolVal (val : Nat → Nat) (bound : Nat) (d : IndDesc) (recLvls : List XingLevel) : Bool :=
  indInstLevelsOkBoolVal val bound d (recIndLvls d recLvls) &&
  natBle (evalLevel val (recMotiveLvl d recLvls)) bound

private theorem recInstLevelsOkBoolValSound {val : Nat → Nat} {bound : Nat} {d : IndDesc}
    {recLvls : List XingLevel} (h : recInstLevelsOkBoolVal val bound d recLvls = true) :
    RecInstLevelsOk val bound d recLvls := by
  have ⟨h1, h2⟩ := boolAndTrue h
  exact ⟨indInstLevelsOkBoolValSound h1, natBleTrue h2⟩

/-- One step of the computable `TmInstOk` check, parameterized by a constant-instantiation checker. -/
def tmInstOkBoolStep (constOk : (Nat → Nat) → Nat → List XingLevel → Bool)
    (env : DescIndEnv) (val : Nat → Nat) (bound : Nat) : DTm → Bool
  | .var _ => true
  | .sort l => natBle (evalLevel val (.succ l)) bound
  | .ind tag ls =>
    ls.all (fun l => natBle (evalLevel val l) bound) &&
    (match env tag with | none => true | some d => indInstLevelsOkBoolVal val bound d ls)
  | .ctor tag _ ls =>
    ls.all (fun l => natBle (evalLevel val l) bound) &&
    (match env tag with | none => true | some d => indInstLevelsOkBoolVal val bound d ls)
  | .recTm tag ls =>
    ls.all (fun l => natBle (evalLevel val l) bound) &&
    (match env tag with | none => true | some d => recInstLevelsOkBoolVal val bound d ls)
  | .const id ls => constOk val id ls
  | .pi d c => tmInstOkBoolStep constOk env val bound d && tmInstOkBoolStep constOk env val bound c
  | .lam d b => tmInstOkBoolStep constOk env val bound d && tmInstOkBoolStep constOk env val bound b
  | .app f a => tmInstOkBoolStep constOk env val bound f && tmInstOkBoolStep constOk env val bound a
  | .letBind ty v b =>
    tmInstOkBoolStep constOk env val bound ty &&
    tmInstOkBoolStep constOk env val bound v &&
    tmInstOkBoolStep constOk env val bound b
  | .fix ty b => tmInstOkBoolStep constOk env val bound ty && tmInstOkBoolStep constOk env val bound b

private theorem tmInstOkBoolStepSound {env : DescIndEnv} {sig : DSig} {bound : Nat}
    {constOk : (Nat → Nat) → Nat → List XingLevel → Bool}
    (hConst : ∀ val id ls, constOk val id ls = true →
      TmInstOk env sig val bound (.const id ls)) :
    ∀ {val : Nat → Nat} {t : DTm},
      tmInstOkBoolStep constOk env val bound t = true → TmInstOk env sig val bound t
  | _, .var k, _ => .var k
  | _, .sort l, h => .sort l (natBleTrue h)
  | _, .ind tag ls, h => by
    have ⟨h1, h2⟩ := boolAndTrue h
    refine .ind tag ls (fun l hl => natBleTrue (List.all_eq_true.mp h1 l hl)) (fun d hd => ?_)
    rw [hd] at h2; exact indInstLevelsOkBoolValSound h2
  | _, .ctor tag ci ls, h => by
    have ⟨h1, h2⟩ := boolAndTrue h
    refine .ctor tag ci ls (fun l hl => natBleTrue (List.all_eq_true.mp h1 l hl)) (fun d hd => ?_)
    rw [hd] at h2; exact indInstLevelsOkBoolValSound h2
  | _, .recTm tag ls, h => by
    have ⟨h1, h2⟩ := boolAndTrue h
    refine .recTm tag ls (fun l hl => natBleTrue (List.all_eq_true.mp h1 l hl)) (fun d hd => ?_)
    rw [hd] at h2; exact recInstLevelsOkBoolValSound h2
  | _, .const id ls, h => hConst _ id ls h
  | _, .pi _ _, h =>
    let ⟨h1, h2⟩ := boolAndTrue h
    .pi (tmInstOkBoolStepSound hConst h1) (tmInstOkBoolStepSound hConst h2)
  | _, .lam _ _, h =>
    let ⟨h1, h2⟩ := boolAndTrue h
    .lam (tmInstOkBoolStepSound hConst h1) (tmInstOkBoolStepSound hConst h2)
  | _, .app _ _, h =>
    let ⟨h1, h2⟩ := boolAndTrue h
    .app (tmInstOkBoolStepSound hConst h1) (tmInstOkBoolStepSound hConst h2)
  | _, .letBind _ _ _, h =>
    let ⟨h12, h3⟩ := boolAndTrue h
    let ⟨h1, h2⟩ := boolAndTrue h12
    .letBind (tmInstOkBoolStepSound hConst h1) (tmInstOkBoolStepSound hConst h2) (tmInstOkBoolStepSound hConst h3)
  | _, .fix _ _, h =>
    let ⟨h1, h2⟩ := boolAndTrue h
    .fix (tmInstOkBoolStepSound hConst h1) (tmInstOkBoolStepSound hConst h2)

/-- Computable fuel-bounded check of `TmInstOk env sig val bound t`. -/
def tmInstOkBool (env : DescIndEnv) (sig : DSig) (bound : Nat) : Nat → (Nat → Nat) → DTm → Bool
  | 0, val, t => tmInstOkBoolStep (fun _ _ _ => false) env val bound t
  | cFuel + 1, val, t =>
    tmInstOkBoolStep (fun v id ls =>
      let subVal : Nat → Nat := fun p => evalLevel v (levelAt ls p)
      ls.all (fun l => natBle (evalLevel v l) bound) &&
      (match sig.tyOf id with | none => true | some ty => tmInstOkBool env sig bound cFuel subVal ty) &&
      (match sig.defOf id with | none => true | some body => tmInstOkBool env sig bound cFuel subVal body))
      env val bound t

private theorem tmInstOkBoolSound {env : DescIndEnv} {sig : DSig} {bound : Nat} :
    ∀ {cFuel : Nat} {val : Nat → Nat} {t : DTm},
      tmInstOkBool env sig bound cFuel val t = true → TmInstOk env sig val bound t
  | 0, _, _, h =>
    tmInstOkBoolStepSound (fun _ _ _ hc => Bool.noConfusion hc) h
  | cFuel + 1, _, _, h =>
    tmInstOkBoolStepSound (fun v id ls hc => by
      have ⟨h12, h3⟩ := boolAndTrue hc
      have ⟨h1, h2⟩ := boolAndTrue h12
      refine .const id ls (fun l hl => natBleTrue (List.all_eq_true.mp h1 l hl))
        (fun ty hty => ?_) (fun body hdef => ?_)
      · rw [hty] at h2; exact tmInstOkBoolSound h2
      · rw [hdef] at h3; exact tmInstOkBoolSound h3) h

/-- Computable check of `ConstInstLevelsOk (fun _ => 0) bound env sig id ls`. -/
def constInstLevelsOkBool (bound : Nat) (env : DescIndEnv) (sig : DSig) (cFuel : Nat) (id : Nat)
    (ls : List XingLevel) : Bool :=
  let subVal : Nat → Nat := fun p => evalLevelZero (levelAt ls p)
  levelsLeZeroBool bound ls &&
  (match sig.tyOf id with | none => true | some ty => tmInstOkBool env sig bound cFuel subVal ty) &&
  (match sig.defOf id with | none => true | some body => tmInstOkBool env sig bound cFuel subVal body)

theorem constInstLevelsOkBoolSound {bound : Nat} {env : DescIndEnv} {sig : DSig}
    {cFuel id : Nat} {ls : List XingLevel}
    (h : constInstLevelsOkBool bound env sig cFuel id ls = true) :
    ConstInstLevelsOk (fun _ => 0) bound env sig id ls := by
  unfold constInstLevelsOkBool at h
  have ⟨h12, h3⟩ := boolAndTrue h
  have ⟨h1, h2⟩ := boolAndTrue h12
  have hsubEq : (fun p => evalLevelZero (levelAt ls p)) = (fun p => evalLevel (fun _ => 0) (levelAt ls p)) := by
    funext p; exact evalLevelZeroEq (levelAt ls p)
  unfold ConstInstLevelsOk; dsimp only
  rw [← hsubEq]
  refine ⟨levelsLeZeroBoolSound h1, fun ty hty => ?_, fun body hdef => ?_⟩
  · rw [hty] at h2; exact tmInstOkBoolSound h2
  · rw [hdef] at h3; exact tmInstOkBoolSound h3

/-- Shared semantic soundness of `dConvType` over any `SemTables` `T` at valuation `0`. -/
private theorem dConvTypeSoundSem {T : SemTables} {Γ : List DCtxEntry}
    {sortF : DTm → Option XingLevel} {convF : DTm → DTm → DTm → Bool}
    (hSort : ∀ X l, sortF X = some l →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ X ∈ zU (evalLevel (fun _ => 0) l))
    (hConv : ∀ a b ty,
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a ∈ semTm T (fun _ => 0) ρ ty) →
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ b ∈ semTm T (fun _ => 0) ρ ty) →
      convF a b ty = true →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a = semTm T (fun _ => 0) ρ b)
    {A B : DTm} (h : dConvType sortF convF A B = true) :
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ A = semTm T (fun _ => 0) ρ B := by
  unfold dConvType at h
  cases heq : dTmEqBool A B with
  | true =>
    rw [dTmEqBoolSound heq]; intro _ _; rfl
  | false =>
    rw [heq] at h; dsimp only at h
    have hFallback :
        (match sortF A, sortF B with
         | some lA, some lB =>
           match levelEqDec lA lB with
           | true => convF A B (.sort lB)
           | false => false
         | _, _ => false) = true →
        ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ A = semTm T (fun _ => 0) ρ B := by
      intro hf
      cases hsA : sortF A with
      | none => rw [hsA] at hf; exact Bool.noConfusion hf
      | some lA =>
        cases hsB : sortF B with
        | none => rw [hsA, hsB] at hf; exact Bool.noConfusion hf
        | some lB =>
          rw [hsA, hsB] at hf; dsimp only at hf
          cases hl : levelEqDec lA lB with
          | false => rw [hl] at hf; exact Bool.noConfusion hf
          | true =>
            rw [hl] at hf; dsimp only at hf
            have hLvl : evalLevel (fun _ => 0) lA = evalLevel (fun _ => 0) lB :=
              levelEqDecSound hl (fun _ => 0)
            exact hConv A B (.sort lB)
              (fun ρ hsat => by change semTm T (fun _ => 0) ρ A ∈ zU (evalLevel (fun _ => 0) lB); rw [← hLvl]; exact hSort A lA hsA ρ hsat)
              (fun ρ hsat => hSort B lB hsB ρ hsat) hf
    cases A with
    | sort l₁ =>
      cases B with
      | sort l₂ =>
        dsimp only at h
        intro _ _
        exact congrArg zU (levelEqDecSound h (fun _ => 0))
      | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
      | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hFallback h
    | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
    | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hFallback h

/-- Shared semantic soundness of `dWhnfToPi` over any `SemTables` `T` at valuation `0`. -/
private theorem dWhnfToPiSoundSem {T : SemTables} {Γ : List DCtxEntry}
    {sortF : DTm → Option XingLevel} {whnfF : DTm → DTm → Option DTm}
    (hSort : ∀ X l, sortF X = some l →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ X ∈ zU (evalLevel (fun _ => 0) l))
    (hWhnf : ∀ t ty t',
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t ∈ semTm T (fun _ => 0) ρ ty) →
      whnfF t ty = some t' →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t = semTm T (fun _ => 0) ρ t')
    {U dom cod : DTm} (h : dWhnfToPi sortF whnfF U = some (dom, cod)) :
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
      semTm T (fun _ => 0) ρ U = zPi (semTm T (fun _ => 0) ρ dom) (fun a => semTm T (fun _ => 0) (a :: ρ) cod) := by
  have hNonPi : ∀ {V : DTm},
      (match sortF V with
       | none => none
       | some lT =>
         match whnfF V (.sort lT) with
         | some (.pi d c) => some (d, c)
         | _ => none) = some (dom, cod) →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
        semTm T (fun _ => 0) ρ V = zPi (semTm T (fun _ => 0) ρ dom) (fun a => semTm T (fun _ => 0) (a :: ρ) cod) := by
    intro V hV
    cases hs : sortF V with
    | none => rw [hs] at hV; cases hV
    | some lT =>
      rw [hs] at hV; dsimp only at hV
      cases hw : whnfF V (.sort lT) with
      | none => rw [hw] at hV; cases hV
      | some wT =>
        rw [hw] at hV
        cases wT with
        | pi d c =>
          cases Option.some.inj hV
          exact hWhnf V (.sort lT) (.pi dom cod) (fun ρ hsat => hSort V lT hs ρ hsat) hw
        | var _ | sort _ | const _ _ | ind _ _ | lam _ _ | app _ _
        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => cases hV
  cases U with
  | pi d c =>
    cases Option.some.inj h
    intro _ _; rfl
  | var _ | sort _ | const _ _ | ind _ _ | lam _ _ | app _ _
  | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
    exact hNonPi h

/-- Shared semantic soundness of `dCheckConvSpine` over any `SemTables` `T` at valuation `0`. -/
private theorem dCheckConvSpineSoundSem {T : SemTables} {Γ : List DCtxEntry}
    {sortF : DTm → Option XingLevel} {whnfF : DTm → DTm → Option DTm}
    {checkF : DTm → DTm → Bool} {convF : DTm → DTm → DTm → Bool}
    (hSort : ∀ X l, sortF X = some l →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ X ∈ zU (evalLevel (fun _ => 0) l))
    (hWhnf : ∀ t ty t',
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t ∈ semTm T (fun _ => 0) ρ ty) →
      whnfF t ty = some t' →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t = semTm T (fun _ => 0) ρ t')
    (hCheck : ∀ t ty, checkF t ty = true →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t ∈ semTm T (fun _ => 0) ρ ty)
    (hConv : ∀ a b ty,
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a ∈ semTm T (fun _ => 0) ρ ty) →
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ b ∈ semTm T (fun _ => 0) ρ ty) →
      convF a b ty = true →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a = semTm T (fun _ => 0) ρ b) :
    ∀ {f₁ f₂ fTy : DTm} {sp₁ sp₂ : List DTm} {U : DTm},
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
        semTm T (fun _ => 0) ρ f₁ = semTm T (fun _ => 0) ρ f₂ ∧
        semTm T (fun _ => 0) ρ f₁ ∈ semTm T (fun _ => 0) ρ fTy) →
      dCheckConvSpine sortF whnfF checkF convF f₁ f₂ fTy sp₁ sp₂ U = true →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
        semTm T (fun _ => 0) ρ (appList f₁ sp₁) = semTm T (fun _ => 0) ρ (appList f₂ sp₂) ∧
        semTm T (fun _ => 0) ρ (appList f₁ sp₁) ∈ semTm T (fun _ => 0) ρ U := by
  intro f₁ f₂ fTy sp₁ sp₂ U
  induction sp₁ generalizing f₁ f₂ fTy sp₂ with
  | nil =>
    intro hf h ρ hsat
    cases sp₂ with
    | nil =>
      have hTyEq := dConvTypeSoundSem hSort hConv h ρ hsat
      exact ⟨(hf ρ hsat).1, hTyEq ▸ (hf ρ hsat).2⟩
    | cons _ _ => exact Bool.noConfusion h
  | cons a₁ rest₁ ih =>
    intro hf h
    cases sp₂ with
    | nil => exact Bool.noConfusion h
    | cons a₂ rest₂ =>
      unfold dCheckConvSpine at h
      cases hpi : dWhnfToPi sortF whnfF fTy with
      | none => rw [hpi] at h; exact Bool.noConfusion h
      | some dc =>
        cases dc with
        | mk dom cod =>
          rw [hpi] at h; dsimp only at h
          cases hchk : checkF a₁ dom && checkF a₂ dom && convF a₁ a₂ dom with
          | false => rw [hchk] at h; exact Bool.noConfusion h
          | true =>
            rw [hchk] at h; dsimp only at h
            have ⟨h12, hEqB⟩ := boolAndTrue hchk
            have ⟨hC1, hC2⟩ := boolAndTrue h12
            have hPiEq := dWhnfToPiSoundSem hSort hWhnf hpi
            have ha₁ := hCheck a₁ dom hC1
            have ha₂ := hCheck a₂ dom hC2
            have hEqA := hConv a₁ a₂ dom ha₁ ha₂ hEqB
            refine ih (f₁ := .app f₁ a₁) (f₂ := .app f₂ a₂) (fTy := substTop a₁ cod) (sp₂ := rest₂) ?_ h
            intro ρ hsat
            have ⟨hfEq, hfMem⟩ := hf ρ hsat
            have hMemPi : semTm T (fun _ => 0) ρ f₁ ∈
                zPi (semTm T (fun _ => 0) ρ dom) (fun a => semTm T (fun _ => 0) (a :: ρ) cod) :=
              hPiEq ρ hsat ▸ hfMem
            refine ⟨by change zApp _ _ = zApp _ _; rw [hfEq, hEqA ρ hsat], ?_⟩
            rw [semTmSubstTop]
            exact zApp_mem hMemPi (ha₁ ρ hsat)

/-! ### 7.1 Universe-Bounded Fuel Checker (`dCheckFuelBound 5`) and Theorem 2a -/

mutual
  /-- Universe-bounded bidirectional type inference matching `XingDescCheck.dInferFuel` with
      explicit `≤ bound` gates on `sort`, `const`, `ind`, `ctor`, and `recTm`. -/
  def dInferFuelBound (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → Option DTm
    | 0, _ => none
    | _ + 1, .var k => lookupTy Γ k
    | _ + 1, .sort l =>
      if natBle (evalLevelZero (.succ l)) bound then some (.sort (.succ l)) else none
    | fuel + 1, .const id ls =>
      match sig.tyOf id with
      | none => none
      | some ty =>
        match natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) w &&
            constInstLevelsOkBool bound env sig fuel id ls with
        | true => some (instUnivTm (levelAt ls) ty)
        | false => none
    | _ + 1, .ind tag lvls =>
      match env tag with
      | none => none
      | some d =>
        match natEqBool lvls.length d.univParams && indInstLevelsOkBool bound d lvls with
        | true => some (indArity d lvls)
        | false => none
    | fuel + 1, .pi A B =>
      match dSortOfFuelBound bound env sig w Γ fuel A with
      | none => none
      | some l₁ =>
        match dSortOfFuelBound bound env sig w (.bind A :: Γ) fuel B with
        | none => none
        | some l₂ => some (.sort (.imax l₁ l₂))
    | fuel + 1, .lam A body =>
      match dSortOfFuelBound bound env sig w Γ fuel A with
      | none => none
      | some _ =>
        match dInferFuelBound bound env sig w (.bind A :: Γ) fuel body with
        | none => none
        | some B => some (.pi A B)
    | fuel + 1, .app fn arg =>
      match dInferFuelBound bound env sig w Γ fuel fn with
      | none => none
      | some fty =>
        match dWhnfToPi (dSortOfFuelBound bound env sig w Γ fuel) (dWhnfFuelBound bound env sig w Γ fuel) fty with
        | none => none
        | some (A, B) =>
          match dCheckFuelBoundCore bound env sig w Γ fuel arg A with
          | true => some (substTop arg B)
          | false => none
    | fuel + 1, .letBind ty val body =>
      match dSortOfFuelBound bound env sig w Γ fuel ty with
      | none => none
      | some _ =>
        match dCheckFuelBoundCore bound env sig w Γ fuel val ty with
        | false => none
        | true =>
          match dInferFuelBound bound env sig w (.defn ty val :: Γ) fuel body with
          | none => none
          | some B => some (substTop val B)
    | fuel + 1, .fix ty body =>
      match w.yun with
      | false => none
      | true =>
        match dSortOfFuelBound bound env sig w Γ fuel ty with
        | none => none
        | some _ =>
          match dCheckFuelBoundCore bound env sig w (.bind ty :: Γ) fuel body (shift 1 0 ty) with
          | true => some ty
          | false => none
    | _ + 1, .ctor tag ci lvls =>
      match env tag with
      | none => none
      | some d =>
        match getCtorDesc d.ctors ci with
        | none => none
        | some c =>
          match natEqBool lvls.length d.univParams && indInstLevelsOkBool bound d lvls with
          | true => some (ctorType tag d c lvls)
          | false => none
    | _ + 1, .recTm tag recLvls =>
      match env tag with
      | none => none
      | some d =>
        match natEqBool recLvls.length (recLevelArity d) && recInstLevelsOkBool bound d recLvls with
        | true => some (recType tag d recLvls)
        | false => none

  /-- Universe-bounded sort inference (`Γ ⊢ t : Sort l` with `evalLevelZero l ≤ bound`). -/
  def dSortOfFuelBound (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → Option XingLevel
    | 0, _ => none
    | _ + 1, .sort l =>
      if natBle (evalLevelZero (.succ l)) bound then some (.succ l) else none
    | fuel + 1, t =>
      match dInferFuelBound bound env sig w Γ fuel t with
      | none => none
      | some ty =>
        match ty with
        | .sort l => if natBle (evalLevelZero l) bound then some l else none
        | _ =>
          match dSortOfFuelBound bound env sig w Γ fuel ty with
          | none => none
          | some lTy =>
            match dWhnfFuelBound bound env sig w Γ fuel ty (.sort lTy) with
            | some (.sort l) => if natBle (evalLevelZero l) bound then some l else none
            | _ => none

  /-- Universe-bounded core checker matching `XingDescCheck.dCheckFuel`. -/
  def dCheckFuelBoundCore (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → DTm → Bool
    | 0, _, _ => false
    | fuel + 1, .lam A body, T =>
      match dSortOfFuelBound bound env sig w Γ fuel A with
      | none => false
      | some lA =>
        match dWhnfToPi (dSortOfFuelBound bound env sig w Γ fuel) (dWhnfFuelBound bound env sig w Γ fuel) T with
        | none => false
        | some (dom, cod) =>
          match dTmEqBool A dom with
          | true => dCheckFuelBoundCore bound env sig w (.bind A :: Γ) fuel body cod
          | false =>
            match dSortOfFuelBound bound env sig w Γ fuel dom with
            | none => false
            | some lD =>
              match levelEqDec lA lD with
              | false => false
              | true =>
                match dConvFuelBound bound env sig w Γ fuel A dom (.sort lA) with
                | false => false
                | true => dCheckFuelBoundCore bound env sig w (.bind A :: Γ) fuel body cod
    | fuel + 1, .letBind ty val body, T =>
      match dSortOfFuelBound bound env sig w Γ fuel ty with
      | none => false
      | some _ =>
        match dCheckFuelBoundCore bound env sig w Γ fuel val ty with
        | false => false
        | true => dCheckFuelBoundCore bound env sig w (.defn ty val :: Γ) fuel body (shift 1 0 T)
    | fuel + 1, t, T =>
      match dInferFuelBound bound env sig w Γ fuel t with
      | none => false
      | some A =>
        dConvType (dSortOfFuelBound bound env sig w Γ fuel) (dConvFuelBound bound env sig w Γ fuel) A T

  /-- Universe-bounded type-directed WHNF matching `XingDescCheck.dWhnfFuel`. -/
  def dWhnfFuelBound (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → DTm → Option DTm
    | 0, t, _ => some t
    | fuel + 1, .var k, T =>
      match lookupVal Γ k with
      | some v => dWhnfFuelBound bound env sig w Γ fuel v T
      | none => some (.var k)
    | fuel + 1, .const id ls, T =>
      match sig.tyOf id, sig.unfoldOf id with
      | some _, some body =>
        if natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) w &&
            constInstLevelsOkBool bound env sig fuel id ls then
          dWhnfFuelBound bound env sig w Γ fuel (instUnivTm (levelAt ls) body) T
        else some (.const id ls)
      | _, _ => some (.const id ls)
    | fuel + 1, .letBind _ val body, T =>
      dWhnfFuelBound bound env sig w Γ fuel (substTop val body) T
    | fuel + 1, .app fn arg, T =>
      match fn with
      | .lam A body =>
        match dSortOfFuelBound bound env sig w Γ fuel A with
        | none => some (.app (.lam A body) arg)
        | some _ =>
          match dInferFuelBound bound env sig w (.bind A :: Γ) fuel body with
          | none => some (.app (.lam A body) arg)
          | some B =>
            match dCheckFuelBoundCore bound env sig w Γ fuel arg A with
            | false => some (.app (.lam A body) arg)
            | true =>
              match dConvType (dSortOfFuelBound bound env sig w Γ fuel)
                  (dConvFuelBound bound env sig w Γ fuel) (substTop arg B) T with
              | false => some (.app (.lam A body) arg)
              | true => dWhnfFuelBound bound env sig w Γ fuel (substTop arg body) T
      | _ =>
        let tryIota : Option DTm :=
          match unappDTm (.app fn arg) with
          | (.recTm tag recLvls, spine) =>
            match env tag with
            | none => some (.app fn arg)
            | some d =>
              let P := d.params.length
              let C := d.ctors.length
              let M := d.indices.length
              match natEqBool recLvls.length (recLevelArity d) &&
                  recInstLevelsOkBool bound d recLvls &&
                  natEqBool spine.length (P + 1 + C + M + 1) with
              | false => some (.app fn arg)
              | true =>
                let params := listTake P spine
                let motive := getTmOrSort0 spine P
                let minors := listTake C (listDropDTm (P + 1) spine)
                let major := getTmOrSort0 spine (P + 1 + C + M)
                match dInferFuelBound bound env sig w Γ fuel major with
                | none => some (.app fn arg)
                | some majTy =>
                  match dWhnfFuelBound bound env sig w Γ fuel major majTy with
                  | none => some (.app fn arg)
                  | some majW =>
                    match unappDTm majW with
                    | (.ctor tag' ci _, cargs) =>
                      match natEqBool tag tag' with
                      | false => some (.app fn arg)
                      | true =>
                        match getCtorDesc d.ctors ci with
                        | none => some (.app fn arg)
                        | some c =>
                          match natEqBool cargs.length (P + c.fields.length) with
                          | false => some (.app fn arg)
                          | true =>
                            let fields := listDropDTm P cargs
                            let indLvls := recIndLvls d recLvls
                            let canIdxs := instRetIndices indLvls c params fields
                            let canCtor := appList (.ctor tag ci indLvls) (params ++ fields)
                            let canSpine := params ++ [motive] ++ minors ++ canIdxs ++ [canCtor]
                            let lhsCan := appList (.recTm tag recLvls) canSpine
                            let retTy := appList motive (canIdxs ++ [canCtor])
                            let rhs := iotaRhs tag ci d c recLvls params motive minors fields
                            match dSortOfFuelBound bound env sig w Γ fuel retTy with
                            | none => some (.app fn arg)
                            | some _ =>
                              match dCheckFuelBoundCore bound env sig w Γ fuel lhsCan retTy &&
                                  dCheckFuelBoundCore bound env sig w Γ fuel rhs retTy &&
                                  dConvType (dSortOfFuelBound bound env sig w Γ fuel)
                                    (dConvFuelBound bound env sig w Γ fuel) retTy T with
                              | false => some (.app fn arg)
                              | true =>
                                match dTmEqBool (.app fn arg) lhsCan ||
                                    dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                                      (dWhnfFuelBound bound env sig w Γ fuel)
                                      (dCheckFuelBoundCore bound env sig w Γ fuel)
                                      (dConvFuelBound bound env sig w Γ fuel)
                                      (.recTm tag recLvls) (.recTm tag recLvls)
                                      (recType tag d recLvls) spine canSpine T with
                                | true => dWhnfFuelBound bound env sig w Γ fuel rhs T
                                | false => some (.app fn arg)
                    | _ => some (.app fn arg)
          | _ => some (.app fn arg)
        match dInferFuelBound bound env sig w Γ fuel fn with
        | none => tryIota
        | some fty =>
          match dWhnfFuelBound bound env sig w Γ fuel fn fty with
          | none => tryIota
          | some fn' =>
            match dTmEqBool fn fn' with
            | true => tryIota
            | false =>
              match dWhnfToPi (dSortOfFuelBound bound env sig w Γ fuel)
                  (dWhnfFuelBound bound env sig w Γ fuel) fty with
              | none => tryIota
              | some (A, B) =>
                match dCheckFuelBoundCore bound env sig w Γ fuel arg A &&
                    dConvType (dSortOfFuelBound bound env sig w Γ fuel)
                      (dConvFuelBound bound env sig w Γ fuel) (substTop arg B) T with
                | true => dWhnfFuelBound bound env sig w Γ fuel (.app fn' arg) T
                | false => tryIota
    | _ + 1, t, _ => some t

  /-- Universe-bounded typed conversion checker matching `XingDescCheck.dConvFuel`. -/
  def dConvFuelBound (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → DTm → DTm → Bool
    | 0, _, _, _ => false
    | fuel + 1, a, b, T =>
      match dTmEqBool a b with
      | true => true
      | false =>
        let lazyDeltaOk : Bool :=
          match unappDTm a, unappDTm b with
          | (.const id₁ ls₁, sp₁), (.const id₂ ls₂, sp₂) =>
            match natEqBool id₁ id₂ with
            | false => false
            | true =>
              match sig.tyOf id₁ with
              | none => false
              | some ty =>
                match natEqBool ls₁.length (sig.arity id₁) &&
                    wallLeBool (sig.wallOf id₁) w &&
                    constInstLevelsOkBool bound env sig fuel id₁ ls₁ &&
                    levelListEqDec ls₁ ls₂ with
                | false => false
                | true =>
                  dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                    (dWhnfFuelBound bound env sig w Γ fuel)
                    (dCheckFuelBoundCore bound env sig w Γ fuel)
                    (dConvFuelBound bound env sig w Γ fuel)
                    (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) ty) sp₁ sp₂ T
          | _, _ => false
        match lazyDeltaOk with
        | true => true
        | false =>
          match dWhnfFuelBound bound env sig w Γ fuel a T, dWhnfFuelBound bound env sig w Γ fuel b T with
          | some aW, some bW =>
            match dTmEqBool aW bW with
            | true => true
            | false =>
              let hasLam : Bool :=
                match aW, bW with
                | .lam _ _, _ => true
                | _, .lam _ _ => true
                | _, _ => false
              match hasLam with
              | true =>
                match dWhnfToPi (dSortOfFuelBound bound env sig w Γ fuel)
                    (dWhnfFuelBound bound env sig w Γ fuel) T with
                | none => false
                | some (dom, cod) =>
                  dConvFuelBound bound env sig w (.bind dom :: Γ) fuel
                    (.app (shift 1 0 aW) (.var 0)) (.app (shift 1 0 bW) (.var 0)) cod
              | false =>
                match aW, bW with
                | .sort l₁, .sort l₂ =>
                  levelEqDec l₁ l₂ &&
                    dConvType (dSortOfFuelBound bound env sig w Γ fuel)
                      (dConvFuelBound bound env sig w Γ fuel) (.sort (.succ l₁)) T
                | .pi A₁ B₁, .pi A₂ B₂ =>
                  match dSortOfFuelBound bound env sig w Γ fuel A₁,
                        dSortOfFuelBound bound env sig w Γ fuel A₂ with
                  | some l₁, some l₁' =>
                    match levelEqDec l₁ l₁' && dConvFuelBound bound env sig w Γ fuel A₁ A₂ (.sort l₁) with
                    | false => false
                    | true =>
                      match dSortOfFuelBound bound env sig w (.bind A₁ :: Γ) fuel B₁,
                            dSortOfFuelBound bound env sig w (.bind A₁ :: Γ) fuel B₂ with
                      | some l₂, some l₂' =>
                        levelEqDec l₂ l₂' &&
                          dConvFuelBound bound env sig w (.bind A₁ :: Γ) fuel B₁ B₂ (.sort l₂) &&
                          dConvType (dSortOfFuelBound bound env sig w Γ fuel)
                            (dConvFuelBound bound env sig w Γ fuel) (.sort (.imax l₁ l₂)) T
                      | _, _ => false
                  | _, _ => false
                | .fix ty₁ b₁, .fix ty₂ b₂ =>
                  match w.yun with
                  | false => false
                  | true =>
                    match dSortOfFuelBound bound env sig w Γ fuel ty₁,
                          dSortOfFuelBound bound env sig w Γ fuel ty₂ with
                    | some l₁, some l₂ =>
                      levelEqDec l₁ l₂ &&
                        dConvFuelBound bound env sig w Γ fuel ty₁ ty₂ (.sort l₁) &&
                        dCheckFuelBoundCore bound env sig w (.bind ty₁ :: Γ) fuel b₁ (shift 1 0 ty₁) &&
                        dCheckFuelBoundCore bound env sig w (.bind ty₁ :: Γ) fuel b₂ (shift 1 0 ty₁) &&
                        dConvFuelBound bound env sig w (.bind ty₁ :: Γ) fuel b₁ b₂ (shift 1 0 ty₁) &&
                        dConvType (dSortOfFuelBound bound env sig w Γ fuel)
                          (dConvFuelBound bound env sig w Γ fuel) ty₁ T
                    | _, _ => false
                | _, _ =>
                  match unappDTm aW, unappDTm bW with
                  | (.var k₁, sp₁), (.var k₂, sp₂) =>
                    match natEqBool k₁ k₂ with
                    | false => false
                    | true =>
                      match lookupTy Γ k₁ with
                      | none => false
                      | some hTy =>
                        dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                          (dWhnfFuelBound bound env sig w Γ fuel)
                          (dCheckFuelBoundCore bound env sig w Γ fuel)
                          (dConvFuelBound bound env sig w Γ fuel)
                          (.var k₁) (.var k₁) hTy sp₁ sp₂ T
                  | (.const id₁ ls₁, sp₁), (.const id₂ ls₂, sp₂) =>
                    match natEqBool id₁ id₂ with
                    | false => false
                    | true =>
                      match sig.tyOf id₁ with
                      | none => false
                      | some ty =>
                        match natEqBool ls₁.length (sig.arity id₁) &&
                            wallLeBool (sig.wallOf id₁) w &&
                            constInstLevelsOkBool bound env sig fuel id₁ ls₁ &&
                            levelListEqDec ls₁ ls₂ with
                        | false => false
                        | true =>
                          dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                            (dWhnfFuelBound bound env sig w Γ fuel)
                            (dCheckFuelBoundCore bound env sig w Γ fuel)
                            (dConvFuelBound bound env sig w Γ fuel)
                            (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) ty) sp₁ sp₂ T
                  | (.ind t₁ ls₁, sp₁), (.ind t₂ ls₂, sp₂) =>
                    match natEqBool t₁ t₂ with
                    | false => false
                    | true =>
                      match env t₁ with
                      | none => false
                      | some d =>
                        match natEqBool ls₁.length d.univParams &&
                            indInstLevelsOkBool bound d ls₁ &&
                            levelListEqDec ls₁ ls₂ with
                        | false => false
                        | true =>
                          dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                            (dWhnfFuelBound bound env sig w Γ fuel)
                            (dCheckFuelBoundCore bound env sig w Γ fuel)
                            (dConvFuelBound bound env sig w Γ fuel)
                            (.ind t₁ ls₁) (.ind t₁ ls₂) (indArity d ls₁) sp₁ sp₂ T
                  | (.ctor t₁ c₁ ls₁, sp₁), (.ctor t₂ c₂ ls₂, sp₂) =>
                    match natEqBool t₁ t₂ && natEqBool c₁ c₂ with
                    | false => false
                    | true =>
                      match env t₁ with
                      | none => false
                      | some d =>
                        match getCtorDesc d.ctors c₁ with
                        | none => false
                        | some c =>
                          match natEqBool ls₁.length d.univParams &&
                              indInstLevelsOkBool bound d ls₁ &&
                              levelListEqDec ls₁ ls₂ with
                          | false => false
                          | true =>
                            dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                              (dWhnfFuelBound bound env sig w Γ fuel)
                              (dCheckFuelBoundCore bound env sig w Γ fuel)
                              (dConvFuelBound bound env sig w Γ fuel)
                              (.ctor t₁ c₁ ls₁) (.ctor t₁ c₁ ls₂) (ctorType t₁ d c ls₁) sp₁ sp₂ T
                  | (.recTm t₁ ls₁, sp₁), (.recTm t₂ ls₂, sp₂) =>
                    match natEqBool t₁ t₂ with
                    | false => false
                    | true =>
                      match env t₁ with
                      | none => false
                      | some d =>
                        match natEqBool ls₁.length (recLevelArity d) &&
                            recInstLevelsOkBool bound d ls₁ &&
                            levelListEqDec ls₁ ls₂ with
                        | false => false
                        | true =>
                          dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                            (dWhnfFuelBound bound env sig w Γ fuel)
                            (dCheckFuelBoundCore bound env sig w Γ fuel)
                            (dConvFuelBound bound env sig w Γ fuel)
                            (.recTm t₁ ls₁) (.recTm t₁ ls₂) (recType t₁ d ls₁) sp₁ sp₂ T
                  | _, _ => false
          | _, _ => false
end

/-- Public universe-bounded fuel checker conjoining the explicit `≤ bound` core with unmodified
    `XingDescCheck.dCheckFuel`, so faithfulness (`dCheckFuelBoundToDCheckFuel`) is a projection. -/
def dCheckFuelBound (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (Γ : List DCtxEntry) (fuel : Nat) (t T : DTm) : Bool :=
  dCheckFuelBoundCore bound env sig w Γ fuel t T && dCheckFuel env sig w Γ fuel t T

/-- Projection faithfulness of `dCheckFuelBound` to `XingDescCheck.dCheckFuel`. -/
theorem dCheckFuelBoundToDCheckFuel {bound : Nat} {env : DescIndEnv} {sig : DSig}
    {w : WallMask} {Γ : List DCtxEntry} {fuel : Nat} {t T : DTm}
    (h : dCheckFuelBound bound env sig w Γ fuel t T = true) :
    dCheckFuel env sig w Γ fuel t T = true :=
  (boolAndTrue h).2

/-- Syntactic soundness of `dCheckFuelBound` into `XingDescTyping.DHasType` (via `dCheckFuelSound`). -/
theorem dCheckFuelBoundSoundDHasType {bound : Nat} {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {Γ : List DCtxEntry} {fuel : Nat} {t T : DTm}
    (hΓ : DCtxWf env sig w Γ) (hT : ∃ lT, DHasType env sig w Γ T (.sort lT))
    (h : dCheckFuelBound bound env sig w Γ fuel t T = true) :
    DHasType env sig w Γ t T :=
  dCheckFuelSound he heT hs hsD hΓ hT (dCheckFuelBoundToDCheckFuel h)

private structure SemCheckBoundAt (T : SemTables) (env : DescIndEnv) (sig : DSig) (fuel : Nat) : Prop where
  inferSound : ∀ Γ t ty, dInferFuelBound 5 env sig WallMask.li Γ fuel t = some ty →
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → SemTyped env T (fun _ => 0) ρ t (semTm T (fun _ => 0) ρ ty)
  sortSound : ∀ Γ t l, dSortOfFuelBound 5 env sig WallMask.li Γ fuel t = some l →
    evalLevel (fun _ => 0) l ≤ 5 ∧
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t ∈ zU (evalLevel (fun _ => 0) l)
  checkSound : ∀ Γ t ty, dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel t ty = true →
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → SemTyped env T (fun _ => 0) ρ t (semTm T (fun _ => 0) ρ ty)
  whnfSound : ∀ Γ t ty t',
    (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t ∈ semTm T (fun _ => 0) ρ ty) →
    dWhnfFuelBound 5 env sig WallMask.li Γ fuel t ty = some t' →
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t = semTm T (fun _ => 0) ρ t'
  convSound : ∀ Γ a b ty,
    (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a ∈ semTm T (fun _ => 0) ρ ty) →
    (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ b ∈ semTm T (fun _ => 0) ρ ty) →
    dConvFuelBound 5 env sig WallMask.li Γ fuel a b ty = true →
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a = semTm T (fun _ => 0) ρ b

private theorem semCheckBoundAtZero {T : SemTables} {env : DescIndEnv} {sig : DSig} :
    SemCheckBoundAt T env sig 0 where
  inferSound := fun _ _ _ h => nomatch h
  sortSound := fun _ _ _ h => nomatch h
  checkSound := fun _ _ _ h => Bool.noConfusion h
  whnfSound := fun _ _ _ _ _ h _ _ => by cases Option.some.inj h; rfl
  convSound := fun _ _ _ _ _ _ h => Bool.noConfusion h

theorem wallLeLiEq {w : WallMask} (h : wallLeBool w WallMask.li = true) :
    w = WallMask.li := by
  have hle := wallLeBoolSound h
  cases w with
  | mk yan yuan wen yun =>
    unfold wallLe WallMask.li at hle
    cases yan <;> cases yuan <;> cases wen <;> cases yun <;>
      simp [Dao.Core.WenSemantics.XingUnifiedMeta.boolLe] at hle
    rfl

theorem listMapLevelListEq {val : Nat → Nat} :
    ∀ {ls₁ ls₂ : List XingLevel}, LevelListEq ls₁ ls₂ →
      ls₁.map (evalLevel val) = ls₂.map (evalLevel val)
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h1 h2 => congr2 List.cons (h1 val) (listMapLevelListEq h2)

private theorem semCheckBoundAtStep {T : SemTables} {env : DescIndEnv} {sig : DSig}
    (hM : SemModelOk T env sig) {fuel : Nat} (ih : SemCheckBoundAt T env sig fuel) :
    SemCheckBoundAt T env sig (fuel + 1) := by
  have hSortI := fun Γ X l h => (ih.sortSound Γ X l h).2
  have hCheckMemI := fun Γ t ty h ρ hsat => semTypedMem (ih.checkSound Γ t ty h ρ hsat)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- 1. dInferFuelBound
  · intro Γ t ty h ρ hsat
    cases t with
    | var k => exact semCtxSatLookupTy hsat h
    | sort l =>
      unfold dInferFuelBound at h
      by_cases hb : natBle (evalLevelZero (.succ l)) 5 = true
      · rw [if_pos hb] at h; cases Option.some.inj h
        exact zUmemSuccOfSuccLe5 (natBleTrue hb)
      · rw [if_neg hb] at h; cases h
    | const id ls =>
      unfold dInferFuelBound at h
      cases hty : sig.tyOf id with
      | none => rw [hty] at h; cases h
      | some cty =>
        rw [hty] at h; dsimp only at h
        cases hc : natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) WallMask.li &&
            constInstLevelsOkBool 5 env sig fuel id ls with
        | false => rw [hc] at h; cases h
        | true =>
          rw [hc] at h; cases Option.some.inj h
          have ⟨h12, hok⟩ := boolAndTrue hc
          have ⟨hlen, hwl⟩ := boolAndTrue h12
          have hcl := instUnivClosed (levelAt ls) 0 cty (hM.constClosedTy id cty hty (wallLeLiEq hwl))
          rw [semTmClosed0 T (fun _ => 0) _ ρ hcl]
          exact hM.constMem (fun _ => 0) id ls cty hty (natEqBoolTrue hlen)
            (wallLeLiEq hwl) (constInstLevelsOkBoolSound hok)
    | ind tag lvls =>
      unfold dInferFuelBound at h
      cases hd : env tag with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h; dsimp only at h
        cases hc : natEqBool lvls.length d.univParams && indInstLevelsOkBool 5 d lvls with
        | false => rw [hc] at h; cases h
        | true =>
          rw [hc] at h; cases Option.some.inj h
          have ⟨hlen, hok⟩ := boolAndTrue hc
          rw [semTmClosed0 T (fun _ => 0) _ ρ (indArityClosed (hM.indWf tag d hd) lvls)]
          exact hM.indMem (fun _ => 0) tag lvls d hd (natEqBoolTrue hlen) (indInstLevelsOkBoolSound hok)
    | pi A B =>
      unfold dInferFuelBound at h
      cases hsA : dSortOfFuelBound 5 env sig WallMask.li Γ fuel A with
      | none => rw [hsA] at h; cases h
      | some l₁ =>
        rw [hsA] at h; dsimp only at h
        cases hsB : dSortOfFuelBound 5 env sig WallMask.li (.bind A :: Γ) fuel B with
        | none => rw [hsB] at h; cases h
        | some l₂ =>
          rw [hsB] at h; cases Option.some.inj h
          have hA := (ih.sortSound Γ A l₁ hsA).2 ρ hsat
          have hB : ∀ a, a ∈ semTm T (fun _ => 0) ρ A →
              semTm T (fun _ => 0) (a :: ρ) B ∈ zU (evalLevel (fun _ => 0) l₂) :=
            fun a ha => (ih.sortSound (.bind A :: Γ) B l₂ hsB).2 (a :: ρ) ⟨ha, hsat⟩
          exact zPiMemZUMeta hA hB
    | lam A body =>
      unfold dInferFuelBound at h
      cases hsA : dSortOfFuelBound 5 env sig WallMask.li Γ fuel A with
      | none => rw [hsA] at h; cases h
      | some _ =>
        rw [hsA] at h; dsimp only at h
        cases hb : dInferFuelBound 5 env sig WallMask.li (.bind A :: Γ) fuel body with
        | none => rw [hb] at h; cases h
        | some B =>
          rw [hb] at h; cases Option.some.inj h
          exact zLam_mem_zPi (fun a ha => semTypedMem (ih.inferSound (.bind A :: Γ) body B hb (a :: ρ) ⟨ha, hsat⟩))
    | app fn arg =>
      unfold dInferFuelBound at h
      cases hfn : dInferFuelBound 5 env sig WallMask.li Γ fuel fn with
      | none => rw [hfn] at h; cases h
      | some fty =>
        rw [hfn] at h; dsimp only at h
        cases hpi : dWhnfToPi (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
            (dWhnfFuelBound 5 env sig WallMask.li Γ fuel) fty with
        | none => rw [hpi] at h; cases h
        | some dc =>
          cases dc with
          | mk A B =>
            rw [hpi] at h; dsimp only at h
            cases harg : dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel arg A with
            | false => rw [harg] at h; cases h
            | true =>
              rw [harg] at h; cases Option.some.inj h
              have hFnSem := ih.inferSound Γ fn fty hfn ρ hsat
              have hPiEq := dWhnfToPiSoundSem (hSortI Γ) (ih.whnfSound Γ) hpi ρ hsat
              have hArgSem := ih.checkSound Γ arg A harg ρ hsat
              have hFnPi : SemTyped env T (fun _ => 0) ρ fn
                  (zPi (semTm T (fun _ => 0) ρ A) (fun a => semTm T (fun _ => 0) (a :: ρ) B)) :=
                hPiEq ▸ hFnSem
              refine ⟨?_, semTm T (fun _ => 0) ρ A, fun a => semTm T (fun _ => 0) (a :: ρ) B,
                      hFnPi, hArgSem, (semTmSubstTop T (fun _ => 0) ρ arg B).symm⟩
              rw [semTmSubstTop]
              exact zApp_mem (semTypedMem hFnPi) (semTypedMem hArgSem)
    | letBind lTy val body =>
      unfold dInferFuelBound at h
      cases hsT : dSortOfFuelBound 5 env sig WallMask.li Γ fuel lTy with
      | none => rw [hsT] at h; cases h
      | some _ =>
        rw [hsT] at h; dsimp only at h
        cases hv : dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel val lTy with
        | false => rw [hv] at h; cases h
        | true =>
          rw [hv] at h; dsimp only at h
          cases hb : dInferFuelBound 5 env sig WallMask.li (.defn lTy val :: Γ) fuel body with
          | none => rw [hb] at h; cases h
          | some B =>
            rw [hb] at h; cases Option.some.inj h
            have hValMem := semTypedMem (ih.checkSound Γ val lTy hv ρ hsat)
            have hBodyMem := semTypedMem (ih.inferSound (.defn lTy val :: Γ) body B hb
              (semTm T (fun _ => 0) ρ val :: ρ) ⟨hValMem, rfl, hsat⟩)
            rw [semTmSubstTop]
            exact hBodyMem
    | fix _ _ =>
      unfold dInferFuelBound at h; cases h
    | ctor tag ci lvls =>
      unfold dInferFuelBound at h
      cases hd : env tag with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h; dsimp only at h
        cases hgc : getCtorDesc d.ctors ci with
        | none => rw [hgc] at h; cases h
        | some c =>
          rw [hgc] at h; dsimp only at h
          cases hc : natEqBool lvls.length d.univParams && indInstLevelsOkBool 5 d lvls with
          | false => rw [hc] at h; cases h
          | true =>
            rw [hc] at h; cases Option.some.inj h
            have ⟨hlen, hok⟩ := boolAndTrue hc
            refine ⟨?_, fun d' c' hd' hc' _ => by
              rw [hd] at hd'; cases Option.some.inj hd'
              rw [hgc] at hc'; cases Option.some.inj hc'; rfl⟩
            rw [semTmClosed0 T (fun _ => 0) _ ρ (ctorTypeClosed (hM.indWf tag d hd) hgc lvls)]
            exact hM.ctorMem (fun _ => 0) tag ci lvls d c hd hgc (natEqBoolTrue hlen) (indInstLevelsOkBoolSound hok)
    | recTm tag recLvls =>
      unfold dInferFuelBound at h
      cases hd : env tag with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h; dsimp only at h
        cases hc : natEqBool recLvls.length (recLevelArity d) && recInstLevelsOkBool 5 d recLvls with
        | false => rw [hc] at h; cases h
        | true =>
          rw [hc] at h; cases Option.some.inj h
          have ⟨hlen, hok⟩ := boolAndTrue hc
          refine ⟨?_, fun d' hd' _ => by rw [hd] at hd'; cases Option.some.inj hd'; rfl⟩
          rw [semTmClosed0 T (fun _ => 0) _ ρ (recTypeClosed (hM.indWf tag d hd) recLvls)]
          exact hM.recMem (fun _ => 0) tag recLvls d hd (natEqBoolTrue hlen) (recInstLevelsOkBoolSound hok)
  -- 2. dSortOfFuelBound
  · intro Γ t l h
    have hNonSort : ∀ {u : DTm},
        (match dInferFuelBound 5 env sig WallMask.li Γ fuel u with
         | none => none
         | some ty =>
           match ty with
           | .sort l₀ => if natBle (evalLevelZero l₀) 5 then some l₀ else none
           | _ =>
             match dSortOfFuelBound 5 env sig WallMask.li Γ fuel ty with
             | none => none
             | some lTy =>
               match dWhnfFuelBound 5 env sig WallMask.li Γ fuel ty (.sort lTy) with
               | some (.sort l₀) => if natBle (evalLevelZero l₀) 5 then some l₀ else none
               | _ => none) = some l →
        evalLevel (fun _ => 0) l ≤ 5 ∧
        ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ u ∈ zU (evalLevel (fun _ => 0) l) := by
      intro u hu
      cases hinf : dInferFuelBound 5 env sig WallMask.li Γ fuel u with
      | none => rw [hinf] at hu; cases hu
      | some ty =>
        rw [hinf] at hu; dsimp only at hu
        have hOther :
            (match dSortOfFuelBound 5 env sig WallMask.li Γ fuel ty with
             | none => none
             | some lTy =>
               match dWhnfFuelBound 5 env sig WallMask.li Γ fuel ty (.sort lTy) with
               | some (.sort l₀) => if natBle (evalLevelZero l₀) 5 then some l₀ else none
               | _ => none) = some l →
            evalLevel (fun _ => 0) l ≤ 5 ∧
            ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ u ∈ zU (evalLevel (fun _ => 0) l) := by
          intro ho
          cases hsT : dSortOfFuelBound 5 env sig WallMask.li Γ fuel ty with
          | none => rw [hsT] at ho; cases ho
          | some lTy =>
            rw [hsT] at ho; dsimp only at ho
            cases hw : dWhnfFuelBound 5 env sig WallMask.li Γ fuel ty (.sort lTy) with
            | none => rw [hw] at ho; cases ho
            | some tyW =>
              rw [hw] at ho
              cases tyW with
              | sort l₀ =>
                dsimp only at ho
                cases hb : natBle (evalLevelZero l₀) 5 with
                | true =>
                  rw [hb] at ho; simp only [↓reduceIte] at ho; cases Option.some.inj ho
                  refine ⟨(evalLevelZeroEq l) ▸ natBleTrue hb, fun ρ hsat => ?_⟩
                  have hEq := ih.whnfSound Γ ty (.sort lTy) (.sort l) (hSortI Γ ty lTy hsT) hw ρ hsat
                  have hMem := semTypedMem (ih.inferSound Γ u ty hinf ρ hsat)
                  rw [hEq] at hMem; exact hMem
                | false => rw [hb] at ho; simp only [Bool.false_eq_true, ↓reduceIte] at ho; cases ho
              | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
              | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => cases ho
        cases ty with
        | sort l₀ =>
          dsimp only at hu
          cases hb : natBle (evalLevelZero l₀) 5 with
          | true =>
            rw [hb] at hu; simp only [↓reduceIte] at hu; cases Option.some.inj hu
            exact ⟨(evalLevelZeroEq l) ▸ natBleTrue hb,
                   fun ρ hsat => semTypedMem (ih.inferSound Γ u (.sort l) hinf ρ hsat)⟩
          | false => rw [hb] at hu; simp only [Bool.false_eq_true, ↓reduceIte] at hu; cases hu
        | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hOther hu
    cases t with
    | sort l₀ =>
      unfold dSortOfFuelBound at h
      cases hb : natBle (evalLevelZero (.succ l₀)) 5 with
      | true =>
        rw [hb] at h; simp only [↓reduceIte] at h; cases Option.some.inj h
        have hle : evalLevel (fun _ => 0) (.succ l₀) ≤ 5 := (evalLevelZeroEq (.succ l₀)) ▸ natBleTrue hb
        exact ⟨hle, fun _ _ => zUmemSuccOfSuccLe5 hle⟩
      | false => rw [hb] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
    | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
    | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hNonSort h
  -- 3. dCheckFuelBoundCore
  · intro Γ t ty h ρ hsat
    have hInferCheck : ∀ {u : DTm},
        (match dInferFuelBound 5 env sig WallMask.li Γ fuel u with
         | none => false
         | some A =>
           dConvType (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
             (dConvFuelBound 5 env sig WallMask.li Γ fuel) A ty) = true →
        SemTyped env T (fun _ => 0) ρ u (semTm T (fun _ => 0) ρ ty) := by
      intro u hu
      cases hinf : dInferFuelBound 5 env sig WallMask.li Γ fuel u with
      | none => rw [hinf] at hu; exact Bool.noConfusion hu
      | some A =>
        rw [hinf] at hu; dsimp only at hu
        have hEq := dConvTypeSoundSem (hSortI Γ) (ih.convSound Γ) hu ρ hsat
        exact hEq ▸ ih.inferSound Γ u A hinf ρ hsat
    cases t with
    | lam A body =>
      unfold dCheckFuelBoundCore at h
      cases hsA : dSortOfFuelBound 5 env sig WallMask.li Γ fuel A with
      | none => rw [hsA] at h; exact Bool.noConfusion h
      | some lA =>
        rw [hsA] at h; dsimp only at h
        cases hpi : dWhnfToPi (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
            (dWhnfFuelBound 5 env sig WallMask.li Γ fuel) ty with
        | none => rw [hpi] at h; exact Bool.noConfusion h
        | some dc =>
          cases dc with
          | mk dom cod =>
            rw [hpi] at h; dsimp only at h
            have hPiEq := dWhnfToPiSoundSem (hSortI Γ) (ih.whnfSound Γ) hpi ρ hsat
            cases heq : dTmEqBool A dom with
            | true =>
              rw [heq] at h; dsimp only at h
              have hAD := dTmEqBoolSound heq; subst hAD
              rw [hPiEq]
              exact zLam_mem_zPi (fun a ha => semTypedMem (ih.checkSound (.bind A :: Γ) body cod h (a :: ρ) ⟨ha, hsat⟩))
            | false =>
              rw [heq] at h; dsimp only at h
              cases hsD : dSortOfFuelBound 5 env sig WallMask.li Γ fuel dom with
              | none => rw [hsD] at h; exact Bool.noConfusion h
              | some lD =>
                rw [hsD] at h; dsimp only at h
                cases hl : levelEqDec lA lD with
                | false => rw [hl] at h; exact Bool.noConfusion h
                | true =>
                  rw [hl] at h; dsimp only at h
                  cases hcv : dConvFuelBound 5 env sig WallMask.li Γ fuel A dom (.sort lA) with
                  | false => rw [hcv] at h; exact Bool.noConfusion h
                  | true =>
                    rw [hcv] at h; dsimp only at h
                    have hLvl := levelEqDecSound hl (fun _ => 0)
                    have hAD := ih.convSound Γ A dom (.sort lA) (hSortI Γ A lA hsA)
                      (fun ρ' hs' => by change semTm T (fun _ => 0) ρ' dom ∈ zU (evalLevel (fun _ => 0) lA); rw [hLvl]; exact hSortI Γ dom lD hsD ρ' hs')
                      hcv ρ hsat
                    rw [hPiEq, ← hAD]
                    exact zLam_mem_zPi (fun a ha => semTypedMem (ih.checkSound (.bind A :: Γ) body cod h (a :: ρ) ⟨ha, hsat⟩))
    | letBind lTy val body =>
      unfold dCheckFuelBoundCore at h
      cases hsT : dSortOfFuelBound 5 env sig WallMask.li Γ fuel lTy with
      | none => rw [hsT] at h; exact Bool.noConfusion h
      | some _ =>
        rw [hsT] at h; dsimp only at h
        cases hv : dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel val lTy with
        | false => rw [hv] at h; exact Bool.noConfusion h
        | true =>
          rw [hv] at h; dsimp only at h
          have hValMem := semTypedMem (ih.checkSound Γ val lTy hv ρ hsat)
          have hBodyMem := semTypedMem (ih.checkSound (.defn lTy val :: Γ) body (shift 1 0 ty) h
            (semTm T (fun _ => 0) ρ val :: ρ) ⟨hValMem, rfl, hsat⟩)
          rw [semTmShift1] at hBodyMem
          exact hBodyMem
    | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | app _ _
    | fix _ _ | ctor _ _ _ | recTm _ _ => exact hInferCheck h
  -- 4. dWhnfFuelBound
  · intro Γ t ty t' ht h ρ hsat
    cases t with
    | var k =>
      unfold dWhnfFuelBound at h
      cases hlu : lookupVal Γ k with
      | none => rw [hlu] at h; cases Option.some.inj h; rfl
      | some v =>
        rw [hlu] at h
        have hvEq : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' → semTm T (fun _ => 0) ρ' (.var k) = semTm T (fun _ => 0) ρ' v :=
          fun ρ' hs' => semCtxSatLookupVal hs' hlu
        exact (hvEq ρ hsat).trans (ih.whnfSound Γ v ty t' (fun ρ' hs' => hvEq ρ' hs' ▸ ht ρ' hs') h ρ hsat)
    | const id ls =>
      unfold dWhnfFuelBound at h
      cases hty : sig.tyOf id with
      | none => rw [hty] at h; cases Option.some.inj h; rfl
      | some cty =>
        cases hunf : sig.unfoldOf id with
        | none => rw [hty, hunf] at h; cases Option.some.inj h; rfl
        | some body =>
          rw [hty, hunf] at h; dsimp only at h
          by_cases hc : (natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) WallMask.li &&
              constInstLevelsOkBool 5 env sig fuel id ls) = true
          · rw [if_pos hc] at h
            have ⟨h12, hok⟩ := boolAndTrue hc
            have ⟨hlen, hwl⟩ := boolAndTrue h12
            have hdef : sig.defOf id = some body := by
              unfold DSig.unfoldOf at hunf
              cases hh : sig.isHidden id with
              | true => rw [hh] at hunf; cases hunf
              | false => rw [hh] at hunf; exact hunf
            have hcl := instUnivClosed (levelAt ls) 0 body (hM.constClosedDef id body hdef (wallLeLiEq hwl))
            have hConstEq : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
                semTm T (fun _ => 0) ρ' (.const id ls) = semTm T (fun _ => 0) ρ' (instUnivTm (levelAt ls) body) :=
              fun ρ' _ => (hM.constDefEq (fun _ => 0) id ls cty body hty hdef
                (natEqBoolTrue hlen) (wallLeLiEq hwl) (constInstLevelsOkBoolSound hok)).trans
                (semTmClosed0 T (fun _ => 0) _ ρ' hcl).symm
            exact (hConstEq ρ hsat).trans
              (ih.whnfSound Γ (instUnivTm (levelAt ls) body) ty t'
                (fun ρ' hs' => hConstEq ρ' hs' ▸ ht ρ' hs') h ρ hsat)
          · rw [if_neg hc] at h; cases Option.some.inj h; rfl
    | letBind lTy val body =>
      unfold dWhnfFuelBound at h
      have hZeta : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
          semTm T (fun _ => 0) ρ' (.letBind lTy val body) = semTm T (fun _ => 0) ρ' (substTop val body) :=
        fun ρ' _ => (semTmSubstTop T (fun _ => 0) ρ' val body).symm
      exact (hZeta ρ hsat).trans
        (ih.whnfSound Γ (substTop val body) ty t' (fun ρ' hs' => hZeta ρ' hs' ▸ ht ρ' hs') h ρ hsat)
    | app fn arg =>
      unfold dWhnfFuelBound at h
      have hNonLam :
          (let tryIota : Option DTm :=
            match unappDTm (.app fn arg) with
            | (.recTm tag recLvls, spine) =>
              match env tag with
              | none => some (.app fn arg)
              | some d =>
                let P := d.params.length
                let C := d.ctors.length
                let M := d.indices.length
                match natEqBool recLvls.length (recLevelArity d) &&
                    recInstLevelsOkBool 5 d recLvls &&
                    natEqBool spine.length (P + 1 + C + M + 1) with
                | false => some (.app fn arg)
                | true =>
                  let params := listTake P spine
                  let motive := getTmOrSort0 spine P
                  let minors := listTake C (listDropDTm (P + 1) spine)
                  let major := getTmOrSort0 spine (P + 1 + C + M)
                  match dInferFuelBound 5 env sig WallMask.li Γ fuel major with
                  | none => some (.app fn arg)
                  | some majTy =>
                    match dWhnfFuelBound 5 env sig WallMask.li Γ fuel major majTy with
                    | none => some (.app fn arg)
                    | some majW =>
                      match unappDTm majW with
                      | (.ctor tag' ci _, cargs) =>
                        match natEqBool tag tag' with
                        | false => some (.app fn arg)
                        | true =>
                          match getCtorDesc d.ctors ci with
                          | none => some (.app fn arg)
                          | some c =>
                            match natEqBool cargs.length (P + c.fields.length) with
                            | false => some (.app fn arg)
                            | true =>
                              let fields := listDropDTm P cargs
                              let indLvls := recIndLvls d recLvls
                              let canIdxs := instRetIndices indLvls c params fields
                              let canCtor := appList (.ctor tag ci indLvls) (params ++ fields)
                              let canSpine := params ++ [motive] ++ minors ++ canIdxs ++ [canCtor]
                              let lhsCan := appList (.recTm tag recLvls) canSpine
                              let retTy := appList motive (canIdxs ++ [canCtor])
                              let rhs := iotaRhs tag ci d c recLvls params motive minors fields
                              match dSortOfFuelBound 5 env sig WallMask.li Γ fuel retTy with
                              | none => some (.app fn arg)
                              | some _ =>
                                match dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel lhsCan retTy &&
                                    dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel rhs retTy &&
                                    dConvType (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                                      (dConvFuelBound 5 env sig WallMask.li Γ fuel) retTy ty with
                                | false => some (.app fn arg)
                                | true =>
                                  match dTmEqBool (.app fn arg) lhsCan ||
                                      dCheckConvSpine (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                                        (dWhnfFuelBound 5 env sig WallMask.li Γ fuel)
                                        (dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel)
                                        (dConvFuelBound 5 env sig WallMask.li Γ fuel)
                                        (.recTm tag recLvls) (.recTm tag recLvls)
                                        (recType tag d recLvls) spine canSpine ty with
                                  | true => dWhnfFuelBound 5 env sig WallMask.li Γ fuel rhs ty
                                  | false => some (.app fn arg)
                      | _ => some (.app fn arg)
            | _ => some (.app fn arg)
          match dInferFuelBound 5 env sig WallMask.li Γ fuel fn with
          | none => tryIota
          | some fty =>
            match dWhnfFuelBound 5 env sig WallMask.li Γ fuel fn fty with
            | none => tryIota
            | some fn' =>
              match dTmEqBool fn fn' with
              | true => tryIota
              | false =>
                match dWhnfToPi (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                    (dWhnfFuelBound 5 env sig WallMask.li Γ fuel) fty with
                | none => tryIota
                | some (A, B) =>
                  match dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel arg A &&
                      dConvType (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                        (dConvFuelBound 5 env sig WallMask.li Γ fuel) (substTop arg B) ty with
                  | true => dWhnfFuelBound 5 env sig WallMask.li Γ fuel (.app fn' arg) ty
                  | false => tryIota) = some t' →
          semTm T (fun _ => 0) ρ (.app fn arg) = semTm T (fun _ => 0) ρ t' := by
        intro hnl
        dsimp only at hnl
        have hTryIota :
            (match unappDTm (.app fn arg) with
             | (.recTm tag recLvls, spine) =>
               match env tag with
               | none => some (.app fn arg)
               | some d =>
                 let P := d.params.length
                 let C := d.ctors.length
                 let M := d.indices.length
                 match natEqBool recLvls.length (recLevelArity d) &&
                     recInstLevelsOkBool 5 d recLvls &&
                     natEqBool spine.length (P + 1 + C + M + 1) with
                 | false => some (.app fn arg)
                 | true =>
                   let params := listTake P spine
                   let motive := getTmOrSort0 spine P
                   let minors := listTake C (listDropDTm (P + 1) spine)
                   let major := getTmOrSort0 spine (P + 1 + C + M)
                   match dInferFuelBound 5 env sig WallMask.li Γ fuel major with
                   | none => some (.app fn arg)
                   | some majTy =>
                     match dWhnfFuelBound 5 env sig WallMask.li Γ fuel major majTy with
                     | none => some (.app fn arg)
                     | some majW =>
                       match unappDTm majW with
                       | (.ctor tag' ci _, cargs) =>
                         match natEqBool tag tag' with
                         | false => some (.app fn arg)
                         | true =>
                           match getCtorDesc d.ctors ci with
                           | none => some (.app fn arg)
                           | some c =>
                             match natEqBool cargs.length (P + c.fields.length) with
                             | false => some (.app fn arg)
                             | true =>
                               let fields := listDropDTm P cargs
                               let indLvls := recIndLvls d recLvls
                               let canIdxs := instRetIndices indLvls c params fields
                               let canCtor := appList (.ctor tag ci indLvls) (params ++ fields)
                               let canSpine := params ++ [motive] ++ minors ++ canIdxs ++ [canCtor]
                               let lhsCan := appList (.recTm tag recLvls) canSpine
                               let retTy := appList motive (canIdxs ++ [canCtor])
                               let rhs := iotaRhs tag ci d c recLvls params motive minors fields
                               match dSortOfFuelBound 5 env sig WallMask.li Γ fuel retTy with
                               | none => some (.app fn arg)
                               | some _ =>
                                 match dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel lhsCan retTy &&
                                     dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel rhs retTy &&
                                     dConvType (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                                       (dConvFuelBound 5 env sig WallMask.li Γ fuel) retTy ty with
                                 | false => some (.app fn arg)
                                 | true =>
                                   match dTmEqBool (.app fn arg) lhsCan ||
                                       dCheckConvSpine (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                                         (dWhnfFuelBound 5 env sig WallMask.li Γ fuel)
                                         (dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel)
                                         (dConvFuelBound 5 env sig WallMask.li Γ fuel)
                                         (.recTm tag recLvls) (.recTm tag recLvls)
                                         (recType tag d recLvls) spine canSpine ty with
                                   | true => dWhnfFuelBound 5 env sig WallMask.li Γ fuel rhs ty
                                   | false => some (.app fn arg)
                       | _ => some (.app fn arg)
             | _ => some (.app fn arg)) = some t' →
            semTm T (fun _ => 0) ρ (.app fn arg) = semTm T (fun _ => 0) ρ t' := by
          intro hio
          cases hu : unappDTm (.app fn arg) with
          | mk hd spine =>
            rw [hu] at hio
            cases hd with
            | recTm tag recLvls =>
              dsimp only at hio
              cases hdE : env tag with
              | none => rw [hdE] at hio; cases Option.some.inj hio; rfl
              | some d =>
                rw [hdE] at hio; dsimp only at hio
                cases hlenS : natEqBool recLvls.length (recLevelArity d) &&
                    recInstLevelsOkBool 5 d recLvls &&
                    natEqBool spine.length (d.params.length + 1 + d.ctors.length + d.indices.length + 1) with
                | false => rw [hlenS] at hio; cases Option.some.inj hio; rfl
                | true =>
                  rw [hlenS] at hio; dsimp only at hio
                  have ⟨h12, hSpLenB⟩ := boolAndTrue hlenS
                  have ⟨hRecLenB, hRecOkB⟩ := boolAndTrue h12
                  have hRecLen := natEqBoolTrue hRecLenB
                  have hRecOk := recInstLevelsOkBoolSound hRecOkB
                  have hSpLen := natEqBoolTrue hSpLenB
                  cases hMajInf : dInferFuelBound 5 env sig WallMask.li Γ fuel (getTmOrSort0 spine (d.params.length + 1 + d.ctors.length + d.indices.length)) with
                  | none => rw [hMajInf] at hio; cases Option.some.inj hio; rfl
                  | some majTy =>
                    rw [hMajInf] at hio; dsimp only at hio
                    cases hMajW : dWhnfFuelBound 5 env sig WallMask.li Γ fuel (getTmOrSort0 spine (d.params.length + 1 + d.ctors.length + d.indices.length)) majTy with
                    | none => rw [hMajW] at hio; cases Option.some.inj hio; rfl
                    | some majW =>
                      rw [hMajW] at hio; dsimp only at hio
                      cases hMajU : unappDTm majW with
                      | mk chd cargs =>
                        rw [hMajU] at hio
                        cases chd with
                        | ctor tag' ci _ =>
                          dsimp only at hio
                          cases htagEq : natEqBool tag tag' with
                          | false => rw [htagEq] at hio; cases Option.some.inj hio; rfl
                          | true =>
                            rw [htagEq] at hio; dsimp only at hio
                            cases hgc : getCtorDesc d.ctors ci with
                            | none => rw [hgc] at hio; cases Option.some.inj hio; rfl
                            | some c =>
                              rw [hgc] at hio; dsimp only at hio
                              cases hcLenB : natEqBool cargs.length (d.params.length + c.fields.length) with
                              | false => rw [hcLenB] at hio; cases Option.some.inj hio; rfl
                              | true =>
                                rw [hcLenB] at hio; dsimp only at hio
                                have hcLen := natEqBoolTrue hcLenB
                                let params := listTake d.params.length spine
                                let motive := getTmOrSort0 spine d.params.length
                                let minors := listTake d.ctors.length (listDropDTm (d.params.length + 1) spine)
                                let fields := listDropDTm d.params.length cargs
                                let indLvls := recIndLvls d recLvls
                                let canIdxs := instRetIndices indLvls c params fields
                                let canCtor := appList (.ctor tag ci indLvls) (params ++ fields)
                                let canSpine := params ++ [motive] ++ minors ++ canIdxs ++ [canCtor]
                                let lhsCan := appList (.recTm tag recLvls) canSpine
                                let retTy := appList motive (canIdxs ++ [canCtor])
                                let rhs := iotaRhs tag ci d c recLvls params motive minors fields
                                cases hsRet : dSortOfFuelBound 5 env sig WallMask.li Γ fuel retTy with
                                | none => rw [hsRet] at hio; cases Option.some.inj hio; rfl
                                | some _ =>
                                  rw [hsRet] at hio; dsimp only at hio
                                  cases hChks : dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel lhsCan retTy &&
                                      dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel rhs retTy &&
                                      dConvType (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                                        (dConvFuelBound 5 env sig WallMask.li Γ fuel) retTy ty with
                                  | false => rw [hChks] at hio; cases Option.some.inj hio; rfl
                                  | true =>
                                    rw [hChks] at hio; dsimp only at hio
                                    have ⟨hC12, hConvRet⟩ := boolAndTrue hChks
                                    have ⟨hChkLhs, hChkRhs⟩ := boolAndTrue hC12
                                    cases hMatch : dTmEqBool (.app fn arg) lhsCan ||
                                        dCheckConvSpine (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                                          (dWhnfFuelBound 5 env sig WallMask.li Γ fuel)
                                          (dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel)
                                          (dConvFuelBound 5 env sig WallMask.li Γ fuel)
                                          (.recTm tag recLvls) (.recTm tag recLvls)
                                          (recType tag d recLvls) spine canSpine ty with
                                    | false => rw [hMatch] at hio; cases Option.some.inj hio; rfl
                                    | true =>
                                      rw [hMatch] at hio; dsimp only at hio
                                      have hpLen : params.length = d.params.length := by
                                        have aux : ∀ {α : Type} (n : Nat) (xs : List α), n ≤ xs.length → (listTake n xs).length = n := by
                                          intro α n; induction n with
                                          | zero => intro _ _; rfl
                                          | succ n ihn =>
                                            intro xs hle; cases xs with
                                            | nil => exact (Nat.not_succ_le_zero _ hle).elim
                                            | cons _ xs => exact congrArg Nat.succ (ihn xs (Nat.le_of_succ_le_succ hle))
                                        exact aux d.params.length spine (by omega)
                                      have hmLen : minors.length = d.ctors.length := by
                                        have auxD : ∀ (n : Nat) (xs : List DTm), (listDropDTm n xs).length = xs.length - n := by
                                          intro n; induction n with
                                          | zero => intro xs; simp [listDropDTm]
                                          | succ n ihd =>
                                            intro xs; cases xs with
                                            | nil => simp [listDropDTm]
                                            | cons _ xs => simp [listDropDTm, ihd]
                                        have auxT : ∀ {α : Type} (n : Nat) (xs : List α), n ≤ xs.length → (listTake n xs).length = n := by
                                          intro α n; induction n with
                                          | zero => intro _ _; rfl
                                          | succ n ihn =>
                                            intro xs hle; cases xs with
                                            | nil => exact (Nat.not_succ_le_zero _ hle).elim
                                            | cons _ xs => exact congrArg Nat.succ (ihn xs (Nat.le_of_succ_le_succ hle))
                                        exact auxT d.ctors.length (listDropDTm (d.params.length + 1) spine)
                                          (by rw [auxD, hSpLen]; omega)
                                      have hfLen : fields.length = c.fields.length := by
                                        have auxD : ∀ (n : Nat) (xs : List DTm), (listDropDTm n xs).length = xs.length - n := by
                                          intro n; induction n with
                                          | zero => intro xs; simp [listDropDTm]
                                          | succ n ihd =>
                                            intro xs; cases xs with
                                            | nil => simp [listDropDTm]
                                            | cons _ xs => simp [listDropDTm, ihd]
                                        rw [auxD, hcLen]; omega
                                      have hLhsEq : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
                                          semTm T (fun _ => 0) ρ' (.app fn arg) = semTm T (fun _ => 0) ρ' lhsCan := by
                                        intro ρ' hs'
                                        cases heqL : dTmEqBool (.app fn arg) lhsCan with
                                        | true => rw [dTmEqBoolSound heqL]
                                        | false =>
                                          rw [heqL, Bool.false_or] at hMatch
                                          have hSpEq := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ)
                                            (hCheckMemI Γ) (ih.convSound Γ)
                                            (f₁ := .recTm tag recLvls) (f₂ := .recTm tag recLvls)
                                            (fTy := recType tag d recLvls) (sp₁ := spine) (sp₂ := canSpine) (U := ty)
                                            (fun ρ'' _ => ⟨rfl, by
                                              rw [semTmClosed0 T (fun _ => 0) _ ρ'' (recTypeClosed (hM.indWf tag d hdE) recLvls)]
                                              exact hM.recMem (fun _ => 0) tag recLvls d hdE hRecLen hRecOk⟩)
                                            hMatch ρ' hs'
                                          have hAppUnapp : appList (.recTm tag recLvls) spine = .app fn arg := by
                                            have h1 := appListUnappDTm (.app fn arg)
                                            rw [hu] at h1; exact h1
                                          rw [hAppUnapp] at hSpEq
                                          exact hSpEq.1
                                      have hIotaEq : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
                                          semTm T (fun _ => 0) ρ' lhsCan = semTm T (fun _ => 0) ρ' rhs := fun ρ' hs' =>
                                        semIotaEq hM tag ci d c recLvls params motive minors fields hdE hgc
                                          hRecLen hpLen hmLen hfLen hRecOk
                                          (ih.checkSound Γ lhsCan retTy hChkLhs ρ' hs')
                                          (ih.checkSound Γ rhs retTy hChkRhs ρ' hs')
                                      have hRhsTy : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
                                          semTm T (fun _ => 0) ρ' rhs ∈ semTm T (fun _ => 0) ρ' ty := fun ρ' hs' =>
                                        dConvTypeSoundSem (hSortI Γ) (ih.convSound Γ) hConvRet ρ' hs' ▸
                                          semTypedMem (ih.checkSound Γ rhs retTy hChkRhs ρ' hs')
                                      exact (hLhsEq ρ hsat).trans
                                        ((hIotaEq ρ hsat).trans (ih.whnfSound Γ rhs ty t' hRhsTy hio ρ hsat))
                        | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | recTm _ _ => cases Option.some.inj hio; rfl
            | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
            | letBind _ _ _ | fix _ _ | ctor _ _ _ => cases Option.some.inj hio; rfl
        cases hfn : dInferFuelBound 5 env sig WallMask.li Γ fuel fn with
        | none => rw [hfn] at hnl; exact hTryIota hnl
        | some fty =>
          rw [hfn] at hnl; dsimp only at hnl
          cases hwFn : dWhnfFuelBound 5 env sig WallMask.li Γ fuel fn fty with
          | none => rw [hwFn] at hnl; exact hTryIota hnl
          | some fn' =>
            rw [hwFn] at hnl; dsimp only at hnl
            cases heqFn : dTmEqBool fn fn' with
            | true => rw [heqFn] at hnl; exact hTryIota hnl
            | false =>
              rw [heqFn] at hnl; dsimp only at hnl
              cases hpi : dWhnfToPi (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                  (dWhnfFuelBound 5 env sig WallMask.li Γ fuel) fty with
              | none => rw [hpi] at hnl; exact hTryIota hnl
              | some dc =>
                cases dc with
                | mk A B =>
                  rw [hpi] at hnl; dsimp only at hnl
                  cases hAC : dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel arg A &&
                      dConvType (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                        (dConvFuelBound 5 env sig WallMask.li Γ fuel) (substTop arg B) ty with
                  | false => rw [hAC] at hnl; exact hTryIota hnl
                  | true =>
                    rw [hAC] at hnl; dsimp only at hnl
                    have hFnEq : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
                        semTm T (fun _ => 0) ρ' (.app fn arg) = semTm T (fun _ => 0) ρ' (.app fn' arg) :=
                      fun ρ' hs' => by
                        change zApp _ _ = zApp _ _
                        rw [ih.whnfSound Γ fn fty fn' (fun ρ'' hs'' => semTypedMem (ih.inferSound Γ fn fty hfn ρ'' hs'')) hwFn ρ' hs']
                    exact (hFnEq ρ hsat).trans
                      (ih.whnfSound Γ (.app fn' arg) ty t' (fun ρ' hs' => hFnEq ρ' hs' ▸ ht ρ' hs') hnl ρ hsat)
      cases fn with
      | lam A body =>
        dsimp only at h
        cases hsA : dSortOfFuelBound 5 env sig WallMask.li Γ fuel A with
        | none => rw [hsA] at h; cases Option.some.inj h; rfl
        | some _ =>
          rw [hsA] at h; dsimp only at h
          cases hb : dInferFuelBound 5 env sig WallMask.li (.bind A :: Γ) fuel body with
          | none => rw [hb] at h; cases Option.some.inj h; rfl
          | some B =>
            rw [hb] at h; dsimp only at h
            cases harg : dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel arg A with
            | false => rw [harg] at h; cases Option.some.inj h; rfl
            | true =>
              rw [harg] at h; dsimp only at h
              cases hct : dConvType (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                  (dConvFuelBound 5 env sig WallMask.li Γ fuel) (substTop arg B) ty with
              | false => rw [hct] at h; cases Option.some.inj h; rfl
              | true =>
                rw [hct] at h; dsimp only at h
                have hBeta : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
                    semTm T (fun _ => 0) ρ' (.app (.lam A body) arg) = semTm T (fun _ => 0) ρ' (substTop arg body) :=
                  fun ρ' hs' => (zBeta (semTypedMem (ih.checkSound Γ arg A harg ρ' hs'))).trans
                    (semTmSubstTop T (fun _ => 0) ρ' arg body).symm
                exact (hBeta ρ hsat).trans
                  (ih.whnfSound Γ (substTop arg body) ty t' (fun ρ' hs' => hBeta ρ' hs' ▸ ht ρ' hs') h ρ hsat)
      | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | app _ _
      | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hNonLam h
    | sort _ | pi _ _ | lam _ _ | ind _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
      unfold dWhnfFuelBound at h; cases Option.some.inj h; rfl
  -- 5. dConvFuelBound
  · intro Γ a b ty ha hb h ρ hsat
    unfold dConvFuelBound at h
    cases heq : dTmEqBool a b with
    | true => rw [dTmEqBoolSound heq]
    | false =>
      rw [heq] at h; dsimp only at h
      cases hlazy :
          (match unappDTm a, unappDTm b with
           | (.const id₁ ls₁, sp₁), (.const id₂ ls₂, sp₂) =>
             match natEqBool id₁ id₂ with
             | false => false
             | true =>
               match sig.tyOf id₁ with
               | none => false
               | some cty =>
                 match natEqBool ls₁.length (sig.arity id₁) &&
                     wallLeBool (sig.wallOf id₁) WallMask.li &&
                     constInstLevelsOkBool 5 env sig fuel id₁ ls₁ &&
                     levelListEqDec ls₁ ls₂ with
                 | false => false
                 | true =>
                   dCheckConvSpine (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                     (dWhnfFuelBound 5 env sig WallMask.li Γ fuel)
                     (dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel)
                     (dConvFuelBound 5 env sig WallMask.li Γ fuel)
                     (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) cty) sp₁ sp₂ ty
           | _, _ => false) with
      | true =>
        cases hua : unappDTm a with
        | mk ha0 spa =>
          cases hub : unappDTm b with
          | mk hb0 spb =>
            rw [hua, hub] at hlazy
            cases ha0 with
            | const id₁ ls₁ =>
              cases hb0 with
              | const id₂ ls₂ =>
                dsimp only at hlazy
                cases hid : natEqBool id₁ id₂ with
                | false => rw [hid] at hlazy; exact Bool.noConfusion hlazy
                | true =>
                  rw [hid] at hlazy; dsimp only at hlazy
                  have hidEq := natEqBoolTrue hid; subst hidEq
                  cases hty : sig.tyOf id₁ with
                  | none => rw [hty] at hlazy; exact Bool.noConfusion hlazy
                  | some cty =>
                    rw [hty] at hlazy; dsimp only at hlazy
                    cases hc : natEqBool ls₁.length (sig.arity id₁) &&
                        wallLeBool (sig.wallOf id₁) WallMask.li &&
                        constInstLevelsOkBool 5 env sig fuel id₁ ls₁ &&
                        levelListEqDec ls₁ ls₂ with
                    | false => rw [hc] at hlazy; exact Bool.noConfusion hlazy
                    | true =>
                      rw [hc] at hlazy; dsimp only at hlazy
                      have ⟨h123, hll⟩ := boolAndTrue hc
                      have ⟨h12, hok⟩ := boolAndTrue h123
                      have ⟨hlen, hwl⟩ := boolAndTrue h12
                      have hSp := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ) (hCheckMemI Γ) (ih.convSound Γ)
                        (f₁ := .const id₁ ls₁) (f₂ := .const id₁ ls₂) (fTy := instUnivTm (levelAt ls₁) cty)
                        (sp₁ := spa) (sp₂ := spb) (U := ty)
                        (fun ρ' _ => ⟨congrArg (T.constVal id₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                          rw [semTmClosed0 T (fun _ => 0) _ ρ' (instUnivClosed (levelAt ls₁) 0 cty (hM.constClosedTy id₁ cty hty (wallLeLiEq hwl)))]
                          exact hM.constMem (fun _ => 0) id₁ ls₁ cty hty (natEqBoolTrue hlen)
                            (wallLeLiEq hwl) (constInstLevelsOkBoolSound hok)⟩) hlazy ρ hsat
                      have haE := appListUnappDTm a; rw [hua] at haE
                      have hbE := appListUnappDTm b; rw [hub] at hbE
                      rw [← haE, ← hbE]; exact hSp.1
              | var _ | sort _ | ind _ _ | pi _ _ | lam _ _ | app _ _
              | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hlazy
            | var _ | sort _ | ind _ _ | pi _ _ | lam _ _ | app _ _
            | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hlazy
      | false =>
        rw [hlazy] at h; dsimp only at h
        cases hwa : dWhnfFuelBound 5 env sig WallMask.li Γ fuel a ty with
        | none => rw [hwa] at h; exact Bool.noConfusion h
        | some aW =>
          cases hwb : dWhnfFuelBound 5 env sig WallMask.li Γ fuel b ty with
          | none => rw [hwa, hwb] at h; exact Bool.noConfusion h
          | some bW =>
            rw [hwa, hwb] at h; dsimp only at h
            have hEqA : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' → semTm T (fun _ => 0) ρ' a = semTm T (fun _ => 0) ρ' aW :=
              ih.whnfSound Γ a ty aW ha hwa
            have hEqB : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' → semTm T (fun _ => 0) ρ' b = semTm T (fun _ => 0) ρ' bW :=
              ih.whnfSound Γ b ty bW hb hwb
            cases heqW : dTmEqBool aW bW with
            | true =>
              rw [hEqA ρ hsat, hEqB ρ hsat, dTmEqBoolSound heqW]
            | false =>
              rw [heqW] at h; dsimp only at h
              cases hlam : (match aW, bW with | .lam _ _, _ => true | _, .lam _ _ => true | _, _ => false) with
              | true =>
                rw [hlam] at h; dsimp only at h
                cases hpi : dWhnfToPi (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                    (dWhnfFuelBound 5 env sig WallMask.li Γ fuel) ty with
                | none => rw [hpi] at h; exact Bool.noConfusion h
                | some dc =>
                  cases dc with
                  | mk dom cod =>
                    rw [hpi] at h; dsimp only at h
                    have hPiEq := dWhnfToPiSoundSem (hSortI Γ) (ih.whnfSound Γ) hpi
                    have haWApp : ∀ ρ', SemCtxSat T (fun _ => 0) (.bind dom :: Γ) ρ' →
                        semTm T (fun _ => 0) ρ' (.app (shift 1 0 aW) (.var 0)) ∈ semTm T (fun _ => 0) ρ' cod := by
                      intro ρ' hs'
                      cases ρ' with
                      | nil => exact hs'.elim
                      | cons x xs =>
                        change zApp (semTm T (fun _ => 0) (x :: xs) (shift 1 0 aW)) x ∈ _
                        rw [semTmShift1]
                        exact zApp_mem (hPiEq xs hs'.2 ▸ hEqA xs hs'.2 ▸ ha xs hs'.2) hs'.1
                    have hbWApp : ∀ ρ', SemCtxSat T (fun _ => 0) (.bind dom :: Γ) ρ' →
                        semTm T (fun _ => 0) ρ' (.app (shift 1 0 bW) (.var 0)) ∈ semTm T (fun _ => 0) ρ' cod := by
                      intro ρ' hs'
                      cases ρ' with
                      | nil => exact hs'.elim
                      | cons x xs =>
                        change zApp (semTm T (fun _ => 0) (x :: xs) (shift 1 0 bW)) x ∈ _
                        rw [semTmShift1]
                        exact zApp_mem (hPiEq xs hs'.2 ▸ hEqB xs hs'.2 ▸ hb xs hs'.2) hs'.1
                    have hBodyEq := ih.convSound (.bind dom :: Γ)
                      (.app (shift 1 0 aW) (.var 0)) (.app (shift 1 0 bW) (.var 0)) cod haWApp hbWApp h
                    have haWPi : semTm T (fun _ => 0) ρ aW ∈
                        zPi (semTm T (fun _ => 0) ρ dom) (fun x => semTm T (fun _ => 0) (x :: ρ) cod) :=
                      hPiEq ρ hsat ▸ hEqA ρ hsat ▸ ha ρ hsat
                    have hbWPi : semTm T (fun _ => 0) ρ bW ∈
                        zPi (semTm T (fun _ => 0) ρ dom) (fun x => semTm T (fun _ => 0) (x :: ρ) cod) :=
                      hPiEq ρ hsat ▸ hEqB ρ hsat ▸ hb ρ hsat
                    rw [hEqA ρ hsat, hEqB ρ hsat, ← zEta haWPi, ← zEta hbWPi]
                    apply zLam_congr
                    intro x hx
                    have h1 := hBodyEq (x :: ρ) ⟨hx, hsat⟩
                    change zApp (semTm T (fun _ => 0) (x :: ρ) (shift 1 0 aW)) x =
                           zApp (semTm T (fun _ => 0) (x :: ρ) (shift 1 0 bW)) x at h1
                    rw [semTmShift1, semTmShift1] at h1
                    exact h1
              | false =>
                rw [hlam] at h; dsimp only at h
                have hNeutral :
                    (match unappDTm aW, unappDTm bW with
                     | (.var k₁, sp₁), (.var k₂, sp₂) =>
                       match natEqBool k₁ k₂ with
                       | false => false
                       | true =>
                         match lookupTy Γ k₁ with
                         | none => false
                         | some hTy =>
                           dCheckConvSpine (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                             (dWhnfFuelBound 5 env sig WallMask.li Γ fuel)
                             (dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel)
                             (dConvFuelBound 5 env sig WallMask.li Γ fuel)
                             (.var k₁) (.var k₁) hTy sp₁ sp₂ ty
                     | (.const id₁ ls₁, sp₁), (.const id₂ ls₂, sp₂) =>
                       match natEqBool id₁ id₂ with
                       | false => false
                       | true =>
                         match sig.tyOf id₁ with
                         | none => false
                         | some cty =>
                           match natEqBool ls₁.length (sig.arity id₁) &&
                               wallLeBool (sig.wallOf id₁) WallMask.li &&
                               constInstLevelsOkBool 5 env sig fuel id₁ ls₁ &&
                               levelListEqDec ls₁ ls₂ with
                           | false => false
                           | true =>
                             dCheckConvSpine (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                               (dWhnfFuelBound 5 env sig WallMask.li Γ fuel)
                               (dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel)
                               (dConvFuelBound 5 env sig WallMask.li Γ fuel)
                               (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) cty) sp₁ sp₂ ty
                     | (.ind t₁ ls₁, sp₁), (.ind t₂ ls₂, sp₂) =>
                       match natEqBool t₁ t₂ with
                       | false => false
                       | true =>
                         match env t₁ with
                         | none => false
                         | some d =>
                           match natEqBool ls₁.length d.univParams &&
                               indInstLevelsOkBool 5 d ls₁ &&
                               levelListEqDec ls₁ ls₂ with
                           | false => false
                           | true =>
                             dCheckConvSpine (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                               (dWhnfFuelBound 5 env sig WallMask.li Γ fuel)
                               (dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel)
                               (dConvFuelBound 5 env sig WallMask.li Γ fuel)
                               (.ind t₁ ls₁) (.ind t₁ ls₂) (indArity d ls₁) sp₁ sp₂ ty
                     | (.ctor t₁ c₁ ls₁, sp₁), (.ctor t₂ c₂ ls₂, sp₂) =>
                       match natEqBool t₁ t₂ && natEqBool c₁ c₂ with
                       | false => false
                       | true =>
                         match env t₁ with
                         | none => false
                         | some d =>
                           match getCtorDesc d.ctors c₁ with
                           | none => false
                           | some c =>
                             match natEqBool ls₁.length d.univParams &&
                                 indInstLevelsOkBool 5 d ls₁ &&
                                 levelListEqDec ls₁ ls₂ with
                             | false => false
                             | true =>
                               dCheckConvSpine (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                                 (dWhnfFuelBound 5 env sig WallMask.li Γ fuel)
                                 (dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel)
                                 (dConvFuelBound 5 env sig WallMask.li Γ fuel)
                                 (.ctor t₁ c₁ ls₁) (.ctor t₁ c₁ ls₂) (ctorType t₁ d c ls₁) sp₁ sp₂ ty
                     | (.recTm t₁ ls₁, sp₁), (.recTm t₂ ls₂, sp₂) =>
                       match natEqBool t₁ t₂ with
                       | false => false
                       | true =>
                         match env t₁ with
                         | none => false
                         | some d =>
                           match natEqBool ls₁.length (recLevelArity d) &&
                               recInstLevelsOkBool 5 d ls₁ &&
                               levelListEqDec ls₁ ls₂ with
                           | false => false
                           | true =>
                             dCheckConvSpine (dSortOfFuelBound 5 env sig WallMask.li Γ fuel)
                               (dWhnfFuelBound 5 env sig WallMask.li Γ fuel)
                               (dCheckFuelBoundCore 5 env sig WallMask.li Γ fuel)
                               (dConvFuelBound 5 env sig WallMask.li Γ fuel)
                               (.recTm t₁ ls₁) (.recTm t₁ ls₂) (recType t₁ d ls₁) sp₁ sp₂ ty
                     | _, _ => false) = true →
                    semTm T (fun _ => 0) ρ aW = semTm T (fun _ => 0) ρ bW := by
                  intro hneu
                  cases hua : unappDTm aW with
                  | mk ha0 spa =>
                    cases hub : unappDTm bW with
                    | mk hb0 spb =>
                      rw [hua, hub] at hneu
                      have haE := appListUnappDTm aW; rw [hua] at haE
                      have hbE := appListUnappDTm bW; rw [hub] at hbE
                      cases ha0 with
                      | var k₁ =>
                        cases hb0 with
                        | var k₂ =>
                          dsimp only at hneu
                          cases hk : natEqBool k₁ k₂ with
                          | false => rw [hk] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [hk] at hneu; dsimp only at hneu
                            have hkEq := natEqBoolTrue hk; subst hkEq
                            cases hlu : lookupTy Γ k₁ with
                            | none => rw [hlu] at hneu; exact Bool.noConfusion hneu
                            | some hTy =>
                              rw [hlu] at hneu; dsimp only at hneu
                              have hSp := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ) (hCheckMemI Γ) (ih.convSound Γ)
                                (f₁ := .var k₁) (f₂ := .var k₁) (fTy := hTy) (sp₁ := spa) (sp₂ := spb) (U := ty)
                                (fun ρ' hs' => ⟨rfl, semCtxSatLookupTy hs' hlu⟩) hneu ρ hsat
                              rw [← haE, ← hbE]; exact hSp.1
                        | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hneu
                      | const id₁ ls₁ =>
                        cases hb0 with
                        | const id₂ ls₂ =>
                          dsimp only at hneu
                          cases hid : natEqBool id₁ id₂ with
                          | false => rw [hid] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [hid] at hneu; dsimp only at hneu
                            have hidEq := natEqBoolTrue hid; subst hidEq
                            cases hty : sig.tyOf id₁ with
                            | none => rw [hty] at hneu; exact Bool.noConfusion hneu
                            | some cty =>
                              rw [hty] at hneu; dsimp only at hneu
                              cases hc : natEqBool ls₁.length (sig.arity id₁) &&
                                  wallLeBool (sig.wallOf id₁) WallMask.li &&
                                  constInstLevelsOkBool 5 env sig fuel id₁ ls₁ &&
                                  levelListEqDec ls₁ ls₂ with
                              | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                              | true =>
                                rw [hc] at hneu; dsimp only at hneu
                                have ⟨h123, hll⟩ := boolAndTrue hc
                                have ⟨h12, hok⟩ := boolAndTrue h123
                                have ⟨hlen, hwl⟩ := boolAndTrue h12
                                have hSp := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ) (hCheckMemI Γ) (ih.convSound Γ)
                                  (f₁ := .const id₁ ls₁) (f₂ := .const id₁ ls₂) (fTy := instUnivTm (levelAt ls₁) cty)
                                  (sp₁ := spa) (sp₂ := spb) (U := ty)
                                  (fun ρ' _ => ⟨congrArg (T.constVal id₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                                    rw [semTmClosed0 T (fun _ => 0) _ ρ' (instUnivClosed (levelAt ls₁) 0 cty (hM.constClosedTy id₁ cty hty (wallLeLiEq hwl)))]
                                    exact hM.constMem (fun _ => 0) id₁ ls₁ cty hty (natEqBoolTrue hlen)
                                      (wallLeLiEq hwl) (constInstLevelsOkBoolSound hok)⟩) hneu ρ hsat
                                rw [← haE, ← hbE]; exact hSp.1
                        | var _ | sort _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hneu
                      | ind t₁ ls₁ =>
                        cases hb0 with
                        | ind t₂ ls₂ =>
                          dsimp only at hneu
                          cases ht1 : natEqBool t₁ t₂ with
                          | false => rw [ht1] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [ht1] at hneu; dsimp only at hneu
                            have htEq := natEqBoolTrue ht1; subst htEq
                            cases hd : env t₁ with
                            | none => rw [hd] at hneu; exact Bool.noConfusion hneu
                            | some d =>
                              rw [hd] at hneu; dsimp only at hneu
                              cases hc : natEqBool ls₁.length d.univParams &&
                                  indInstLevelsOkBool 5 d ls₁ && levelListEqDec ls₁ ls₂ with
                              | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                              | true =>
                                rw [hc] at hneu; dsimp only at hneu
                                have ⟨h12, hll⟩ := boolAndTrue hc
                                have ⟨hlen, hok⟩ := boolAndTrue h12
                                have hSp := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ) (hCheckMemI Γ) (ih.convSound Γ)
                                  (f₁ := .ind t₁ ls₁) (f₂ := .ind t₁ ls₂) (fTy := indArity d ls₁)
                                  (sp₁ := spa) (sp₂ := spb) (U := ty)
                                  (fun ρ' _ => ⟨congrArg (T.indVal t₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                                    rw [semTmClosed0 T (fun _ => 0) _ ρ' (indArityClosed (hM.indWf t₁ d hd) ls₁)]
                                    exact hM.indMem (fun _ => 0) t₁ ls₁ d hd (natEqBoolTrue hlen) (indInstLevelsOkBoolSound hok)⟩)
                                  hneu ρ hsat
                                rw [← haE, ← hbE]; exact hSp.1
                        | var _ | sort _ | const _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hneu
                      | ctor t₁ c₁ ls₁ =>
                        cases hb0 with
                        | ctor t₂ c₂ ls₂ =>
                          dsimp only at hneu
                          cases htc : natEqBool t₁ t₂ && natEqBool c₁ c₂ with
                          | false => rw [htc] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [htc] at hneu; dsimp only at hneu
                            have ⟨ht1, hc1⟩ := boolAndTrue htc
                            have htEq := natEqBoolTrue ht1; subst htEq
                            have hcEq := natEqBoolTrue hc1; subst hcEq
                            cases hd : env t₁ with
                            | none => rw [hd] at hneu; exact Bool.noConfusion hneu
                            | some d =>
                              rw [hd] at hneu; dsimp only at hneu
                              cases hgc : getCtorDesc d.ctors c₁ with
                              | none => rw [hgc] at hneu; exact Bool.noConfusion hneu
                              | some c =>
                                rw [hgc] at hneu; dsimp only at hneu
                                cases hc : natEqBool ls₁.length d.univParams &&
                                    indInstLevelsOkBool 5 d ls₁ && levelListEqDec ls₁ ls₂ with
                                | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                                | true =>
                                  rw [hc] at hneu; dsimp only at hneu
                                  have ⟨h12, hll⟩ := boolAndTrue hc
                                  have ⟨hlen, hok⟩ := boolAndTrue h12
                                  have hSp := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ) (hCheckMemI Γ) (ih.convSound Γ)
                                    (f₁ := .ctor t₁ c₁ ls₁) (f₂ := .ctor t₁ c₁ ls₂) (fTy := ctorType t₁ d c ls₁)
                                    (sp₁ := spa) (sp₂ := spb) (U := ty)
                                    (fun ρ' _ => ⟨congrArg (T.ctorVal t₁ c₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                                      rw [semTmClosed0 T (fun _ => 0) _ ρ' (ctorTypeClosed (hM.indWf t₁ d hd) hgc ls₁)]
                                      exact hM.ctorMem (fun _ => 0) t₁ c₁ ls₁ d c hd hgc (natEqBoolTrue hlen) (indInstLevelsOkBoolSound hok)⟩)
                                    hneu ρ hsat
                                  rw [← haE, ← hbE]; exact hSp.1
                        | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | recTm _ _ => exact Bool.noConfusion hneu
                      | recTm t₁ ls₁ =>
                        cases hb0 with
                        | recTm t₂ ls₂ =>
                          dsimp only at hneu
                          cases ht1 : natEqBool t₁ t₂ with
                          | false => rw [ht1] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [ht1] at hneu; dsimp only at hneu
                            have htEq := natEqBoolTrue ht1; subst htEq
                            cases hd : env t₁ with
                            | none => rw [hd] at hneu; exact Bool.noConfusion hneu
                            | some d =>
                              rw [hd] at hneu; dsimp only at hneu
                              cases hc : natEqBool ls₁.length (recLevelArity d) &&
                                  recInstLevelsOkBool 5 d ls₁ && levelListEqDec ls₁ ls₂ with
                              | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                              | true =>
                                rw [hc] at hneu; dsimp only at hneu
                                have ⟨h12, hll⟩ := boolAndTrue hc
                                have ⟨hlen, hok⟩ := boolAndTrue h12
                                have hSp := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ) (hCheckMemI Γ) (ih.convSound Γ)
                                  (f₁ := .recTm t₁ ls₁) (f₂ := .recTm t₁ ls₂) (fTy := recType t₁ d ls₁)
                                  (sp₁ := spa) (sp₂ := spb) (U := ty)
                                  (fun ρ' _ => ⟨congrArg (T.recVal t₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                                    rw [semTmClosed0 T (fun _ => 0) _ ρ' (recTypeClosed (hM.indWf t₁ d hd) ls₁)]
                                    exact hM.recMem (fun _ => 0) t₁ ls₁ d hd (natEqBoolTrue hlen) (recInstLevelsOkBoolSound hok)⟩)
                                  hneu ρ hsat
                                rw [← haE, ← hbE]; exact hSp.1
                        | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | ctor _ _ _ => exact Bool.noConfusion hneu
                      | sort _ | pi _ _ | lam _ _ | app _ _ | letBind _ _ _ | fix _ _ =>
                        exact Bool.noConfusion hneu
                rw [hEqA ρ hsat, hEqB ρ hsat]
                cases aW with
                | sort l₁ =>
                  cases bW with
                  | sort l₂ =>
                    have ⟨hl, _⟩ := boolAndTrue h
                    exact congrArg zU (levelEqDecSound hl (fun _ => 0))
                  | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                  | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hNeutral h
                | pi A₁ B₁ =>
                  cases bW with
                  | pi A₂ B₂ =>
                    dsimp only at h
                    cases hs1 : dSortOfFuelBound 5 env sig WallMask.li Γ fuel A₁ with
                    | none => rw [hs1] at h; exact Bool.noConfusion h
                    | some l₁ =>
                      cases hs2 : dSortOfFuelBound 5 env sig WallMask.li Γ fuel A₂ with
                      | none => rw [hs1, hs2] at h; exact Bool.noConfusion h
                      | some l₁' =>
                        rw [hs1, hs2] at h; dsimp only at h
                        cases hAchk : levelEqDec l₁ l₁' && dConvFuelBound 5 env sig WallMask.li Γ fuel A₁ A₂ (.sort l₁) with
                        | false => rw [hAchk] at h; exact Bool.noConfusion h
                        | true =>
                          rw [hAchk] at h; dsimp only at h
                          have ⟨hlA, hcvA⟩ := boolAndTrue hAchk
                          have hLvlA := levelEqDecSound hlA (fun _ => 0)
                          have hEqDom := ih.convSound Γ A₁ A₂ (.sort l₁) (hSortI Γ A₁ l₁ hs1)
                            (fun ρ' hs' => by change semTm T (fun _ => 0) ρ' A₂ ∈ zU (evalLevel (fun _ => 0) l₁); rw [hLvlA]; exact hSortI Γ A₂ l₁' hs2 ρ' hs')
                            hcvA ρ hsat
                          cases hsB1 : dSortOfFuelBound 5 env sig WallMask.li (.bind A₁ :: Γ) fuel B₁ with
                          | none => rw [hsB1] at h; exact Bool.noConfusion h
                          | some l₂ =>
                            cases hsB2 : dSortOfFuelBound 5 env sig WallMask.li (.bind A₁ :: Γ) fuel B₂ with
                            | none => rw [hsB1, hsB2] at h; exact Bool.noConfusion h
                            | some l₂' =>
                              rw [hsB1, hsB2] at h; dsimp only at h
                              have ⟨hB12, _⟩ := boolAndTrue h
                              have ⟨hlB, hcvB⟩ := boolAndTrue hB12
                              have hLvlB := levelEqDecSound hlB (fun _ => 0)
                              have hEqCod := ih.convSound (.bind A₁ :: Γ) B₁ B₂ (.sort l₂)
                                (hSortI (.bind A₁ :: Γ) B₁ l₂ hsB1)
                                (fun ρ' hs' => by change semTm T (fun _ => 0) ρ' B₂ ∈ zU (evalLevel (fun _ => 0) l₂); rw [hLvlB]; exact hSortI (.bind A₁ :: Γ) B₂ l₂' hsB2 ρ' hs')
                                hcvB
                              change zPi (semTm T (fun _ => 0) ρ A₁) (fun x => semTm T (fun _ => 0) (x :: ρ) B₁) =
                                     zPi (semTm T (fun _ => 0) ρ A₂) (fun x => semTm T (fun _ => 0) (x :: ρ) B₂)
                              rw [← hEqDom]
                              exact zPi_congr (fun x hx => hEqCod (x :: ρ) ⟨hx, hsat⟩)
                  | var _ | sort _ | const _ _ | ind _ _ | lam _ _ | app _ _
                  | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hNeutral h
                | fix _ _ =>
                  cases bW with
                  | fix _ _ => exact Bool.noConfusion h
                  | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                  | letBind _ _ _ | ctor _ _ _ | recTm _ _ => exact hNeutral h
                | var _ | const _ _ | ind _ _ | lam _ _ | app _ _
                | letBind _ _ _ | ctor _ _ _ | recTm _ _ => exact hNeutral h

private theorem semCheckBoundAtAll {T : SemTables} {env : DescIndEnv} {sig : DSig}
    (hM : SemModelOk T env sig) : ∀ fuel, SemCheckBoundAt T env sig fuel
  | 0 => semCheckBoundAtZero
  | fuel + 1 => semCheckBoundAtStep hM (semCheckBoundAtAll hM fuel)

/-- Direct semantic soundness of `dCheckFuelBound 5` into `fullTables`. -/
theorem dCheckFuelBoundSemSound {env : DescIndEnv} {sig : DSig}
    (hEnv : PureLiEnvWf 5 env sig) (hSig : PureLiSigWf 5 env sig)
    {fuel : Nat} {t ty : DTm}
    (h : dCheckFuelBound 5 env sig WallMask.li [] fuel t ty = true) :
    SemTyped env (fullTables env sig hSig) (fun _ => 0) [] t
      (semTm (fullTables env sig hSig) (fun _ => 0) [] ty) :=
  (semCheckBoundAtAll (fullTablesModelOk hEnv hSig) fuel).checkSound [] t ty (boolAndTrue h).1 [] trivial

/-- **Theorem 2a (`xingCheckerBoundConsistent`)**: Consistency of the universe-bounded fuel checker
    `dCheckFuelBound 5` under `PureLiEnvWf 5` and `PureLiSigWf 5`:
    for all `fuel` and all terms `t`, `dCheckFuelBound 5 env sig WallMask.li [] fuel t (.ind emptyTag []) = false`. -/
theorem xingCheckerBoundConsistent {env : DescIndEnv} {sig : DSig} {emptyTag : Nat}
    (hEnv : PureLiEnvWf 5 env sig) (hSig : PureLiSigWf 5 env sig)
    (hFalse : env emptyTag = some descFalse) :
    ∀ fuel t, dCheckFuelBound 5 env sig WallMask.li [] fuel t (.ind emptyTag []) = false := by
  intro fuel t
  cases h : dCheckFuelBound 5 env sig WallMask.li [] fuel t (.ind emptyTag []) with
  | false => rfl
  | true =>
    exfalso
    have hMem := semTypedMem (dCheckFuelBoundSemSound hEnv hSig h)
    rw [semTmDescFalseEmpty hEnv hSig hFalse] at hMem
    exact zNotMemEmpty _ hMem

/-- **Mixed-Signature Zero-Pollution Theorem 2a (`xingCheckerBoundMixedConsistent`)**:
    Over any mixed-wall signature `sig` whose `WallMask.li` projection `sigFilterLi sig` is
    well-formed, `dCheckFuelBound 5` at `WallMask.li` rejects every closed term at `descFalse`
    for all fuel budgets. -/
theorem xingCheckerBoundMixedConsistent {env : DescIndEnv} {sig : DSig} {emptyTag : Nat}
    (hEnv : PureLiEnvWf 5 env (sigFilterLi sig)) (hSig : PureLiSigWf 5 env (sigFilterLi sig))
    (hFalse : env emptyTag = some descFalse) :
    ∀ fuel t, dCheckFuelBound 5 env sig WallMask.li [] fuel t (.ind emptyTag []) = false := by
  intro fuel t
  cases h : dCheckFuelBound 5 env sig WallMask.li [] fuel t (.ind emptyTag []) with
  | false => rfl
  | true =>
    exfalso
    have hM := semModelOkOfSigFilterLi (fullTablesModelOk hEnv hSig)
    have hMem := semTypedMem ((semCheckBoundAtAll hM fuel).checkSound [] t (.ind emptyTag [])
      (boolAndTrue h).1 [] trivial)
    rw [semTmDescFalseEmpty hEnv hSig hFalse] at hMem
    exact zNotMemEmpty _ hMem

end Dao.Analysis.Logic.XingConsistency.CheckerBound
