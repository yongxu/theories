import Init

set_option autoImplicit false
set_option genInjectivity false

/-!
CompCert-lite operational semantics simulation proof (`Src → Anf → Wasm`).

Proves forward operational semantics preservation from a typed de Bruijn source
language (with `Prop`/type relevance erasure, trailing-proof zero-argument thunk
preservation, and lazy `False.elim` / runtime traps under binders) through
ANF lowering to a formal WASM stack-machine subset, using `Init`-only strictly
`0`-axiom (`[]`) Lean `4.30.0-rc2` definitions and proofs.

Also includes concrete positive witnesses and negative mutant counterexamples
refuting eager trailing-proof PAP evaluation and eager `False.elim` trapping.
-/

namespace OperationalSimulation

/-- Source types distinguishing retained computational values/arrows from erased `Prop`/`Sort`. -/
inductive Ty where
  | nat
  | prop
  | sort
  | arrow (dom cod : Ty)
  deriving DecidableEq, Repr

def isErased : Ty → Bool
  | .nat => false
  | .prop => true
  | .sort => true
  | .arrow _ _ => false

/-- Typed source language with `Prop`/type binders, `False.elim`, and runtime traps. -/
inductive SrcExpr where
  | lit (n : Nat)
  | proof
  | typeVal
  | falseElim (ret : Ty) (proofTerm : SrcExpr)
  | trap (ret : Ty)
  | var (idx : Nat)
  | add (a b : SrcExpr)
  | letE (ty : Ty) (val body : SrcExpr)
  | lam (dom : Ty) (body : SrcExpr)
  | app (dom : Ty) (fn arg : SrcExpr)
  deriving DecidableEq, Repr

/-- Syntactic purity guard for erased (`Prop`/`Sort`) arguments and let-RHSs:
    proof terms, type values, variables, and lambdas evaluate cleanly without trapping. -/
def isPureErased : SrcExpr → Bool
  | .lit _ => false
  | .proof => true
  | .typeVal => true
  | .falseElim _ _ => false
  | .trap _ => false
  | .var _ => true
  | .add _ _ => false
  | .letE _ _ _ => false
  | .lam _ _ => true
  | .app _ _ _ => false

def tyEq : Ty → Ty → Bool
  | .nat, a =>
    match a with
    | .nat => true
    | .prop => false
    | .sort => false
    | .arrow _ _ => false
  | .prop, a =>
    match a with
    | .nat => false
    | .prop => true
    | .sort => false
    | .arrow _ _ => false
  | .sort, a =>
    match a with
    | .nat => false
    | .prop => false
    | .sort => true
    | .arrow _ _ => false
  | .arrow d1 c1, a =>
    match a with
    | .nat => false
    | .prop => false
    | .sort => false
    | .arrow d2 c2 =>
      match tyEq d1 d2 with
      | true => tyEq c1 c2
      | false => false

private theorem tyEq_sound {a b : Ty} (h : tyEq a b = true) : a = b := by
  induction a generalizing b with
  | nat => cases b <;> first | rfl | cases h
  | prop => cases b <;> first | rfl | cases h
  | sort => cases b <;> first | rfl | cases h
  | arrow d1 c1 ihd ihc =>
    cases b with
    | arrow d2 c2 =>
      dsimp only [tyEq] at h
      cases hd : tyEq d1 d2 with
      | false => rw [hd] at h; cases h
      | true =>
        rw [hd] at h
        rw [ihd hd, ihc h]
    | nat | prop | sort => cases h

def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/-- Type checker for the source fragment enforcing relevance-safe erased arguments. -/
def inferSrcTy (Γ : List Ty) : SrcExpr → Option Ty
  | .lit _ => some .nat
  | .proof => some .prop
  | .typeVal => some .sort
  | .falseElim ret p =>
    match inferSrcTy Γ p with
    | some .prop =>
      match isPureErased p with
      | true => some ret
      | false => none
    | some .nat => none
    | some .sort => none
    | some (.arrow _ _) => none
    | none => none
  | .trap ret => some ret
  | .var idx => listGet? Γ idx
  | .add a b =>
    match inferSrcTy Γ a with
    | some .nat =>
      match inferSrcTy Γ b with
      | some .nat => some .nat
      | some .prop => none
      | some .sort => none
      | some (.arrow _ _) => none
      | none => none
    | some .prop => none
    | some .sort => none
    | some (.arrow _ _) => none
    | none => none
  | .letE ty val body =>
    match inferSrcTy Γ val with
    | some tv =>
      match tyEq tv ty with
      | true =>
        match isErased ty with
        | false => inferSrcTy (ty :: Γ) body
        | true =>
          match isPureErased val with
          | true => inferSrcTy (ty :: Γ) body
          | false => none
      | false => none
    | none => none
  | .lam dom body =>
    match inferSrcTy (dom :: Γ) body with
    | some cod => some (.arrow dom cod)
    | none => none
  | .app dom fn arg =>
    match inferSrcTy Γ fn with
    | some (.arrow d cod) =>
      match inferSrcTy Γ arg with
      | some ta =>
        match tyEq d dom, tyEq ta dom with
        | true, true =>
          match isErased dom with
          | false => some cod
          | true =>
            match isPureErased arg with
            | true => some cod
            | false => none
        | true, false => none
        | false, true => none
        | false, false => none
      | none => none
    | some .nat => none
    | some .prop => none
    | some .sort => none
    | none => none

def WellTyped (Γ : List Ty) (e : SrcExpr) (t : Ty) : Prop :=
  inferSrcTy Γ e = some t

inductive Outcome (α : Type) where
  | ok (v : α)
  | trap
  | outOfFuel
  deriving DecidableEq, Repr

inductive SrcVal where
  | nat (n : Nat)
  | erased
  | closure (dom : Ty) (body : SrcExpr) (env : List SrcVal)

def evalSrcWith (runApp : List SrcVal → SrcExpr → Outcome SrcVal)
    (env : List SrcVal) (e : SrcExpr) : Outcome SrcVal :=
  match e with
  | .lit n => .ok (.nat n)
  | .proof => .ok .erased
  | .typeVal => .ok .erased
  | .falseElim _ p =>
    match evalSrcWith runApp env p with
    | .ok _ => .trap
    | .trap => .trap
    | .outOfFuel => .outOfFuel
  | .trap _ => .trap
  | .var idx =>
    match listGet? env idx with
    | some v => .ok v
    | none => .trap
  | .add a b =>
    match evalSrcWith runApp env a with
    | .ok (.nat x) =>
      match evalSrcWith runApp env b with
      | .ok (.nat y) => .ok (.nat (x + y))
      | .ok .erased => .trap
      | .ok (.closure _ _ _) => .trap
      | .trap => .trap
      | .outOfFuel => .outOfFuel
    | .ok .erased => .trap
    | .ok (.closure _ _ _) => .trap
    | .trap => .trap
    | .outOfFuel => .outOfFuel
  | .letE _ val body =>
    match evalSrcWith runApp env val with
    | .ok vv => evalSrcWith runApp (vv :: env) body
    | .trap => .trap
    | .outOfFuel => .outOfFuel
  | .lam dom body => .ok (.closure dom body env)
  | .app _ fn arg =>
    match evalSrcWith runApp env fn with
    | .ok (.closure _ body cenv) =>
      match evalSrcWith runApp env arg with
      | .ok va => runApp (va :: cenv) body
      | .trap => .trap
      | .outOfFuel => .outOfFuel
    | .ok (.nat _) => .trap
    | .ok .erased => .trap
    | .trap => .trap
    | .outOfFuel => .outOfFuel

/-- Call-by-value big-step operational semantics for `SrcExpr`.
    Only function application decrements `fuel`; `lam` is lazy (never forces `body`). -/
def evalSrc : Nat → List SrcVal → SrcExpr → Outcome SrcVal
  | 0 => evalSrcWith (fun _ _ => .outOfFuel)
  | fuel' + 1 => evalSrcWith (evalSrc fuel')

private theorem evalSrc_lit (fuel : Nat) (env : List SrcVal) (n : Nat) :
    evalSrc fuel env (.lit n) = .ok (.nat n) := by cases fuel <;> rfl

private theorem evalSrc_proof (fuel : Nat) (env : List SrcVal) :
    evalSrc fuel env .proof = .ok .erased := by cases fuel <;> rfl

private theorem evalSrc_typeVal (fuel : Nat) (env : List SrcVal) :
    evalSrc fuel env .typeVal = .ok .erased := by cases fuel <;> rfl

private theorem evalSrc_falseElim (fuel : Nat) (env : List SrcVal) (r : Ty) (p : SrcExpr) :
    evalSrc fuel env (.falseElim r p) =
      match evalSrc fuel env p with
      | .ok _ => .trap
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by cases fuel <;> rfl

private theorem evalSrc_trap (fuel : Nat) (env : List SrcVal) (r : Ty) :
    evalSrc fuel env (.trap r) = .trap := by cases fuel <;> rfl

private theorem evalSrc_var (fuel : Nat) (env : List SrcVal) (idx : Nat) :
    evalSrc fuel env (.var idx) =
      match listGet? env idx with
      | some v => .ok v
      | none => .trap := by cases fuel <;> rfl

private theorem evalSrc_add (fuel : Nat) (env : List SrcVal) (a b : SrcExpr) :
    evalSrc fuel env (.add a b) =
      match evalSrc fuel env a with
      | .ok (.nat x) =>
        match evalSrc fuel env b with
        | .ok (.nat y) => .ok (.nat (x + y))
        | .ok .erased => .trap
        | .ok (.closure _ _ _) => .trap
        | .trap => .trap
        | .outOfFuel => .outOfFuel
      | .ok .erased => .trap
      | .ok (.closure _ _ _) => .trap
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by cases fuel <;> rfl

private theorem evalSrc_letE (fuel : Nat) (env : List SrcVal) (ty : Ty) (val body : SrcExpr) :
    evalSrc fuel env (.letE ty val body) =
      match evalSrc fuel env val with
      | .ok vv => evalSrc fuel (vv :: env) body
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by cases fuel <;> rfl

private theorem evalSrc_lam (fuel : Nat) (env : List SrcVal) (dom : Ty) (body : SrcExpr) :
    evalSrc fuel env (.lam dom body) = .ok (.closure dom body env) := by cases fuel <;> rfl

private theorem evalSrc_app (fuel : Nat) (env : List SrcVal) (dom : Ty) (fn arg : SrcExpr) :
    evalSrc fuel env (.app dom fn arg) =
      match evalSrc fuel env fn with
      | .ok (.closure _ body cenv) =>
        match evalSrc fuel env arg with
        | .ok va =>
          match fuel with
          | 0 => .outOfFuel
          | fuel' + 1 => evalSrc fuel' (va :: cenv) body
        | .trap => .trap
        | .outOfFuel => .outOfFuel
      | .ok (.nat _) => .trap
      | .ok .erased => .trap
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by cases fuel <;> rfl

/-- Erased-binder ANF IR: erased `Prop`/`Sort` locals occupy zero runtime slots,
    and erased-domain lambdas become zero-argument thunks (`thunk` / `forceThunk`). -/
inductive AnfExpr where
  | lit (n : Nat)
  | erased
  | trap
  | var (idx : Nat)
  | add (a b : AnfExpr)
  | letRetain (val body : AnfExpr)
  | letErase (body : AnfExpr)
  | lamRetain (body : AnfExpr)
  | thunk (body : AnfExpr)
  | appRetain (fn arg : AnfExpr)
  | forceThunk (fn : AnfExpr)
  deriving DecidableEq, Repr

/-- Lowering modes: `.sound` is the verified compiler; the two mutants model
    eager evaluation of trailing-proof PAPs and unguarded `False.elim` trapping. -/
inductive LowerMode where
  | sound
  | eagerTrailingProof
  | eagerFalseElim
  deriving DecidableEq, Repr

/-- Number of retained (`true`) slots preceding `idx` in `layout`. -/
def retainedIdx : List Bool → Nat → Nat
  | [], _ => 0
  | true :: _, 0 => 0
  | true :: bs, idx + 1 => retainedIdx bs idx + 1
  | false :: _, 0 => 0
  | false :: bs, idx + 1 => retainedIdx bs idx

def layoutOf : List Ty → List Bool
  | [] => []
  | t :: Γ => (!isErased t) :: layoutOf Γ

def lowerWith (mode : LowerMode) (layout : List Bool) : SrcExpr → AnfExpr
  | .lit n => .lit n
  | .proof => .erased
  | .typeVal => .erased
  | .falseElim _ _ => .trap
  | .trap _ => .trap
  | .var idx =>
    match listGet? layout idx with
    | some true => .var (retainedIdx layout idx)
    | some false => .erased
    | none => .erased
  | .add a b => .add (lowerWith mode layout a) (lowerWith mode layout b)
  | .letE ty val body =>
    match isErased ty with
    | true => .letErase (lowerWith mode (false :: layout) body)
    | false => .letRetain (lowerWith mode layout val) (lowerWith mode (true :: layout) body)
  | .lam dom body =>
    match mode with
    | .eagerFalseElim =>
      match body with
      | .falseElim _ _ => .trap
      | .lit _ | .proof | .typeVal | .trap _ | .var _ | .add _ _ | .letE _ _ _ | .lam _ _ | .app _ _ _ =>
        match isErased dom with
        | true => .thunk (lowerWith mode (false :: layout) body)
        | false => .lamRetain (lowerWith mode (true :: layout) body)
    | .sound =>
      match isErased dom with
      | true => .thunk (lowerWith mode (false :: layout) body)
      | false => .lamRetain (lowerWith mode (true :: layout) body)
    | .eagerTrailingProof =>
      match isErased dom with
      | true => lowerWith mode (false :: layout) body
      | false => .lamRetain (lowerWith mode (true :: layout) body)
  | .app dom fn arg =>
    match isErased dom with
    | true =>
      match mode with
      | .eagerTrailingProof => lowerWith mode layout fn
      | .sound => .forceThunk (lowerWith mode layout fn)
      | .eagerFalseElim => .forceThunk (lowerWith mode layout fn)
    | false => .appRetain (lowerWith mode layout fn) (lowerWith mode layout arg)

def lowerSrc : List Bool → SrcExpr → AnfExpr := lowerWith .sound

inductive AnfVal where
  | i64 (n : Nat)
  | erased
  | closure (body : AnfExpr) (env : List AnfVal)
  | thunk (body : AnfExpr) (env : List AnfVal)

def evalAnfWith (runApp : List AnfVal → AnfExpr → Outcome AnfVal)
    (env : List AnfVal) (e : AnfExpr) : Outcome AnfVal :=
  match e with
  | .lit n => .ok (.i64 n)
  | .erased => .ok .erased
  | .trap => .trap
  | .var idx =>
    match listGet? env idx with
    | some v => .ok v
    | none => .trap
  | .add a b =>
    match evalAnfWith runApp env a with
    | .ok (.i64 x) =>
      match evalAnfWith runApp env b with
      | .ok (.i64 y) => .ok (.i64 (x + y))
      | .ok .erased => .trap
      | .ok (.closure _ _) => .trap
      | .ok (.thunk _ _) => .trap
      | .trap => .trap
      | .outOfFuel => .outOfFuel
    | .ok .erased => .trap
    | .ok (.closure _ _) => .trap
    | .ok (.thunk _ _) => .trap
    | .trap => .trap
    | .outOfFuel => .outOfFuel
  | .letRetain val body =>
    match evalAnfWith runApp env val with
    | .ok vv => evalAnfWith runApp (vv :: env) body
    | .trap => .trap
    | .outOfFuel => .outOfFuel
  | .letErase body => evalAnfWith runApp env body
  | .lamRetain body => .ok (.closure body env)
  | .thunk body => .ok (.thunk body env)
  | .appRetain fn arg =>
    match evalAnfWith runApp env fn with
    | .ok (.closure body cenv) =>
      match evalAnfWith runApp env arg with
      | .ok va => runApp (va :: cenv) body
      | .trap => .trap
      | .outOfFuel => .outOfFuel
    | .ok (.i64 _) => .trap
    | .ok .erased => .trap
    | .ok (.thunk _ _) => .trap
    | .trap => .trap
    | .outOfFuel => .outOfFuel
  | .forceThunk fn =>
    match evalAnfWith runApp env fn with
    | .ok (.thunk body cenv) => runApp cenv body
    | .ok (.i64 _) => .trap
    | .ok .erased => .trap
    | .ok (.closure _ _) => .trap
    | .trap => .trap
    | .outOfFuel => .outOfFuel

def evalAnf : Nat → List AnfVal → AnfExpr → Outcome AnfVal
  | 0 => evalAnfWith (fun _ _ => .outOfFuel)
  | fuel' + 1 => evalAnfWith (evalAnf fuel')

private theorem evalAnf_lit (fuel : Nat) (env : List AnfVal) (n : Nat) :
    evalAnf fuel env (.lit n) = .ok (.i64 n) := by cases fuel <;> rfl

private theorem evalAnf_erased (fuel : Nat) (env : List AnfVal) :
    evalAnf fuel env .erased = .ok .erased := by cases fuel <;> rfl

private theorem evalAnf_trap (fuel : Nat) (env : List AnfVal) :
    evalAnf fuel env .trap = .trap := by cases fuel <;> rfl

private theorem evalAnf_var (fuel : Nat) (env : List AnfVal) (idx : Nat) :
    evalAnf fuel env (.var idx) =
      match listGet? env idx with
      | some v => .ok v
      | none => .trap := by cases fuel <;> rfl

private theorem evalAnf_add (fuel : Nat) (env : List AnfVal) (a b : AnfExpr) :
    evalAnf fuel env (.add a b) =
      match evalAnf fuel env a with
      | .ok (.i64 x) =>
        match evalAnf fuel env b with
        | .ok (.i64 y) => .ok (.i64 (x + y))
        | .ok .erased => .trap
        | .ok (.closure _ _) => .trap
        | .ok (.thunk _ _) => .trap
        | .trap => .trap
        | .outOfFuel => .outOfFuel
      | .ok .erased => .trap
      | .ok (.closure _ _) => .trap
      | .ok (.thunk _ _) => .trap
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by cases fuel <;> rfl

private theorem evalAnf_letRetain (fuel : Nat) (env : List AnfVal) (val body : AnfExpr) :
    evalAnf fuel env (.letRetain val body) =
      match evalAnf fuel env val with
      | .ok vv => evalAnf fuel (vv :: env) body
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by cases fuel <;> rfl

private theorem evalAnf_letErase (fuel : Nat) (env : List AnfVal) (body : AnfExpr) :
    evalAnf fuel env (.letErase body) = evalAnf fuel env body := by cases fuel <;> rfl

private theorem evalAnf_lamRetain (fuel : Nat) (env : List AnfVal) (body : AnfExpr) :
    evalAnf fuel env (.lamRetain body) = .ok (.closure body env) := by cases fuel <;> rfl

private theorem evalAnf_thunk (fuel : Nat) (env : List AnfVal) (body : AnfExpr) :
    evalAnf fuel env (.thunk body) = .ok (.thunk body env) := by cases fuel <;> rfl

private theorem evalAnf_appRetain (fuel : Nat) (env : List AnfVal) (fn arg : AnfExpr) :
    evalAnf fuel env (.appRetain fn arg) =
      match evalAnf fuel env fn with
      | .ok (.closure body cenv) =>
        match evalAnf fuel env arg with
        | .ok va =>
          match fuel with
          | 0 => .outOfFuel
          | fuel' + 1 => evalAnf fuel' (va :: cenv) body
        | .trap => .trap
        | .outOfFuel => .outOfFuel
      | .ok (.i64 _) => .trap
      | .ok .erased => .trap
      | .ok (.thunk _ _) => .trap
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by cases fuel <;> rfl

private theorem evalAnf_forceThunk (fuel : Nat) (env : List AnfVal) (fn : AnfExpr) :
    evalAnf fuel env (.forceThunk fn) =
      match evalAnf fuel env fn with
      | .ok (.thunk body cenv) =>
        match fuel with
        | 0 => .outOfFuel
        | fuel' + 1 => evalAnf fuel' cenv body
      | .ok (.i64 _) => .trap
      | .ok .erased => .trap
      | .ok (.closure _ _) => .trap
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by cases fuel <;> rfl

-- ---------- Stage 1 Simulation: Src → Anf ----------

mutual
  inductive SValSim : Ty → SrcVal → AnfVal → Prop where
    | nat (n : Nat) : SValSim .nat (.nat n) (.i64 n)
    | prop {sv : SrcVal} : SValSim .prop sv .erased
    | sort {sv : SrcVal} : SValSim .sort sv .erased
    | closure {dom cod : Ty} {Γ : List Ty} {body : SrcExpr}
        {senv : List SrcVal} {aenv : List AnfVal} :
        isErased dom = false →
        WellTyped (dom :: Γ) body cod →
        SEnvSim Γ senv aenv →
        SValSim (.arrow dom cod) (.closure dom body senv)
          (.closure (lowerSrc (true :: layoutOf Γ) body) aenv)
    | thunk {dom cod : Ty} {Γ : List Ty} {body : SrcExpr}
        {senv : List SrcVal} {aenv : List AnfVal} :
        isErased dom = true →
        WellTyped (dom :: Γ) body cod →
        SEnvSim Γ senv aenv →
        SValSim (.arrow dom cod) (.closure dom body senv)
          (.thunk (lowerSrc (false :: layoutOf Γ) body) aenv)

  inductive SEnvSim : List Ty → List SrcVal → List AnfVal → Prop where
    | nil : SEnvSim [] [] []
    | consRetain {t : Ty} {Γ : List Ty} {sv : SrcVal} {av : AnfVal}
        {senv : List SrcVal} {aenv : List AnfVal} :
        isErased t = false →
        SValSim t sv av →
        SEnvSim Γ senv aenv →
        SEnvSim (t :: Γ) (sv :: senv) (av :: aenv)
    | consErase {t : Ty} {Γ : List Ty} {sv : SrcVal}
        {senv : List SrcVal} {aenv : List AnfVal} :
        isErased t = true →
        SEnvSim Γ senv aenv →
        SEnvSim (t :: Γ) (sv :: senv) aenv
end

private theorem senvSim_lookup {Γ : List Ty} {senv : List SrcVal} {aenv : List AnfVal}
    (hEnv : SEnvSim Γ senv aenv) (idx : Nat) {t : Ty} (hGet : listGet? Γ idx = some t) :
    (∃ sv, listGet? senv idx = some sv) ∧
    (isErased t = false →
      ∃ sv av, listGet? senv idx = some sv ∧
        listGet? aenv (retainedIdx (layoutOf Γ) idx) = some av ∧
        SValSim t sv av) :=
  match hEnv, idx with
  | .nil, 0 => by cases hGet
  | .nil, _ + 1 => by cases hGet
  | .consRetain hNE hVal _, 0 => by
    cases hGet
    refine ⟨⟨_, rfl⟩, fun _ => ⟨_, _, rfl, ?_, hVal⟩⟩
    dsimp only [layoutOf]
    rw [hNE]
    rfl
  | .consRetain hNE _ hRest, k + 1 => by
    have ih := senvSim_lookup hRest k hGet
    refine ⟨ih.1, ?_⟩
    intro hEr
    obtain ⟨sv, av, hsv, hav, hSim⟩ := ih.2 hEr
    refine ⟨sv, av, hsv, ?_, hSim⟩
    dsimp only [layoutOf]
    rw [hNE]
    exact hav
  | .consErase hE _, 0 => by
    cases hGet
    refine ⟨⟨_, rfl⟩, fun hContra => ?_⟩
    rw [hE] at hContra
    cases hContra
  | .consErase hE hRest, k + 1 => by
    have ih := senvSim_lookup hRest k hGet
    refine ⟨ih.1, ?_⟩
    intro hEr
    obtain ⟨sv, av, hsv, hav, hSim⟩ := ih.2 hEr
    refine ⟨sv, av, hsv, ?_, hSim⟩
    dsimp only [layoutOf]
    rw [hE]
    exact hav

private theorem layoutOf_get {Γ : List Ty} {idx : Nat} {t : Ty}
    (h : listGet? Γ idx = some t) :
    listGet? (layoutOf Γ) idx = some (!isErased t) := by
  induction Γ generalizing idx with
  | nil => cases idx <;> cases h
  | cons g gs ih =>
    cases idx with
    | zero => cases h; rfl
    | succ k => exact ih h

private theorem pureErased_evals (fuel : Nat) {Γ : List Ty} {e : SrcExpr} {t : Ty}
    {senv : List SrcVal} {aenv : List AnfVal}
    (hPure : isPureErased e = true)
    (hWT : WellTyped Γ e t)
    (hEnv : SEnvSim Γ senv aenv) :
    ∃ sv, evalSrc fuel senv e = .ok sv := by
  cases e with
  | proof => exact ⟨.erased, evalSrc_proof fuel senv⟩
  | typeVal => exact ⟨.erased, evalSrc_typeVal fuel senv⟩
  | lam dom body => exact ⟨.closure dom body senv, evalSrc_lam fuel senv dom body⟩
  | var idx =>
    unfold WellTyped inferSrcTy at hWT
    have ⟨⟨sv, hsv⟩, _⟩ := senvSim_lookup hEnv idx hWT
    refine ⟨sv, ?_⟩
    rw [evalSrc_var, hsv]
  | lit _ | falseElim _ _ | trap _ | add _ _ | letE _ _ _ | app _ _ _ => cases hPure

private theorem senvSim_cons_erased {t : Ty} {sv : SrcVal} (hE : isErased t = true) :
    SValSim t sv .erased := by
  cases t with
  | prop => exact .prop
  | sort => exact .sort
  | nat | arrow _ _ => cases hE

private def SrcAnfGoal (fuel : Nat) : Prop :=
  ∀ (Γ : List Ty) (e : SrcExpr) (t : Ty) (senv : List SrcVal) (aenv : List AnfVal),
    WellTyped Γ e t →
    SEnvSim Γ senv aenv →
    match evalSrc fuel senv e with
    | .ok sv => ∃ av, evalAnf fuel aenv (lowerSrc (layoutOf Γ) e) = .ok av ∧ SValSim t sv av
    | .trap => evalAnf fuel aenv (lowerSrc (layoutOf Γ) e) = .trap
    | .outOfFuel => evalAnf fuel aenv (lowerSrc (layoutOf Γ) e) = .outOfFuel

private theorem src_to_anf_sim_step (fuel : Nat)
    (ihPrev : ∀ f, fuel = f + 1 → SrcAnfGoal f) :
    SrcAnfGoal fuel := by
  intro Γ e t senv aenv hWT hEnv
  induction e generalizing Γ t senv aenv with
  | lit n =>
    unfold WellTyped inferSrcTy at hWT
    cases hWT
    rw [evalSrc_lit]
    dsimp only [lowerSrc, lowerWith]
    rw [evalAnf_lit]
    exact ⟨.i64 n, rfl, .nat n⟩
  | proof =>
    unfold WellTyped inferSrcTy at hWT
    cases hWT
    rw [evalSrc_proof]
    dsimp only [lowerSrc, lowerWith]
    rw [evalAnf_erased]
    exact ⟨.erased, rfl, .prop⟩
  | typeVal =>
    unfold WellTyped inferSrcTy at hWT
    cases hWT
    rw [evalSrc_typeVal]
    dsimp only [lowerSrc, lowerWith]
    rw [evalAnf_erased]
    exact ⟨.erased, rfl, .sort⟩
  | falseElim ret p =>
    unfold WellTyped inferSrcTy at hWT
    cases hp : inferSrcTy Γ p with
    | none => rw [hp] at hWT; cases hWT
    | some tp =>
      cases tp with
      | prop =>
        rw [hp] at hWT
        dsimp only at hWT
        cases hPure : isPureErased p with
        | false => rw [hPure] at hWT; cases hWT
        | true =>
          have ⟨sv, hsv⟩ := pureErased_evals fuel hPure hp hEnv
          rw [evalSrc_falseElim, hsv]
          dsimp only [lowerSrc, lowerWith]
          exact evalAnf_trap fuel aenv
      | nat | sort | arrow _ _ => rw [hp] at hWT; cases hWT
  | trap ret =>
    rw [evalSrc_trap]
    dsimp only [lowerSrc, lowerWith]
    exact evalAnf_trap fuel aenv
  | var idx =>
    unfold WellTyped inferSrcTy at hWT
    have hLay := layoutOf_get hWT
    have ⟨⟨sv, hsv⟩, hRet⟩ := senvSim_lookup hEnv idx hWT
    rw [evalSrc_var, hsv]
    dsimp only [lowerSrc, lowerWith]
    rw [hLay]
    cases hE : isErased t with
    | true =>
      rw [Bool.not_true]
      dsimp only
      rw [evalAnf_erased]
      exact ⟨.erased, rfl, senvSim_cons_erased hE⟩
    | false =>
      have ⟨sv', av', hsv', hav', hSim⟩ := hRet hE
      rw [hsv] at hsv'
      cases hsv'
      rw [Bool.not_false]
      dsimp only
      rw [evalAnf_var, hav']
      exact ⟨av', rfl, hSim⟩
  | add a b iha ihb =>
    unfold WellTyped inferSrcTy at hWT
    cases ha : inferSrcTy Γ a with
    | none => rw [ha] at hWT; cases hWT
    | some ta =>
      cases ta with
      | nat =>
        cases hb : inferSrcTy Γ b with
        | none => rw [ha, hb] at hWT; cases hWT
        | some tb =>
          cases tb with
          | nat =>
            rw [ha, hb] at hWT
            cases hWT
            have rA := iha Γ .nat senv aenv ha hEnv
            have rB := ihb Γ .nat senv aenv hb hEnv
            dsimp only [lowerSrc] at rA rB
            rw [evalSrc_add]
            dsimp only [lowerSrc, lowerWith]
            rw [evalAnf_add]
            cases hEa : evalSrc fuel senv a with
            | trap => rw [hEa] at rA; rw [rA]
            | outOfFuel => rw [hEa] at rA; rw [rA]
            | ok sva =>
              rw [hEa] at rA
              obtain ⟨ava, hava, hSima⟩ := rA
              cases hSima with
              | nat nx =>
                rw [hava]
                cases hEb : evalSrc fuel senv b with
                | trap => rw [hEb] at rB; rw [rB]
                | outOfFuel => rw [hEb] at rB; rw [rB]
                | ok svb =>
                  rw [hEb] at rB
                  obtain ⟨avb, havb, hSimb⟩ := rB
                  cases hSimb with
                  | nat ny =>
                    rw [havb]
                    exact ⟨.i64 (nx + ny), rfl, .nat (nx + ny)⟩
          | prop | sort | arrow _ _ => rw [ha, hb] at hWT; cases hWT
      | prop | sort | arrow _ _ => rw [ha] at hWT; cases hWT
  | letE ty val body ihv ihb =>
    unfold WellTyped inferSrcTy at hWT
    cases hv : inferSrcTy Γ val with
    | none => rw [hv] at hWT; cases hWT
    | some tv =>
      rw [hv] at hWT
      dsimp only at hWT
      cases hEq : tyEq tv ty with
      | false => rw [hEq] at hWT; cases hWT
      | true =>
        rw [hEq] at hWT
        have hTvEq := tyEq_sound hEq
        subst hTvEq
        cases hE : isErased tv with
        | true =>
          rw [hE] at hWT
          dsimp only at hWT
          cases hGuard : isPureErased val with
          | false => rw [hGuard] at hWT; cases hWT
          | true =>
            rw [hGuard] at hWT
            have ⟨sv, hsv⟩ := pureErased_evals fuel hGuard hv hEnv
            have rB := ihb (tv :: Γ) t (sv :: senv) aenv hWT (.consErase hE hEnv)
            rw [evalSrc_letE, hsv]
            dsimp only [lowerSrc, lowerWith]
            rw [hE]
            dsimp only
            rw [evalAnf_letErase]
            dsimp only [lowerSrc, layoutOf] at rB
            rw [hE] at rB
            exact rB
        | false =>
          rw [hE] at hWT
          dsimp only at hWT
          have rV := ihv Γ tv senv aenv hv hEnv
          dsimp only [lowerSrc] at rV
          rw [evalSrc_letE]
          dsimp only [lowerSrc, lowerWith]
          rw [hE]
          dsimp only
          rw [evalAnf_letRetain]
          cases hEv : evalSrc fuel senv val with
          | trap => rw [hEv] at rV; rw [rV]
          | outOfFuel => rw [hEv] at rV; rw [rV]
          | ok sv =>
            rw [hEv] at rV
            obtain ⟨av, hav, hSimv⟩ := rV
            have rB := ihb (tv :: Γ) t (sv :: senv) (av :: aenv) hWT (.consRetain hE hSimv hEnv)
            rw [hav]
            dsimp only [lowerSrc, layoutOf] at rB
            rw [hE] at rB
            exact rB
  | lam dom body _ =>
    unfold WellTyped inferSrcTy at hWT
    cases hb : inferSrcTy (dom :: Γ) body with
    | none => rw [hb] at hWT; cases hWT
    | some cod =>
      rw [hb] at hWT
      cases hWT
      rw [evalSrc_lam]
      dsimp only [lowerSrc, lowerWith]
      cases hE : isErased dom with
      | true =>
        dsimp only
        rw [evalAnf_thunk]
        exact ⟨_, rfl, .thunk hE hb hEnv⟩
      | false =>
        dsimp only
        rw [evalAnf_lamRetain]
        exact ⟨_, rfl, .closure hE hb hEnv⟩
  | app dom fn arg ihf iha =>
    unfold WellTyped inferSrcTy at hWT
    cases hf : inferSrcTy Γ fn with
    | none => rw [hf] at hWT; cases hWT
    | some tf =>
      cases tf with
      | arrow d cod =>
        cases ha : inferSrcTy Γ arg with
        | none => rw [hf, ha] at hWT; cases hWT
        | some ta =>
          rw [hf, ha] at hWT
          dsimp only at hWT
          cases hEd : tyEq d dom with
          | false =>
            cases hEa : tyEq ta dom with
            | false => rw [hEd, hEa] at hWT; cases hWT
            | true => rw [hEd, hEa] at hWT; cases hWT
          | true =>
            cases hEa : tyEq ta dom with
            | false => rw [hEd, hEa] at hWT; cases hWT
            | true =>
              rw [hEd, hEa] at hWT
              have hDEq := tyEq_sound hEd
              have hAEq := tyEq_sound hEa
              rw [hDEq] at hf
              rw [hAEq] at ha
              have rF := ihf Γ (.arrow dom cod) senv aenv hf hEnv
              dsimp only [lowerSrc] at rF
              cases hE : isErased dom with
              | true =>
                rw [hE] at hWT
                dsimp only at hWT
                cases hGuard : isPureErased arg with
                | false => rw [hGuard] at hWT; cases hWT
                | true =>
                  rw [hGuard] at hWT
                  cases hWT
                  have ⟨sva, hsva⟩ := pureErased_evals fuel hGuard ha hEnv
                  rw [evalSrc_app]
                  dsimp only [lowerSrc, lowerWith]
                  rw [hE]
                  dsimp only
                  rw [evalAnf_forceThunk]
                  cases hEf : evalSrc fuel senv fn with
                  | trap => rw [hEf] at rF; rw [rF]
                  | outOfFuel => rw [hEf] at rF; rw [rF]
                  | ok svf =>
                    rw [hEf] at rF
                    obtain ⟨avf, havf, hSimf⟩ := rF
                    cases hSimf with
                    | closure hEd' _ _ => rw [hE] at hEd'; cases hEd'
                    | thunk hEd' hBody hCEnv =>
                      rw [hsva, havf]
                      cases fuel with
                      | zero => rfl
                      | succ fuel' =>
                        have rBody := ihPrev fuel' rfl (dom :: _) _ t _ _ hBody (.consErase (sv := sva) hEd' hCEnv)
                        dsimp only [lowerSrc, layoutOf] at rBody
                        rw [hEd'] at rBody
                        exact rBody
              | false =>
                rw [hE] at hWT
                cases hWT
                have rA := iha Γ dom senv aenv ha hEnv
                dsimp only [lowerSrc] at rA
                rw [evalSrc_app]
                dsimp only [lowerSrc, lowerWith]
                rw [hE]
                dsimp only
                rw [evalAnf_appRetain]
                cases hEf : evalSrc fuel senv fn with
                | trap => rw [hEf] at rF; rw [rF]
                | outOfFuel => rw [hEf] at rF; rw [rF]
                | ok svf =>
                  rw [hEf] at rF
                  obtain ⟨avf, havf, hSimf⟩ := rF
                  cases hSimf with
                  | thunk hEd' _ _ => rw [hE] at hEd'; cases hEd'
                  | closure hEd' hBody hCEnv =>
                    rw [havf]
                    cases hEaEval : evalSrc fuel senv arg with
                    | trap => rw [hEaEval] at rA; rw [rA]
                    | outOfFuel => rw [hEaEval] at rA; rw [rA]
                    | ok sva =>
                      rw [hEaEval] at rA
                      obtain ⟨ava, hava, hSima⟩ := rA
                      rw [hava]
                      cases fuel with
                      | zero => rfl
                      | succ fuel' =>
                        have rBody := ihPrev fuel' rfl (dom :: _) _ t _ _ hBody (.consRetain hEd' hSima hCEnv)
                        dsimp only [lowerSrc, layoutOf] at rBody
                        rw [hEd'] at rBody
                        exact rBody
      | nat | prop | sort => rw [hf] at hWT; cases hWT

theorem src_to_anf_sim (fuel : Nat) : SrcAnfGoal fuel := by
  induction fuel with
  | zero => exact src_to_anf_sim_step 0 (fun _ h => nomatch h)
  | succ f ih => exact src_to_anf_sim_step (f + 1) (fun _ h => Nat.noConfusion h (fun heq => heq ▸ ih))

-- ---------- Stage 2: Formal WASM Stack-Machine Subset & Simulation ----------

inductive WasmVal where
  | i64 (n : Nat)
  | ref (addr : Nat)
  deriving DecidableEq, Repr

inductive HeapObj where
  | closure (fid : Nat) (env : List WasmVal)
  | thunk (fid : Nat) (env : List WasmVal)
  deriving DecidableEq, Repr

inductive WasmInstr where
  | i64Const (n : Nat)
  | i64Add
  | unreachable
  | localGet (slot : Nat)
  | localSet (slot : Nat)
  | mkClosure (fid capLen : Nat)
  | mkThunk (fid capLen : Nat)
  | callClosure
  | forceThunk
  deriving DecidableEq, Repr

abbrev WasmModule := List (List WasmInstr)

def setLocal : List WasmVal → Nat → WasmVal → List WasmVal
  | [], 0, v => [v]
  | _ :: xs, 0, v => v :: xs
  | [], n + 1, v => .i64 0 :: setLocal [] n v
  | x :: xs, n + 1, v => x :: setLocal xs n v

def popN : Nat → List WasmVal → List WasmVal → Option (List WasmVal × List WasmVal)
  | 0, stk, acc => some (acc, stk)
  | _ + 1, [], _ => none
  | n + 1, v :: stk, acc => popN n stk (v :: acc)

structure WasmState where
  locals : List WasmVal
  stack : List WasmVal
  heap : List HeapObj
  deriving DecidableEq, Repr

def execWith
    (runBody : WasmModule → List WasmVal → List WasmInstr → List HeapObj → Outcome WasmState)
    (mod : WasmModule) (locals : List WasmVal)
    (code : List WasmInstr) (stack : List WasmVal) (heap : List HeapObj) :
    Outcome WasmState :=
  match code with
  | [] => .ok ⟨locals, stack, heap⟩
  | instr :: rest =>
    match instr with
    | .i64Const n => execWith runBody mod locals rest (.i64 n :: stack) heap
    | .i64Add =>
      match stack with
      | .i64 y :: .i64 x :: stk' => execWith runBody mod locals rest (.i64 (x + y) :: stk') heap
      | .i64 _ :: .ref _ :: _ => .trap
      | .i64 _ :: [] => .trap
      | .ref _ :: _ => .trap
      | [] => .trap
    | .unreachable => .trap
    | .localGet slot =>
      match listGet? locals slot with
      | some v => execWith runBody mod locals rest (v :: stack) heap
      | none => .trap
    | .localSet slot =>
      match stack with
      | v :: stk' => execWith runBody mod (setLocal locals slot v) rest stk' heap
      | [] => .trap
    | .mkClosure fid capLen =>
      match popN capLen stack [] with
      | some (cap, stk') =>
        let addr := heap.length
        execWith runBody mod locals rest (.ref addr :: stk') (heap ++ [.closure fid cap])
      | none => .trap
    | .mkThunk fid capLen =>
      match popN capLen stack [] with
      | some (cap, stk') =>
        let addr := heap.length
        execWith runBody mod locals rest (.ref addr :: stk') (heap ++ [.thunk fid cap])
      | none => .trap
    | .callClosure =>
      match stack with
      | arg :: .ref addr :: stk' =>
        match listGet? heap addr with
        | some (.closure fid cap) =>
          match listGet? mod fid with
          | some bodyCode =>
            match runBody mod (cap ++ [arg]) bodyCode heap with
            | .ok ⟨_, [retVal], heap'⟩ =>
              execWith runBody mod locals rest (retVal :: stk') heap'
            | .ok ⟨_, [], _⟩ => .trap
            | .ok ⟨_, _ :: _ :: _, _⟩ => .trap
            | .trap => .trap
            | .outOfFuel => .outOfFuel
          | none => .trap
        | some (.thunk _ _) => .trap
        | none => .trap
      | _ :: .i64 _ :: _ => .trap
      | [_] => .trap
      | [] => .trap
    | .forceThunk =>
      match stack with
      | .ref addr :: stk' =>
        match listGet? heap addr with
        | some (.thunk fid cap) =>
          match listGet? mod fid with
          | some bodyCode =>
            match runBody mod cap bodyCode heap with
            | .ok ⟨_, [retVal], heap'⟩ =>
              execWith runBody mod locals rest (retVal :: stk') heap'
            | .ok ⟨_, [], _⟩ => .trap
            | .ok ⟨_, _ :: _ :: _, _⟩ => .trap
            | .trap => .trap
            | .outOfFuel => .outOfFuel
          | none => .trap
        | some (.closure _ _) => .trap
        | none => .trap
      | .i64 _ :: _ => .trap
      | [] => .trap

def execCode : Nat → WasmModule → List WasmVal → List WasmInstr → List WasmVal → List HeapObj →
    Outcome WasmState
  | 0 => execWith (fun _ _ _ _ => .outOfFuel)
  | fuel' + 1 => execWith (fun mod cap bodyCode heap => execCode fuel' mod cap bodyCode [] heap)

def captureInstrs : Nat → List WasmInstr
  | 0 => []
  | n + 1 => captureInstrs n ++ [.localGet n]

structure CompileOut where
  code : List WasmInstr
  mod : WasmModule
  deriving DecidableEq, Repr

def compileAnf (mod : WasmModule) (depth : Nat) : AnfExpr → CompileOut
  | .lit n => ⟨[.i64Const n], mod⟩
  | .erased => ⟨[.i64Const 0], mod⟩
  | .trap => ⟨[.unreachable], mod⟩
  | .var idx => ⟨[.localGet (depth - 1 - idx)], mod⟩
  | .add a b =>
    let ra := compileAnf mod depth a
    let rb := compileAnf ra.mod depth b
    ⟨ra.code ++ rb.code ++ [.i64Add], rb.mod⟩
  | .letRetain val body =>
    let rv := compileAnf mod depth val
    let rb := compileAnf rv.mod (depth + 1) body
    ⟨rv.code ++ [.localSet depth] ++ rb.code, rb.mod⟩
  | .letErase body => compileAnf mod depth body
  | .lamRetain body =>
    let rb := compileAnf mod (depth + 1) body
    let fid := rb.mod.length
    ⟨captureInstrs depth ++ [.mkClosure fid depth], rb.mod ++ [rb.code]⟩
  | .thunk body =>
    let rb := compileAnf mod depth body
    let fid := rb.mod.length
    ⟨captureInstrs depth ++ [.mkThunk fid depth], rb.mod ++ [rb.code]⟩
  | .appRetain fn arg =>
    let rf := compileAnf mod depth fn
    let ra := compileAnf rf.mod depth arg
    ⟨rf.code ++ ra.code ++ [.callClosure], ra.mod⟩
  | .forceThunk fn =>
    let rf := compileAnf mod depth fn
    ⟨rf.code ++ [.forceThunk], rf.mod⟩

def compileProg (e : AnfExpr) : CompileOut :=
  compileAnf [] 0 e

def evalWasmProg (fuel : Nat) (prog : CompileOut) : Outcome WasmVal :=
  match execCode fuel prog.mod [] prog.code [] [] with
  | .ok ⟨_, [v], _⟩ => .ok v
  | .ok ⟨_, [], _⟩ => .trap
  | .ok ⟨_, _ :: _ :: _, _⟩ => .trap
  | .trap => .trap
  | .outOfFuel => .outOfFuel

-- ---------- Stage 2 Simulation Proofs: Anf → Wasm ----------

private theorem list_getElem?_append_left {α : Type} (xs ys : List α) (i : Nat)
    (h : i < xs.length) : listGet? (xs ++ ys) i = listGet? xs i := by
  induction xs generalizing i with
  | nil => cases h
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ h)

private theorem list_getElem?_append_singleton {α : Type} (xs : List α) (x : α) :
    listGet? (xs ++ [x]) xs.length = some x := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem list_getElem?_some_lt {α : Type} (xs : List α) (i : Nat) {v : α}
    (h : listGet? xs i = some v) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases i <;> cases h
  | cons _ _ ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ k => exact Nat.succ_lt_succ (ih k h)

private theorem list_take_succ_self {α : Type} (xs : List α) (d : Nat) :
    (xs.take (d + 1)).take d = xs.take d := by
  induction xs generalizing d with
  | nil => cases d <;> rfl
  | cons _ _ ih =>
    cases d with
    | zero => rfl
    | succ k =>
      dsimp only [List.take_succ_cons]
      rw [ih k]

private theorem list_take_of_le {α : Type} (xs : List α) {n : Nat} (h : xs.length ≤ n) :
    xs.take n = xs := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons _ _ ih =>
    cases n with
    | zero => cases h
    | succ k =>
      dsimp only [List.take_succ_cons]
      rw [ih (Nat.le_of_succ_le_succ h)]

private theorem listGet_take_succ_lt {α : Type} (xs : List α) (k : Nat) (hk : k < xs.length) :
    ∃ v, listGet? xs k = some v ∧ xs.take (k + 1) = xs.take k ++ [v] := by
  induction xs generalizing k with
  | nil => cases hk
  | cons x xs ih =>
    cases k with
    | zero => exact ⟨x, rfl, rfl⟩
    | succ m =>
      obtain ⟨v, hv, hTake⟩ := ih m (Nat.lt_of_succ_lt_succ hk)
      refine ⟨v, hv, ?_⟩
      dsimp only [List.take_succ_cons]
      rw [hTake]
      rfl

private theorem list_getElem?_take_lt {α : Type} (xs : List α) (i n : Nat) (h : i < n) :
    listGet? (xs.take n) i = listGet? xs i := by
  induction xs generalizing i n with
  | nil => cases n <;> cases i <;> rfl
  | cons _ _ ih =>
    cases n with
    | zero => cases h
    | succ m =>
      cases i with
      | zero => rfl
      | succ j => exact ih j m (Nat.lt_of_succ_lt_succ h)

private theorem list_append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [List.cons_append]
    rw [ih]

private theorem list_append_singleton_get_last {α : Type} (xs : List α) (x : α) (n : Nat)
    (h : n = xs.length) : listGet? (xs ++ [x]) n = some x := by
  subst h
  exact list_getElem?_append_singleton xs x

private theorem list_append_length_succ {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [List.cons_append, List.length_cons]
    rw [ih]

private theorem list_append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [List.cons_append]
    rw [ih]

private theorem nat_pred_sub (a b : Nat) : a.pred - b = (a - b).pred := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.pred ih

private theorem nat_sub_succ_succ (a b : Nat) : (a + 1) - 1 - (b + 1) = a - 1 - b :=
  (nat_pred_sub a b).symm

private theorem nat_sub_sub_lt (n k : Nat) (hk : k < n) : n - 1 - k < n :=
  Nat.lt_of_le_of_lt (Nat.sub_le (n - 1) k) (Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.zero_lt_one)

private theorem nat_sub_lt_of_lt_eq {a b k : Nat} (hk : k < a) (hEq : a = b) :
    a - 1 - k < b := by
  rw [← hEq]
  exact nat_sub_sub_lt a k hk

def ModExtends (m₁ m₂ : WasmModule) : Prop :=
  ∃ suffix, m₂ = m₁ ++ suffix

def HeapExtends (h₁ h₂ : List HeapObj) : Prop :=
  ∃ suffix, h₂ = h₁ ++ suffix

private theorem modExtends_refl (m : WasmModule) : ModExtends m m :=
  ⟨[], (list_append_nil m).symm⟩

private theorem modExtends_trans {m₁ m₂ m₃ : WasmModule}
    (h12 : ModExtends m₁ m₂) (h23 : ModExtends m₂ m₃) : ModExtends m₁ m₃ := by
  obtain ⟨s1, rfl⟩ := h12
  obtain ⟨s2, rfl⟩ := h23
  exact ⟨s1 ++ s2, list_append_assoc m₁ s1 s2⟩

private theorem modExtends_get {m₁ m₂ : WasmModule} (hExt : ModExtends m₁ m₂)
    {fid : Nat} {c : List WasmInstr} (hGet : listGet? m₁ fid = some c) :
    listGet? m₂ fid = some c := by
  obtain ⟨suffix, rfl⟩ := hExt
  have hLt := list_getElem?_some_lt m₁ fid hGet
  rw [list_getElem?_append_left m₁ suffix fid hLt]
  exact hGet

private theorem heapExtends_refl (h : List HeapObj) : HeapExtends h h :=
  ⟨[], (list_append_nil h).symm⟩

private theorem heapExtends_trans {h₁ h₂ h₃ : List HeapObj}
    (h12 : HeapExtends h₁ h₂) (h23 : HeapExtends h₂ h₃) : HeapExtends h₁ h₃ := by
  obtain ⟨s1, rfl⟩ := h12
  obtain ⟨s2, rfl⟩ := h23
  exact ⟨s1 ++ s2, list_append_assoc h₁ s1 s2⟩

private theorem heapExtends_get {h₁ h₂ : List HeapObj} (hExt : HeapExtends h₁ h₂)
    {addr : Nat} {obj : HeapObj} (hGet : listGet? h₁ addr = some obj) :
    listGet? h₂ addr = some obj := by
  obtain ⟨suffix, rfl⟩ := hExt
  have hLt := list_getElem?_some_lt h₁ addr hGet
  rw [list_getElem?_append_left h₁ suffix addr hLt]
  exact hGet

private theorem compileAnf_extends (mod : WasmModule) (depth : Nat) (e : AnfExpr) :
    ModExtends mod (compileAnf mod depth e).mod := by
  induction e generalizing mod depth with
  | lit _ | erased | trap | var _ => exact modExtends_refl mod
  | add a b iha ihb =>
    exact modExtends_trans (iha mod depth) (ihb _ depth)
  | letRetain val body ihv ihb =>
    exact modExtends_trans (ihv mod depth) (ihb _ (depth + 1))
  | letErase body ihb => exact ihb mod depth
  | lamRetain body ihb =>
    exact modExtends_trans (ihb mod (depth + 1)) ⟨[_], rfl⟩
  | thunk body ihb =>
    exact modExtends_trans (ihb mod depth) ⟨[_], rfl⟩
  | appRetain fn arg ihf iha =>
    exact modExtends_trans (ihf mod depth) (iha _ depth)
  | forceThunk fn ihf => exact ihf mod depth

private theorem execWith_append
    (runBody : WasmModule → List WasmVal → List WasmInstr → List HeapObj → Outcome WasmState)
    (mod : WasmModule) (locals : List WasmVal)
    (c1 c2 : List WasmInstr) (stack : List WasmVal) (heap : List HeapObj) :
    execWith runBody mod locals (c1 ++ c2) stack heap =
      match execWith runBody mod locals c1 stack heap with
      | .ok st => execWith runBody mod st.locals c2 st.stack st.heap
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by
  induction c1 generalizing locals stack heap with
  | nil => rfl
  | cons instr rest ih =>
    cases instr with
    | i64Const n =>
      dsimp only [List.cons_append, execWith]
      exact ih locals (.i64 n :: stack) heap
    | i64Add =>
      dsimp only [List.cons_append, execWith]
      cases stack with
      | nil => rfl
      | cons y stk1 =>
        cases y with
        | ref _ => rfl
        | i64 yv =>
          cases stk1 with
          | nil => rfl
          | cons x stk2 =>
            cases x with
            | ref _ => rfl
            | i64 xv => exact ih locals (.i64 (xv + yv) :: stk2) heap
    | unreachable => rfl
    | localGet slot =>
      dsimp only [List.cons_append, execWith]
      cases _ : listGet? locals slot with
      | none => rfl
      | some v => exact ih locals (v :: stack) heap
    | localSet slot =>
      dsimp only [List.cons_append, execWith]
      cases stack with
      | nil => rfl
      | cons v stk' => exact ih (setLocal locals slot v) stk' heap
    | mkClosure fid capLen =>
      dsimp only [List.cons_append, execWith]
      cases _ : popN capLen stack [] with
      | none => rfl
      | some p => exact ih locals (.ref heap.length :: p.2) (heap ++ [.closure fid p.1])
    | mkThunk fid capLen =>
      dsimp only [List.cons_append, execWith]
      cases _ : popN capLen stack [] with
      | none => rfl
      | some p => exact ih locals (.ref heap.length :: p.2) (heap ++ [.thunk fid p.1])
    | callClosure =>
      dsimp only [List.cons_append, execWith]
      cases stack with
      | nil => rfl
      | cons arg stk1 =>
        cases stk1 with
        | nil => rfl
        | cons fnv stk' =>
          cases fnv with
          | i64 _ => rfl
          | ref addr =>
            dsimp only
            cases _ : listGet? heap addr with
            | none => rfl
            | some obj =>
              cases obj with
              | thunk _ _ => rfl
              | closure fid cap =>
                dsimp only
                cases _ : listGet? mod fid with
                | none => rfl
                | some bodyCode =>
                  dsimp only
                  cases _ : runBody mod (cap ++ [arg]) bodyCode heap with
                  | trap => rfl
                  | outOfFuel => rfl
                  | ok stBody =>
                    obtain ⟨locB, stkB, heapB⟩ := stBody
                    cases stkB with
                    | nil => rfl
                    | cons rv stkRest =>
                      cases stkRest with
                      | cons _ _ => rfl
                      | nil => exact ih locals (rv :: stk') heapB
    | forceThunk =>
      dsimp only [List.cons_append, execWith]
      cases stack with
      | nil => rfl
      | cons fnv stk' =>
        cases fnv with
        | i64 _ => rfl
        | ref addr =>
          dsimp only
          cases _ : listGet? heap addr with
          | none => rfl
          | some obj =>
            cases obj with
            | closure _ _ => rfl
            | thunk fid cap =>
              dsimp only
              cases _ : listGet? mod fid with
              | none => rfl
              | some bodyCode =>
                dsimp only
                cases _ : runBody mod cap bodyCode heap with
                | trap => rfl
                | outOfFuel => rfl
                | ok stBody =>
                  obtain ⟨locB, stkB, heapB⟩ := stBody
                  cases stkB with
                  | nil => rfl
                  | cons rv stkRest =>
                    cases stkRest with
                    | cons _ _ => rfl
                    | nil => exact ih locals (rv :: stk') heapB

private theorem execCode_nil (fuel : Nat) (mod : WasmModule) (locals : List WasmVal)
    (stack : List WasmVal) (heap : List HeapObj) :
    execCode fuel mod locals [] stack heap = .ok ⟨locals, stack, heap⟩ := by
  cases fuel <;> rfl

private theorem execCode_i64Const (fuel : Nat) (mod : WasmModule) (locals : List WasmVal)
    (n : Nat) (stack : List WasmVal) (heap : List HeapObj) :
    execCode fuel mod locals [.i64Const n] stack heap = .ok ⟨locals, .i64 n :: stack, heap⟩ := by
  cases fuel <;> rfl

private theorem execCode_unreachable (fuel : Nat) (mod : WasmModule) (locals : List WasmVal)
    (stack : List WasmVal) (heap : List HeapObj) :
    execCode fuel mod locals [.unreachable] stack heap = .trap := by
  cases fuel <;> rfl

private theorem execCode_i64Add (fuel : Nat) (mod : WasmModule) (locals : List WasmVal)
    (x y : Nat) (stack : List WasmVal) (heap : List HeapObj) :
    execCode fuel mod locals [.i64Add] (.i64 y :: .i64 x :: stack) heap =
      .ok ⟨locals, .i64 (x + y) :: stack, heap⟩ := by
  cases fuel <;> rfl

private theorem execCode_localGet (fuel : Nat) (mod : WasmModule) (locals : List WasmVal)
    (slot : Nat) {v : WasmVal} (hv : listGet? locals slot = some v)
    (stack : List WasmVal) (heap : List HeapObj) :
    execCode fuel mod locals [.localGet slot] stack heap = .ok ⟨locals, v :: stack, heap⟩ := by
  cases fuel <;> (dsimp only [execCode, execWith]; rw [hv])

private theorem execCode_localSet (fuel : Nat) (mod : WasmModule) (locals : List WasmVal)
    (slot : Nat) (v : WasmVal) (stack : List WasmVal) (heap : List HeapObj) :
    execCode fuel mod locals [.localSet slot] (v :: stack) heap =
      .ok ⟨setLocal locals slot v, stack, heap⟩ := by
  cases fuel <;> rfl

private theorem execCode_mkClosure (fuel : Nat) (mod : WasmModule) (locals : List WasmVal)
    (fid capLen : Nat) {cap stk' : List WasmVal} (stack : List WasmVal) (heap : List HeapObj)
    (hPop : popN capLen stack [] = some (cap, stk')) :
    execCode fuel mod locals [.mkClosure fid capLen] stack heap =
      .ok ⟨locals, .ref heap.length :: stk', heap ++ [.closure fid cap]⟩ := by
  cases fuel <;> (dsimp only [execCode, execWith]; rw [hPop])

private theorem execCode_mkThunk (fuel : Nat) (mod : WasmModule) (locals : List WasmVal)
    (fid capLen : Nat) {cap stk' : List WasmVal} (stack : List WasmVal) (heap : List HeapObj)
    (hPop : popN capLen stack [] = some (cap, stk')) :
    execCode fuel mod locals [.mkThunk fid capLen] stack heap =
      .ok ⟨locals, .ref heap.length :: stk', heap ++ [.thunk fid cap]⟩ := by
  cases fuel <;> (dsimp only [execCode, execWith]; rw [hPop])

private theorem execCode_append (fuel : Nat) (mod : WasmModule) (locals : List WasmVal)
    (c1 c2 : List WasmInstr) (stack : List WasmVal) (heap : List HeapObj) :
    execCode fuel mod locals (c1 ++ c2) stack heap =
      match execCode fuel mod locals c1 stack heap with
      | .ok st => execCode fuel mod st.locals c2 st.stack st.heap
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by
  cases fuel with
  | zero => exact execWith_append _ mod locals c1 c2 stack heap
  | succ _ => exact execWith_append _ mod locals c1 c2 stack heap

private theorem popN_append (k : Nat) (stk acc1 acc2 res rest : List WasmVal)
    (h : popN k stk acc1 = some (res, rest)) :
    popN k stk (acc1 ++ acc2) = some (res ++ acc2, rest) := by
  induction k generalizing stk acc1 with
  | zero =>
    cases h
    rfl
  | succ m ih =>
    cases stk with
    | nil => cases h
    | cons x xs =>
      dsimp only [popN] at h ⊢
      exact ih xs (x :: acc1) h

private theorem exec_captureInstrs_popN (fuel : Nat) (mod : WasmModule)
    (locals : List WasmVal) (d : Nat) (hd : d ≤ locals.length)
    (stack : List WasmVal) (heap : List HeapObj) :
    ∃ stk',
      execCode fuel mod locals (captureInstrs d) stack heap = .ok ⟨locals, stk', heap⟩ ∧
      popN d stk' [] = some (locals.take d, stack) := by
  induction d generalizing stack with
  | zero => exact ⟨stack, execCode_nil fuel mod locals stack heap, rfl⟩
  | succ k ih =>
    have hk : k ≤ locals.length := Nat.le_of_succ_le hd
    have hLt : k < locals.length := hd
    obtain ⟨v, hv, hTake⟩ := listGet_take_succ_lt locals k hLt
    obtain ⟨stk', hExec, hPop⟩ := ih hk stack
    refine ⟨v :: stk', ?_, ?_⟩
    · rw [captureInstrs, execCode_append, hExec]
      exact execCode_localGet fuel mod locals k hv stk' heap
    · dsimp only [popN]
      rw [hTake]
      exact popN_append k stk' [] [v] (locals.take k) stack hPop

inductive AnfTy where
  | i64
  | erased
  | fn (dom cod : AnfTy)
  | thunk (cod : AnfTy)
  deriving DecidableEq, Repr

def lowerTy : Ty → AnfTy
  | .nat => .i64
  | .prop => .erased
  | .sort => .erased
  | .arrow dom cod =>
    match isErased dom with
    | true => .thunk (lowerTy cod)
    | false => .fn (lowerTy dom) (lowerTy cod)

def retainedCtx : List Ty → List AnfTy
  | [] => []
  | t :: Γ =>
    match isErased t with
    | true => retainedCtx Γ
    | false => lowerTy t :: retainedCtx Γ

inductive AnfHasTy : List AnfTy → AnfExpr → AnfTy → Prop where
  | lit {Δ n} : AnfHasTy Δ (.lit n) .i64
  | erased {Δ} : AnfHasTy Δ .erased .erased
  | trap {Δ t} : AnfHasTy Δ .trap t
  | var {Δ idx t} : listGet? Δ idx = some t → AnfHasTy Δ (.var idx) t
  | add {Δ a b} : AnfHasTy Δ a .i64 → AnfHasTy Δ b .i64 → AnfHasTy Δ (.add a b) .i64
  | letRetain {Δ val body tv tb} :
      AnfHasTy Δ val tv → AnfHasTy (tv :: Δ) body tb → AnfHasTy Δ (.letRetain val body) tb
  | letErase {Δ body tb} :
      AnfHasTy Δ body tb → AnfHasTy Δ (.letErase body) tb
  | lamRetain {Δ body td tb} :
      AnfHasTy (td :: Δ) body tb → AnfHasTy Δ (.lamRetain body) (.fn td tb)
  | thunk {Δ body tb} :
      AnfHasTy Δ body tb → AnfHasTy Δ (.thunk body) (.thunk tb)
  | appRetain {Δ fn arg td tb} :
      AnfHasTy Δ fn (.fn td tb) → AnfHasTy Δ arg td → AnfHasTy Δ (.appRetain fn arg) tb
  | forceThunk {Δ fn tb} :
      AnfHasTy Δ fn (.thunk tb) → AnfHasTy Δ (.forceThunk fn) tb

private theorem retainedCtx_lookup :
    ∀ {Γ : List Ty} {idx : Nat} {t : Ty},
      listGet? Γ idx = some t →
      isErased t = false →
      listGet? (retainedCtx Γ) (retainedIdx (layoutOf Γ) idx) = some (lowerTy t) := by
  intro Γ
  induction Γ with
  | nil =>
    intro idx t hGet _
    cases idx <;> cases hGet
  | cons g gs ih =>
    intro idx t hGet hNE
    cases idx with
    | zero =>
      cases hGet
      dsimp only [retainedCtx, layoutOf, retainedIdx]
      rw [hNE]
      rfl
    | succ k =>
      dsimp only [retainedCtx, layoutOf, retainedIdx]
      cases hG : isErased g with
      | true =>
        dsimp only
        exact ih hGet hNE
      | false =>
        dsimp only
        exact ih hGet hNE

theorem lowerSrc_wellTyped :
    ∀ {Γ : List Ty} {e : SrcExpr} {t : Ty},
      WellTyped Γ e t → AnfHasTy (retainedCtx Γ) (lowerSrc (layoutOf Γ) e) (lowerTy t) := by
  intro Γ e
  induction e generalizing Γ with
  | lit n =>
    intro t hWT
    unfold WellTyped inferSrcTy at hWT
    cases hWT
    exact .lit
  | proof =>
    intro t hWT
    unfold WellTyped inferSrcTy at hWT
    cases hWT
    exact .erased
  | typeVal =>
    intro t hWT
    unfold WellTyped inferSrcTy at hWT
    cases hWT
    exact .erased
  | falseElim ret p =>
    intro t hWT
    unfold WellTyped inferSrcTy at hWT
    cases hp : inferSrcTy Γ p with
    | none => rw [hp] at hWT; cases hWT
    | some tp =>
      cases tp with
      | prop =>
        rw [hp] at hWT
        dsimp only at hWT
        cases hPure : isPureErased p with
        | false => rw [hPure] at hWT; cases hWT
        | true =>
          rw [hPure] at hWT
          cases hWT
          exact .trap
      | nat | sort | arrow _ _ => rw [hp] at hWT; cases hWT
  | trap ret =>
    intro t hWT
    unfold WellTyped inferSrcTy at hWT
    cases hWT
    exact .trap
  | var idx =>
    intro t hWT
    unfold WellTyped inferSrcTy at hWT
    have hLay := layoutOf_get hWT
    dsimp only [lowerSrc, lowerWith]
    rw [hLay]
    cases hE : isErased t with
    | true =>
      cases t with
      | prop => exact .erased
      | sort => exact .erased
      | nat | arrow _ _ => cases hE
    | false =>
      exact .var (retainedCtx_lookup hWT hE)
  | add a b iha ihb =>
    intro t hWT
    unfold WellTyped inferSrcTy at hWT
    cases ha : inferSrcTy Γ a with
    | none => rw [ha] at hWT; cases hWT
    | some ta =>
      cases ta with
      | nat =>
        cases hb : inferSrcTy Γ b with
        | none => rw [ha, hb] at hWT; cases hWT
        | some tb =>
          cases tb with
          | nat =>
            rw [ha, hb] at hWT
            cases hWT
            exact .add (iha ha) (ihb hb)
          | prop | sort | arrow _ _ => rw [ha, hb] at hWT; cases hWT
      | prop | sort | arrow _ _ => rw [ha] at hWT; cases hWT
  | letE ty val body ihv ihb =>
    intro t hWT
    unfold WellTyped inferSrcTy at hWT
    cases hv : inferSrcTy Γ val with
    | none => rw [hv] at hWT; cases hWT
    | some tv =>
      rw [hv] at hWT
      dsimp only at hWT
      cases hEq : tyEq tv ty with
      | false => rw [hEq] at hWT; cases hWT
      | true =>
        rw [hEq] at hWT
        have hTvEq := tyEq_sound hEq
        subst hTvEq
        cases hE : isErased tv with
        | true =>
          rw [hE] at hWT
          dsimp only at hWT
          cases hGuard : isPureErased val with
          | false => rw [hGuard] at hWT; cases hWT
          | true =>
            rw [hGuard] at hWT
            dsimp only [lowerSrc, lowerWith]
            rw [hE]
            dsimp only
            have hB := ihb hWT
            dsimp only [retainedCtx, lowerSrc, layoutOf] at hB
            rw [hE] at hB
            exact .letErase hB
        | false =>
          rw [hE] at hWT
          dsimp only at hWT
          dsimp only [lowerSrc, lowerWith]
          rw [hE]
          dsimp only
          have hV := ihv hv
          have hB := ihb hWT
          dsimp only [retainedCtx, lowerSrc, layoutOf] at hB
          rw [hE] at hB
          exact .letRetain hV hB
  | lam dom body ih =>
    intro t hWT
    unfold WellTyped inferSrcTy at hWT
    cases hb : inferSrcTy (dom :: Γ) body with
    | none => rw [hb] at hWT; cases hWT
    | some cod =>
      rw [hb] at hWT
      cases hWT
      have hB := ih hb
      dsimp only [lowerSrc, lowerWith, lowerTy]
      cases hE : isErased dom with
      | true =>
        dsimp only [retainedCtx, lowerSrc, layoutOf] at hB
        rw [hE] at hB
        exact .thunk hB
      | false =>
        dsimp only [retainedCtx, lowerSrc, layoutOf] at hB
        rw [hE] at hB
        exact .lamRetain hB
  | app dom fn arg ihf iha =>
    intro t hWT
    unfold WellTyped inferSrcTy at hWT
    cases hf : inferSrcTy Γ fn with
    | none => rw [hf] at hWT; cases hWT
    | some tf =>
      cases tf with
      | arrow d cod =>
        cases ha : inferSrcTy Γ arg with
        | none => rw [hf, ha] at hWT; cases hWT
        | some ta =>
          rw [hf, ha] at hWT
          dsimp only at hWT
          cases hEd : tyEq d dom with
          | false =>
            cases hEa : tyEq ta dom with
            | false => rw [hEd, hEa] at hWT; cases hWT
            | true => rw [hEd, hEa] at hWT; cases hWT
          | true =>
            cases hEa : tyEq ta dom with
            | false => rw [hEd, hEa] at hWT; cases hWT
            | true =>
              rw [hEd, hEa] at hWT
              have hDEq := tyEq_sound hEd
              have hAEq := tyEq_sound hEa
              rw [hDEq] at hf
              rw [hAEq] at ha
              have hF := ihf hf
              dsimp only [lowerSrc, lowerWith]
              dsimp only [lowerTy] at hF
              cases hE : isErased dom with
              | true =>
                rw [hE] at hWT
                dsimp only at hWT
                cases hGuard : isPureErased arg with
                | false => rw [hGuard] at hWT; cases hWT
                | true =>
                  rw [hGuard] at hWT
                  cases hWT
                  rw [hE] at hF
                  exact .forceThunk hF
              | false =>
                rw [hE] at hWT
                cases hWT
                rw [hE] at hF
                exact .appRetain hF (iha ha)
      | nat | prop | sort => rw [hf] at hWT; cases hWT

mutual
  inductive WValSim (mod : WasmModule) (heap : List HeapObj) :
      AnfTy → AnfVal → WasmVal → Prop where
    | i64 (n : Nat) : WValSim mod heap .i64 (.i64 n) (.i64 n)
    | erased : WValSim mod heap .erased .erased (.i64 0)
    | closure {td tb : AnfTy} {Δ : List AnfTy} {body : AnfExpr}
        {aenv : List AnfVal} {fid addr : Nat} {cap : List WasmVal} {baseMod : WasmModule} :
        AnfHasTy (td :: Δ) body tb →
        listGet? heap addr = some (.closure fid cap) →
        listGet? mod fid = some (compileAnf baseMod (Δ.length + 1) body).code →
        ModExtends (compileAnf baseMod (Δ.length + 1) body).mod mod →
        WEnvSim mod heap Δ aenv cap →
        WValSim mod heap (.fn td tb) (.closure body aenv) (.ref addr)
    | thunk {tb : AnfTy} {Δ : List AnfTy} {body : AnfExpr}
        {aenv : List AnfVal} {fid addr : Nat} {cap : List WasmVal} {baseMod : WasmModule} :
        AnfHasTy Δ body tb →
        listGet? heap addr = some (.thunk fid cap) →
        listGet? mod fid = some (compileAnf baseMod Δ.length body).code →
        ModExtends (compileAnf baseMod Δ.length body).mod mod →
        WEnvSim mod heap Δ aenv cap →
        WValSim mod heap (.thunk tb) (.thunk body aenv) (.ref addr)

  inductive WEnvSim (mod : WasmModule) (heap : List HeapObj) :
      List AnfTy → List AnfVal → List WasmVal → Prop where
    | nil : WEnvSim mod heap [] [] []
    | cons {t : AnfTy} {Δ : List AnfTy} {av : AnfVal} {wv : WasmVal}
        {aenv : List AnfVal} {locals : List WasmVal} :
        WValSim mod heap t av wv →
        WEnvSim mod heap Δ aenv locals →
        WEnvSim mod heap (t :: Δ) (av :: aenv) (locals ++ [wv])
end

private theorem wenvSim_lengths {mod : WasmModule} {heap : List HeapObj}
    {Δ : List AnfTy} {aenv : List AnfVal} {locals : List WasmVal}
    (h : WEnvSim mod heap Δ aenv locals) :
    Δ.length = aenv.length ∧ aenv.length = locals.length :=
  match h with
  | .nil => ⟨rfl, rfl⟩
  | .cons _ hRest =>
    let ih := wenvSim_lengths hRest
    ⟨by dsimp only [List.length_cons]; rw [ih.1],
     by dsimp only [List.length_cons]; rw [ih.2, list_append_length_succ]⟩

private theorem wenvSim_lookup {mod : WasmModule} {heap : List HeapObj}
    {Δ : List AnfTy} {aenv : List AnfVal} {cap : List WasmVal}
    (h : WEnvSim mod heap Δ aenv cap) (idx : Nat) {t : AnfTy} (hGet : listGet? Δ idx = some t) :
    ∃ av wv, listGet? aenv idx = some av ∧ listGet? cap (aenv.length - 1 - idx) = some wv ∧
      WValSim mod heap t av wv :=
  match h, idx with
  | .nil, 0 => by cases hGet
  | .nil, _ + 1 => by cases hGet
  | .cons (locals := locals') hVal hRest, 0 => by
    have hLens := wenvSim_lengths hRest
    cases hGet
    refine ⟨_, _, rfl, ?_, hVal⟩
    exact list_append_singleton_get_last locals' _ _ hLens.2
  | .cons (av := av0) (aenv := aenv') (locals := locals') _ hRest, k + 1 => by
    have hLens := wenvSim_lengths hRest
    obtain ⟨av, wv, hav, hwv, hSim⟩ := wenvSim_lookup hRest k hGet
    have hk := list_getElem?_some_lt aenv' k hav
    have hBound : aenv'.length - 1 - k < locals'.length := nat_sub_lt_of_lt_eq hk hLens.2
    refine ⟨av, wv, hav, ?_, hSim⟩
    have hSub : (av0 :: aenv').length - 1 - (k + 1) = aenv'.length - 1 - k :=
      nat_sub_succ_succ aenv'.length k
    rw [hSub, list_getElem?_append_left locals' [_] _ hBound]
    exact hwv

private theorem wenvSim_take_lookup {mod : WasmModule} {heap : List HeapObj}
    {Δ : List AnfTy} {aenv : List AnfVal} {locals : List WasmVal}
    (_hLen : Δ.length ≤ locals.length)
    (hEnv : WEnvSim mod heap Δ aenv (locals.take Δ.length))
    {idx : Nat} {t : AnfTy} (hGet : listGet? Δ idx = some t) :
    ∃ av wv, listGet? aenv idx = some av ∧ listGet? locals (Δ.length - 1 - idx) = some wv ∧
      WValSim mod heap t av wv := by
  have hLens := wenvSim_lengths hEnv
  obtain ⟨av, wv, hav, hwv, hSim⟩ := wenvSim_lookup hEnv idx hGet
  have hk := list_getElem?_some_lt Δ idx hGet
  have hBound : Δ.length - 1 - idx < Δ.length := nat_sub_sub_lt Δ.length idx hk
  rw [← hLens.1] at hwv
  rw [list_getElem?_take_lt locals (Δ.length - 1 - idx) Δ.length hBound] at hwv
  exact ⟨av, wv, hav, hwv, hSim⟩

mutual
  private theorem wValSim_mono {mod mod' : WasmModule} {heap heap' : List HeapObj}
      (hM : ModExtends mod mod') (hH : HeapExtends heap heap')
      {t : AnfTy} {av : AnfVal} {wv : WasmVal}
      (h : WValSim mod heap t av wv) :
      WValSim mod' heap' t av wv :=
    match h with
    | .i64 n => .i64 n
    | .erased => .erased
    | .closure hTy hHeap hMod hExt hEnv =>
      .closure hTy (heapExtends_get hH hHeap) (modExtends_get hM hMod) (modExtends_trans hExt hM)
        (wEnvSim_mono hM hH hEnv)
    | .thunk hTy hHeap hMod hExt hEnv =>
      .thunk hTy (heapExtends_get hH hHeap) (modExtends_get hM hMod) (modExtends_trans hExt hM)
        (wEnvSim_mono hM hH hEnv)

  private theorem wEnvSim_mono {mod mod' : WasmModule} {heap heap' : List HeapObj}
      (hM : ModExtends mod mod') (hH : HeapExtends heap heap')
      {Δ : List AnfTy} {aenv : List AnfVal} {locals : List WasmVal}
      (h : WEnvSim mod heap Δ aenv locals) :
      WEnvSim mod' heap' Δ aenv locals :=
    match h with
    | .nil => .nil
    | .cons hVal hRest => .cons (wValSim_mono hM hH hVal) (wEnvSim_mono hM hH hRest)
end

private theorem setLocal_take_eq (locals : List WasmVal) (d : Nat) (hd : d ≤ locals.length) (v : WasmVal) :
    (setLocal locals d v).take d = locals.take d ∧
    (setLocal locals d v).take (d + 1) = locals.take d ++ [v] ∧
    d + 1 ≤ (setLocal locals d v).length := by
  induction locals generalizing d with
  | nil =>
    cases d with
    | zero => exact ⟨rfl, rfl, Nat.le_refl 1⟩
    | succ _ => cases hd
  | cons _ xs ih =>
    cases d with
    | zero => exact ⟨rfl, rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
    | succ k =>
      obtain ⟨h1, h2, h3⟩ := ih k (Nat.le_of_succ_le_succ hd)
      dsimp only [setLocal, List.take_succ_cons, List.cons_append, List.length_cons]
      rw [h1, h2]
      exact ⟨rfl, rfl, Nat.succ_le_succ h3⟩

private def AnfWasmGoal (fuel : Nat) : Prop :=
  ∀ (mod0 mod : WasmModule) (Δ : List AnfTy) (aenv : List AnfVal)
    (locals stack : List WasmVal) (heap : List HeapObj) (e : AnfExpr) (t : AnfTy),
    AnfHasTy Δ e t →
    Δ.length ≤ locals.length →
    WEnvSim mod heap Δ aenv (locals.take Δ.length) →
    ModExtends (compileAnf mod0 Δ.length e).mod mod →
    match evalAnf fuel aenv e with
    | .ok av =>
      ∃ locals' wv heap',
        Δ.length ≤ locals'.length ∧
        locals'.take Δ.length = locals.take Δ.length ∧
        HeapExtends heap heap' ∧
        execCode fuel mod locals (compileAnf mod0 Δ.length e).code stack heap =
          .ok ⟨locals', wv :: stack, heap'⟩ ∧
        WValSim mod heap' t av wv
    | .trap =>
      execCode fuel mod locals (compileAnf mod0 Δ.length e).code stack heap = .trap
    | .outOfFuel =>
      execCode fuel mod locals (compileAnf mod0 Δ.length e).code stack heap = .outOfFuel

private theorem anf_to_wasm_sim_step (fuel : Nat)
    (ihPrev : ∀ f, fuel = f + 1 → AnfWasmGoal f) :
    AnfWasmGoal fuel := by
  intro mod0 mod Δ aenv locals stack heap e t hWT hLen hEnv hMod
  induction hWT generalizing mod0 aenv locals stack heap with
  | lit =>
    rw [evalAnf_lit]
    dsimp only [compileAnf]
    exact ⟨locals, .i64 _, heap, hLen, rfl, heapExtends_refl heap,
      execCode_i64Const fuel mod locals _ stack heap, .i64 _⟩
  | erased =>
    rw [evalAnf_erased]
    dsimp only [compileAnf]
    exact ⟨locals, .i64 0, heap, hLen, rfl, heapExtends_refl heap,
      execCode_i64Const fuel mod locals 0 stack heap, .erased⟩
  | trap =>
    rw [evalAnf_trap]
    dsimp only [compileAnf]
    exact execCode_unreachable fuel mod locals stack heap
  | @var Δ idx t hGet =>
    obtain ⟨av, wv, hav, hwv, hSim⟩ := wenvSim_take_lookup hLen hEnv hGet
    rw [evalAnf_var, hav]
    dsimp only [compileAnf]
    exact ⟨locals, wv, heap, hLen, rfl, heapExtends_refl heap,
      execCode_localGet fuel mod locals (Δ.length - 1 - idx) hwv stack heap, hSim⟩
  | @add Δ a b ha hb iha ihb =>
    have hModA : ModExtends (compileAnf mod0 Δ.length a).mod mod :=
      modExtends_trans (compileAnf_extends _ Δ.length b) hMod
    have rA := iha mod0 aenv locals stack heap hLen hEnv hModA
    rw [evalAnf_add]
    dsimp only [compileAnf]
    rw [list_append_assoc, execCode_append]
    cases hEa : evalAnf fuel aenv a with
    | trap => rw [hEa] at rA; rw [rA]
    | outOfFuel => rw [hEa] at rA; rw [rA]
    | ok ava =>
      rw [hEa] at rA
      obtain ⟨loc1, wva, heap1, hLen1, hTake1, hH1, hExec1, hSimA⟩ := rA
      cases hSimA with
      | i64 nx =>
        have hEnv1 : WEnvSim mod heap1 Δ aenv (loc1.take Δ.length) := by
          rw [hTake1]
          exact wEnvSim_mono (modExtends_refl mod) hH1 hEnv
        have rB := ihb (compileAnf mod0 Δ.length a).mod aenv loc1 (.i64 nx :: stack) heap1 hLen1 hEnv1 hMod
        rw [hExec1]
        dsimp only
        rw [execCode_append]
        cases hEb : evalAnf fuel aenv b with
        | trap => rw [hEb] at rB; rw [rB]
        | outOfFuel => rw [hEb] at rB; rw [rB]
        | ok avb =>
          rw [hEb] at rB
          obtain ⟨loc2, wvb, heap2, hLen2, hTake2, hH2, hExec2, hSimB⟩ := rB
          cases hSimB with
          | i64 ny =>
            rw [hExec2]
            dsimp only
            exact ⟨loc2, .i64 (nx + ny), heap2, hLen2, hTake2.trans hTake1,
              heapExtends_trans hH1 hH2, execCode_i64Add fuel mod loc2 nx ny stack heap2, .i64 (nx + ny)⟩
  | @letRetain Δ val body tv tb hval hbody ihv ihb =>
    have hModV : ModExtends (compileAnf mod0 Δ.length val).mod mod :=
      modExtends_trans (compileAnf_extends _ (Δ.length + 1) body) hMod
    have rV := ihv mod0 aenv locals stack heap hLen hEnv hModV
    rw [evalAnf_letRetain]
    dsimp only [compileAnf]
    rw [list_append_assoc, execCode_append]
    cases hEv : evalAnf fuel aenv val with
    | trap => rw [hEv] at rV; rw [rV]
    | outOfFuel => rw [hEv] at rV; rw [rV]
    | ok avv =>
      rw [hEv] at rV
      obtain ⟨loc1, wvv, heap1, hLen1, hTake1, hH1, hExec1, hSimV⟩ := rV
      rw [hExec1]
      dsimp only
      rw [execCode_append, execCode_localSet]
      dsimp only
      obtain ⟨hSetTake, hSetTake1, hSetLen⟩ := setLocal_take_eq loc1 Δ.length hLen1 wvv
      have hEnv1 : WEnvSim mod heap1 (tv :: Δ) (avv :: aenv) ((setLocal loc1 Δ.length wvv).take (tv :: Δ).length) := by
        dsimp only [List.length_cons]
        rw [hSetTake1, hTake1]
        exact .cons hSimV (wEnvSim_mono (modExtends_refl mod) hH1 hEnv)
      have rB := ihb (compileAnf mod0 Δ.length val).mod (avv :: aenv) (setLocal loc1 Δ.length wvv) stack heap1 hSetLen hEnv1 hMod
      cases hEb : evalAnf fuel (avv :: aenv) body with
      | trap => rw [hEb] at rB; exact rB
      | outOfFuel => rw [hEb] at rB; exact rB
      | ok avb =>
        rw [hEb] at rB
        obtain ⟨loc2, wvb, heap2, hLen2, hTake2, hH2, hExec2, hSimB⟩ := rB
        have hTake2' : loc2.take Δ.length = locals.take Δ.length := by
          have hSub := list_take_succ_self loc2 Δ.length
          have hSub2 := list_take_succ_self (setLocal loc1 Δ.length wvv) Δ.length
          dsimp only [List.length_cons] at hTake2
          rw [← hSub, hTake2, hSub2, hSetTake, hTake1]
        exact ⟨loc2, wvb, heap2, Nat.le_of_succ_le hLen2, hTake2',
          heapExtends_trans hH1 hH2, hExec2, hSimB⟩
  | @letErase Δ body tb _ ihb =>
    rw [evalAnf_letErase]
    dsimp only [compileAnf]
    exact ihb mod0 aenv locals stack heap hLen hEnv hMod
  | @lamRetain Δ body td tb hbody _ =>
    let rb := compileAnf mod0 (Δ.length + 1) body
    let fid := rb.mod.length
    have hModFid : listGet? mod fid = some rb.code :=
      modExtends_get hMod (list_getElem?_append_singleton rb.mod rb.code)
    have hModExt : ModExtends rb.mod mod :=
      modExtends_trans ⟨[rb.code], rfl⟩ hMod
    obtain ⟨stk', hCapExec, hPop⟩ := exec_captureInstrs_popN fuel mod locals Δ.length hLen stack heap
    have hHeapGet : listGet? (heap ++ [.closure fid (locals.take Δ.length)]) heap.length =
        some (.closure fid (locals.take Δ.length)) :=
      list_getElem?_append_singleton heap (.closure fid (locals.take Δ.length))
    have hHExt : HeapExtends heap (heap ++ [.closure fid (locals.take Δ.length)]) := ⟨[_], rfl⟩
    have hWEnv : WEnvSim mod (heap ++ [.closure fid (locals.take Δ.length)]) Δ aenv (locals.take Δ.length) :=
      wEnvSim_mono (modExtends_refl mod) hHExt hEnv
    rw [evalAnf_lamRetain]
    dsimp only [compileAnf]
    rw [execCode_append, hCapExec]
    dsimp only
    exact ⟨locals, .ref heap.length, heap ++ [.closure fid (locals.take Δ.length)],
      hLen, rfl, hHExt, execCode_mkClosure fuel mod locals fid Δ.length stk' heap hPop,
      .closure hbody hHeapGet hModFid hModExt hWEnv⟩
  | @thunk Δ body tb hbody _ =>
    let rb := compileAnf mod0 Δ.length body
    let fid := rb.mod.length
    have hModFid : listGet? mod fid = some rb.code :=
      modExtends_get hMod (list_getElem?_append_singleton rb.mod rb.code)
    have hModExt : ModExtends rb.mod mod :=
      modExtends_trans ⟨[rb.code], rfl⟩ hMod
    obtain ⟨stk', hCapExec, hPop⟩ := exec_captureInstrs_popN fuel mod locals Δ.length hLen stack heap
    have hHeapGet : listGet? (heap ++ [.thunk fid (locals.take Δ.length)]) heap.length =
        some (.thunk fid (locals.take Δ.length)) :=
      list_getElem?_append_singleton heap (.thunk fid (locals.take Δ.length))
    have hHExt : HeapExtends heap (heap ++ [.thunk fid (locals.take Δ.length)]) := ⟨[_], rfl⟩
    have hWEnv : WEnvSim mod (heap ++ [.thunk fid (locals.take Δ.length)]) Δ aenv (locals.take Δ.length) :=
      wEnvSim_mono (modExtends_refl mod) hHExt hEnv
    rw [evalAnf_thunk]
    dsimp only [compileAnf]
    rw [execCode_append, hCapExec]
    dsimp only
    exact ⟨locals, .ref heap.length, heap ++ [.thunk fid (locals.take Δ.length)],
      hLen, rfl, hHExt, execCode_mkThunk fuel mod locals fid Δ.length stk' heap hPop,
      .thunk hbody hHeapGet hModFid hModExt hWEnv⟩
  | @appRetain Δ fn arg td tb hfn harg ihf iha =>
    have hModF : ModExtends (compileAnf mod0 Δ.length fn).mod mod :=
      modExtends_trans (compileAnf_extends _ Δ.length arg) hMod
    have rF := ihf mod0 aenv locals stack heap hLen hEnv hModF
    rw [evalAnf_appRetain]
    dsimp only [compileAnf]
    rw [list_append_assoc, execCode_append]
    cases hEf : evalAnf fuel aenv fn with
    | trap => rw [hEf] at rF; rw [rF]
    | outOfFuel => rw [hEf] at rF; rw [rF]
    | ok avf =>
      rw [hEf] at rF
      obtain ⟨loc1, wvf, heap1, hLen1, hTake1, hH1, hExec1, hSimF⟩ := rF
      cases hSimF with
      | @closure _ _ Δc cbody caenv fid addr cap baseMod hCBody hHeapGet hModFid hCMod hCEnv =>
        rw [hExec1]
        dsimp only
        rw [execCode_append]
        have hEnv1 : WEnvSim mod heap1 Δ aenv (loc1.take Δ.length) := by
          rw [hTake1]
          exact wEnvSim_mono (modExtends_refl mod) hH1 hEnv
        have rA := iha (compileAnf mod0 Δ.length fn).mod aenv loc1 (.ref addr :: stack) heap1 hLen1 hEnv1 hMod
        cases hEa : evalAnf fuel aenv arg with
        | trap => rw [hEa] at rA; rw [rA]
        | outOfFuel => rw [hEa] at rA; rw [rA]
        | ok ava =>
          rw [hEa] at rA
          obtain ⟨loc2, wva, heap2, hLen2, hTake2, hH2, hExec2, hSimA⟩ := rA
          have hHeapGet2 := heapExtends_get hH2 hHeapGet
          rw [hExec2]
          dsimp only
          cases fuel with
          | zero =>
            dsimp only [execCode, execWith]
            rw [hHeapGet2]
            dsimp only
            rw [hModFid]
          | succ fuel' =>
            have hCLens := wenvSim_lengths hCEnv
            have hCapLen : (td :: Δc).length ≤ (cap ++ [wva]).length := by
              dsimp only [List.length_cons]
              rw [list_append_length_succ, hCLens.1, hCLens.2]
              exact Nat.le_refl _
            have hCapTake : (cap ++ [wva]).take (td :: Δc).length = cap ++ [wva] := by
              apply list_take_of_le
              dsimp only [List.length_cons]
              rw [list_append_length_succ, hCLens.1, hCLens.2]
              exact Nat.le_refl _
            have hCEnv2 : WEnvSim mod heap2 (td :: Δc) (ava :: caenv) ((cap ++ [wva]).take (td :: Δc).length) := by
              rw [hCapTake]
              exact .cons hSimA (wEnvSim_mono (modExtends_refl mod) hH2 hCEnv)
            have rBody := ihPrev fuel' rfl baseMod mod (td :: Δc) (ava :: caenv) (cap ++ [wva]) [] heap2 cbody tb
              hCBody hCapLen hCEnv2 hCMod
            dsimp only [List.length_cons] at rBody
            dsimp only [execCode, execWith]
            rw [hHeapGet2]
            dsimp only
            rw [hModFid]
            dsimp only
            cases hEBody : evalAnf fuel' (ava :: caenv) cbody with
            | trap => rw [hEBody] at rBody; rw [rBody]
            | outOfFuel => rw [hEBody] at rBody; rw [rBody]
            | ok avRes =>
              rw [hEBody] at rBody
              obtain ⟨_, wvRes, heap3, _, _, hH3, hExecB, hSimRes⟩ := rBody
              rw [hExecB]
              exact ⟨loc2, wvRes, heap3, hLen2, hTake2.trans hTake1,
                heapExtends_trans hH1 (heapExtends_trans hH2 hH3), rfl, hSimRes⟩
  | @forceThunk Δ fn tb hfn ihf =>
    have rF := ihf mod0 aenv locals stack heap hLen hEnv hMod
    rw [evalAnf_forceThunk]
    dsimp only [compileAnf]
    rw [execCode_append]
    cases hEf : evalAnf fuel aenv fn with
    | trap => rw [hEf] at rF; rw [rF]
    | outOfFuel => rw [hEf] at rF; rw [rF]
    | ok avf =>
      rw [hEf] at rF
      obtain ⟨loc1, wvf, heap1, hLen1, hTake1, hH1, hExec1, hSimF⟩ := rF
      cases hSimF with
      | @thunk _ Δc cbody caenv fid addr cap baseMod hCBody hHeapGet hModFid hCMod hCEnv =>
        rw [hExec1]
        dsimp only
        cases fuel with
        | zero =>
          dsimp only [execCode, execWith]
          rw [hHeapGet]
          dsimp only
          rw [hModFid]
        | succ fuel' =>
          have hCLens := wenvSim_lengths hCEnv
          have hCapLen : Δc.length ≤ cap.length := by
            rw [hCLens.1, hCLens.2]
            exact Nat.le_refl _
          have hCapTake : cap.take Δc.length = cap := by
            apply list_take_of_le
            rw [hCLens.1, hCLens.2]
            exact Nat.le_refl _
          have hCEnv1 : WEnvSim mod heap1 Δc caenv (cap.take Δc.length) := by
            rw [hCapTake]
            exact hCEnv
          have rBody := ihPrev fuel' rfl baseMod mod Δc caenv cap [] heap1 cbody tb
            hCBody hCapLen hCEnv1 hCMod
          dsimp only [execCode, execWith]
          rw [hHeapGet]
          dsimp only
          rw [hModFid]
          dsimp only
          cases hEBody : evalAnf fuel' caenv cbody with
          | trap => rw [hEBody] at rBody; rw [rBody]
          | outOfFuel => rw [hEBody] at rBody; rw [rBody]
          | ok avRes =>
            rw [hEBody] at rBody
            obtain ⟨_, wvRes, heap2, _, _, hH2, hExecB, hSimRes⟩ := rBody
            rw [hExecB]
            exact ⟨loc1, wvRes, heap2, hLen1, hTake1,
              heapExtends_trans hH1 hH2, rfl, hSimRes⟩

theorem anf_to_wasm_sim (fuel : Nat) : AnfWasmGoal fuel := by
  induction fuel with
  | zero => exact anf_to_wasm_sim_step 0 (fun _ h => nomatch h)
  | succ f ih => exact anf_to_wasm_sim_step (f + 1) (fun _ h => Nat.noConfusion h (fun heq => heq ▸ ih))

-- ---------- End-to-End CompCert-Lite Preservation Theorem ----------

theorem src_to_wasm_nat_preservation (fuel : Nat) (e : SrcExpr) (hWT : WellTyped [] e .nat) :
    let prog := compileProg (lowerSrc [] e)
    match evalSrc fuel [] e with
    | .ok (.nat n) => evalWasmProg fuel prog = .ok (.i64 n)
    | .ok .erased => True
    | .ok (.closure _ _ _) => True
    | .trap => evalWasmProg fuel prog = .trap
    | .outOfFuel => evalWasmProg fuel prog = .outOfFuel := by
  have h1 := src_to_anf_sim fuel [] e .nat [] [] hWT .nil
  have hAnfWT := lowerSrc_wellTyped hWT
  have h2 := anf_to_wasm_sim fuel [] (compileProg (lowerSrc [] e)).mod [] [] [] [] []
    (lowerSrc [] e) .i64 hAnfWT (Nat.le_refl 0) .nil (modExtends_refl _)
  dsimp only [layoutOf] at h1
  dsimp only [compileProg, List.length_nil] at h2 ⊢
  cases hEs : evalSrc fuel [] e with
  | trap =>
    rw [hEs] at h1
    rw [h1] at h2
    dsimp only [evalWasmProg]
    rw [h2]
  | outOfFuel =>
    rw [hEs] at h1
    rw [h1] at h2
    dsimp only [evalWasmProg]
    rw [h2]
  | ok sv =>
    rw [hEs] at h1
    obtain ⟨av, hAnf, hSim⟩ := h1
    cases hSim with
    | nat n =>
      rw [hAnf] at h2
      obtain ⟨_, wv, _, _, _, _, hExec, hWSim⟩ := h2
      cases hWSim with
      | i64 _ =>
        dsimp only [evalWasmProg]
        rw [hExec]

-- ---------- Concrete Positive Witnesses & Negative Mutant Counterexamples ----------

/-- Positive 1: arithmetic + erased proof let-binding (`let h : Prop := proof in 40 + 2`). -/
def posErasedLetExpr : SrcExpr :=
  .letE .prop .proof (.add (.lit 40) (.lit 2))

theorem pos_erased_let :
    WellTyped [] posErasedLetExpr .nat ∧
    evalSrc 4 [] posErasedLetExpr = .ok (.nat 42) ∧
    evalAnf 4 [] (lowerSrc [] posErasedLetExpr) = .ok (.i64 42) ∧
    evalWasmProg 4 (compileProg (lowerSrc [] posErasedLetExpr)) = .ok (.i64 42) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Positive 2: trailing-proof zero-arg thunk preservation (`K-ATK-14`).
    `f (x : Nat) (h : Prop) := trap`; `let waiting := f 42 in 42` does NOT trap! -/
def posTrailingProofDelayedExpr : SrcExpr :=
  .letE (.arrow .nat (.arrow .prop .nat))
    (.lam .nat (.lam .prop (.trap .nat)))
    (.letE (.arrow .prop .nat)
      (.app .nat (.var 0) (.lit 42))
      (.lit 42))

theorem pos_trailing_proof_thunk_delayed :
    WellTyped [] posTrailingProofDelayedExpr .nat ∧
    evalSrc 4 [] posTrailingProofDelayedExpr = .ok (.nat 42) ∧
    evalAnf 4 [] (lowerSrc [] posTrailingProofDelayedExpr) = .ok (.i64 42) ∧
    evalWasmProg 4 (compileProg (lowerSrc [] posTrailingProofDelayedExpr)) = .ok (.i64 42) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Positive 3: forcing the trailing-proof thunk (`f (x : Nat) (h : Prop) := x + 2`; `(f 40) proof = 42`). -/
def posTrailingProofForcedExpr : SrcExpr :=
  .letE (.arrow .nat (.arrow .prop .nat))
    (.lam .nat (.lam .prop (.add (.var 1) (.lit 2))))
    (.letE (.arrow .prop .nat)
      (.app .nat (.var 0) (.lit 40))
      (.app .prop (.var 0) .proof))

theorem pos_trailing_proof_thunk_forced :
    WellTyped [] posTrailingProofForcedExpr .nat ∧
    evalSrc 4 [] posTrailingProofForcedExpr = .ok (.nat 42) ∧
    evalAnf 4 [] (lowerSrc [] posTrailingProofForcedExpr) = .ok (.i64 42) ∧
    evalWasmProg 4 (compileProg (lowerSrc [] posTrailingProofForcedExpr)) = .ok (.i64 42) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Positive 4: lazy `False.elim` under a binder (`let f := lam (h : Prop) => False.elim h in 42`). -/
def posLazyFalseElimExpr : SrcExpr :=
  .letE (.arrow .prop .nat)
    (.lam .prop (.falseElim .nat (.var 0)))
    (.lit 42)

theorem pos_lazy_false_elim_under_binder :
    WellTyped [] posLazyFalseElimExpr .nat ∧
    evalSrc 4 [] posLazyFalseElimExpr = .ok (.nat 42) ∧
    evalAnf 4 [] (lowerSrc [] posLazyFalseElimExpr) = .ok (.i64 42) ∧
    evalWasmProg 4 (compileProg (lowerSrc [] posLazyFalseElimExpr)) = .ok (.i64 42) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Positive 5: `Sort` / `Type` relevance erasure (`(fun (_ : Type) (x : Nat) => x) Type 42`). -/
def posTypeErasureExpr : SrcExpr :=
  .app .nat (.app .sort (.lam .sort (.lam .nat (.var 0))) .typeVal) (.lit 42)

theorem pos_type_erasure :
    WellTyped [] posTypeErasureExpr .nat ∧
    evalSrc 4 [] posTypeErasureExpr = .ok (.nat 42) ∧
    evalAnf 4 [] (lowerSrc [] posTypeErasureExpr) = .ok (.i64 42) ∧
    evalWasmProg 4 (compileProg (lowerSrc [] posTypeErasureExpr)) = .ok (.i64 42) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative Mutant 1 refuted: eager evaluation of trailing-proof PAP traps where source returns 42! -/
theorem refute_mutant_eager_trailing_proof :
    WellTyped [] posTrailingProofDelayedExpr .nat ∧
    evalSrc 4 [] posTrailingProofDelayedExpr = .ok (.nat 42) ∧
    evalAnf 4 [] (lowerWith .eagerTrailingProof [] posTrailingProofDelayedExpr) = .trap ∧
    evalWasmProg 4 (compileProg (lowerWith .eagerTrailingProof [] posTrailingProofDelayedExpr)) = .trap :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative Mutant 2 refuted: trapping unforced `False.elim` under a binder traps where source returns 42! -/
theorem refute_mutant_eager_false_elim :
    WellTyped [] posLazyFalseElimExpr .nat ∧
    evalSrc 4 [] posLazyFalseElimExpr = .ok (.nat 42) ∧
    evalAnf 4 [] (lowerWith .eagerFalseElim [] posLazyFalseElimExpr) = .trap ∧
    evalWasmProg 4 (compileProg (lowerWith .eagerFalseElim [] posLazyFalseElimExpr)) = .trap :=
  ⟨rfl, rfl, rfl, rfl⟩

end OperationalSimulation
