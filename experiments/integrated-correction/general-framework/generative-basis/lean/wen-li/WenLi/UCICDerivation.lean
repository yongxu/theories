import WenLi.Laws
import WenLi.Sealing
import DaoliUCIC.LevelAlgebra
import DaoliUCIC.TaintLattice
import DaoliUCIC.Syntax

set_option genInjectivity false
set_option genSizeOfSpec false

/-!
# WenLi.UCICDerivation — Comprehension CwF Model & 7-Constructor μCIC Bridge from `境 · 衡 · 迭 · 格` (`0` axioms)

Honest scope & stratification boundary:
- `WenLi/Laws.lean` formalizes the `Sort 0` (`Prop`) adjoint triple `SigmaV ⊣ pullback ⊣ PiV`.
- This module lifts that adjunction pattern to a proof-relevant `Type u` comprehension CwF (§1–§2),
  builds a constructive syntactic-to-semantic CwF interpretation on a typed core fragment
  `TypedCoreCtx` / `TypedCoreTerm` covering all 7 `DaoliUCIC.Term` forms (§4) with definitional
  `β`/`η`/`ζ` soundness (`evalCoreTerm_beta_sound`, `evalCoreTerm_eta_sound`,
  `evalCoreTerm_zeta_sound`, `rfl`, `0` axioms, `0` `funext`), classifies untyped `DaoliUCIC.Term`
  exhaustively via 7-arm `termLawOrigin` + clean-`S1` `CoreTerm` smart constructors (§3), and
  anchors `DeclKind.{inductive, ctor, recursor}` to `StepReach` (`迭`) initial-algebra induction
  (`stepReach_ind`, `stepReach_ind_base`, `stepReach_ind_step`) (§5).
- **What is NOT proved here:** full untyped μCIC typechecker soundness remains in
  `DaoliUCIC.CarneiroSoundness`; this module proves CwF soundness on the typed core fragment
  `TypedCoreTerm` and exact forgetful erasure (`TypedCoreTerm.toUCIC`) into `DaoliUCIC.Term`.

1. **Comprehension Telescope (`境`):**
   `TelExt`, `displayView` (`里 = Γ.A`, `表 = Γ`), `genericVar` (`var 0`), and `sectionMap`,
   with definitional splitting (`section_splits_display`, `genericVar_on_section`).
2. **Right-Adjoint `Π` Transpose, Counit & Direct Section Reindexing (`衡` + `境`, `Type u` lift):**
   `PiFam` (`pi`), `piTranspose` (`lam`), `piCounit` (`ε`), `piApp` (`app`), and `letSection` (`letIn`),
   proving definitional `β`, `η`, and `ζ` laws (`fibrational_beta`, `fibrational_eta`,
   `fibrational_zeta`, `fibrational_let_equals_beta`) by `rfl` with zero `funext` and zero axioms.
3. **Exhaustive 7-Constructor Origin Classification & Clean-`S1` Closure on untyped `DaoliUCIC.Term`:**
   7-arm zero-wildcard `termLawOrigin`, `all_seven_ucic_ctors_derived`, `lawOrigin_surjective`,
   and clean-`S1` `CoreTerm n` smart constructors (`mkSort`, `mkVar`, `mkConst`, `mkPi`, `mkLam`,
   `mkApp`, `mkLetIn`) with `Seal` commuting definitionally with `betaContract`, `zetaContract`,
   and `DaoliUCIC.Term.subst`.
4. **Constructive Syntactic-to-Semantic CwF Interpretation (`TypedCoreCtx` / `TypedCoreTerm`):**
   Well-typed 7-constructor core syntax `TypedCoreTerm`, forgetful erasure `TypedCoreTerm.toUCIC`
   matching `termLawOrigin`, semantic evaluation `evalCoreCtx` / `evalCoreTerm` into §1–§2 CwF
   combinators, and proved `β`/`η`/`ζ` soundness theorems linking syntax directly to
   `fibrational_beta` / `fibrational_eta` / `fibrational_zeta` (`rfl`, `0` axioms).
5. **`StepReach` (`迭`) Initial-Algebra Induction & `DeclKind` Anchoring:**
   Initial-algebra recursor `stepReach_ind` with `stepReach_ind_base` / `stepReach_ind_step`,
   `stepReach_initial_algebra`, and `declKind_triad_realized_by_stepReach` anchoring
   `DeclKind.{inductive, ctor, recursor}` directly to `StepReach` induction.
-/

namespace WenLi

open DaoliUCIC

universe u v w

/-! ## 1. Comprehension Telescope (`境`): Display Maps, Generic Variable & Sections -/

/-- Context extension `Γ.A = Σ γ : Γ, A γ` in the `境` comprehension telescope. -/
def TelExt (Γ : Type u) (A : Γ → Type v) : Type (max u v) :=
  Σ γ : Γ, A γ

/-- Display projection `p_A : Γ.A → Γ` (`里 = Γ.A`, `表 = Γ`). -/
def displayView (Γ : Type u) (A : Γ → Type v) : View (TelExt Γ A) Γ where
  proj := Sigma.fst

/-- Generic variable section (`var 0`) over the extended context `Γ.A`. -/
def genericVar {Γ : Type u} {A : Γ → Type v} (p : TelExt Γ A) :
    pullbackTy (displayView Γ A) A p :=
  p.2

/-- Context section `⟨id_Γ, a⟩ : Γ → Γ.A` induced by a term `a : (γ : Γ) → A γ`. -/
def sectionMap {Γ : Type u} {A : Γ → Type v} (a : (γ : Γ) → A γ) :
    View Γ (TelExt Γ A) where
  proj γ := ⟨γ, a γ⟩

theorem section_splits_display {Γ : Type u} {A : Γ → Type v} (a : (γ : Γ) → A γ) (γ : Γ) :
    (displayView Γ A).proj ((sectionMap a).proj γ) = γ :=
  rfl

theorem genericVar_on_section {Γ : Type u} {A : Γ → Type v} (a : (γ : Γ) → A γ) (γ : Γ) :
    genericVar ((sectionMap a).proj γ) = a γ :=
  rfl

/-! ## 2. Right-Adjoint `Π` Transpose, Counit & Direct Section Reindexing (`衡` + `境`) -/

/-- Right adjoint `Π_{p_A}` on proof-relevant families (`pi` constructor). -/
def PiFam {Γ : Type u} {A : Γ → Type v} (B : TelExt Γ A → Type w) : Γ → Type (max v w) :=
  fun γ => (a : A γ) → B ⟨γ, a⟩

/-- Right-adjoint transpose `Φ` (`lam` constructor): curries a section over `Γ.A` into `Π_{p_A} B`. -/
def piTranspose {Γ : Type u} {A : Γ → Type v} {B : TelExt Γ A → Type w}
    (b : (p : TelExt Γ A) → B p) : (γ : Γ) → PiFam B γ :=
  fun γ a => b ⟨γ, a⟩

/-- Right-adjoint counit `ε_B : p_A*(Π_{p_A} B) → B`. -/
def piCounit {Γ : Type u} {A : Γ → Type v} {B : TelExt Γ A → Type w} {p : TelExt Γ A}
    (f : pullbackTy (displayView Γ A) (PiFam B) p) : B p :=
  f p.2

/-- Dependent application (`app` constructor): counit `ε` pulled back along section `⟨id, a⟩`. -/
def piApp {Γ : Type u} {A : Γ → Type v} {B : TelExt Γ A → Type w}
    (f : (γ : Γ) → PiFam B γ) (a : (γ : Γ) → A γ) :
    (γ : Γ) → pullbackTy (sectionMap a) B γ :=
  fun γ => piCounit (p := ⟨γ, a γ⟩) (f γ)

/-- Direct section reindexing (`letIn` constructor): pulls `body` back along `sectionMap val`. -/
def letSection {Γ : Type u} {A : Γ → Type v} {B : TelExt Γ A → Type w}
    (val : (γ : Γ) → A γ) (body : (p : TelExt Γ A) → B p) :
    (γ : Γ) → pullbackTy (sectionMap val) B γ :=
  fun γ => body ((sectionMap val).proj γ)

/-- Definitional `β`-law (`rfl`, `0` axioms): applying `piTranspose b` to `a` equals section reindexing. -/
theorem fibrational_beta {Γ : Type u} {A : Γ → Type v} {B : TelExt Γ A → Type w}
    (b : (p : TelExt Γ A) → B p) (a : (γ : Γ) → A γ) :
    piApp (piTranspose b) a = fun γ => b ⟨γ, a γ⟩ :=
  rfl

/-- Definitional `η`-law (`rfl`, `0` axioms): transposing the counit recovers `f`. -/
theorem fibrational_eta {Γ : Type u} {A : Γ → Type v} {B : TelExt Γ A → Type w}
    (f : (γ : Γ) → PiFam B γ) :
    piTranspose (fun p => piCounit (p := p) (f p.1)) = f :=
  rfl

/-- Definitional `ζ`-law (`rfl`, `0` axioms): `letSection val body` evaluates `body` at `⟨γ, val γ⟩`. -/
theorem fibrational_zeta {Γ : Type u} {A : Γ → Type v} {B : TelExt Γ A → Type w}
    (val : (γ : Γ) → A γ) (body : (p : TelExt Γ A) → B p) :
    letSection val body = fun γ => body ⟨γ, val γ⟩ :=
  rfl

/-- Semantic coherence between `letSection` (`ζ`) and `piApp (piTranspose body) val` (`β`). -/
theorem fibrational_let_equals_beta {Γ : Type u} {A : Γ → Type v} {B : TelExt Γ A → Type w}
    (val : (γ : Γ) → A γ) (body : (p : TelExt Γ A) → B p) :
    letSection val body = piApp (piTranspose body) val :=
  rfl

/-! ## 3. Exhaustive 7-Constructor Origin Classification & Clean-`S1` Closure on `DaoliUCIC.Term` -/

/-- The Four Intrinsic Laws (`境 · 衡 · 迭 · 格`). -/
inductive CoreLaw where
  | jing
  | heng
  | die
  | ge

/-- Exact fibrational origin of each of the 7 `DaoliUCIC.Term` constructors. -/
inductive LawOrigin where
  | ge_sort
  | jing_var
  | die_ge_const
  | heng_pi
  | heng_lam
  | heng_app
  | jing_let

/-- Primary law anchor for each of the 7 `LawOrigin` roles (zero wildcards). -/
def LawOrigin.primaryLaw : LawOrigin → CoreLaw
  | .ge_sort => .ge
  | .jing_var => .jing
  | .die_ge_const => .die
  | .heng_pi => .heng
  | .heng_lam => .heng
  | .heng_app => .heng
  | .jing_let => .jing

/-- Exhaustive 7-arm classification mapping every `DaoliUCIC.Term` constructor to its law origin
(zero wildcards). -/
def termLawOrigin : Term → LawOrigin
  | .sort _ => .ge_sort
  | .var _ => .jing_var
  | .const _ _ _ => .die_ge_const
  | .pi _ _ _ _ _ => .heng_pi
  | .lam _ _ _ _ _ => .heng_lam
  | .app _ _ => .heng_app
  | .letIn _ _ _ => .jing_let

def allLawOrigins : List LawOrigin :=
  [.ge_sort, .jing_var, .die_ge_const, .heng_pi, .heng_lam, .heng_app, .jing_let]

theorem allLawOrigins_length : allLawOrigins.length = 7 :=
  rfl

/-- Every `DaoliUCIC.Term` falls into one of the 7 fibrational origins of `境 · 衡 · 迭 · 格`. -/
theorem all_seven_ucic_ctors_derived (t : Term) :
    termLawOrigin t ∈ allLawOrigins := by
  cases t with
  | sort _ => exact .head _
  | var _ => exact .tail _ (.head _)
  | const _ _ _ => exact .tail _ (.tail _ (.head _))
  | pi _ _ _ _ _ => exact .tail _ (.tail _ (.tail _ (.head _)))
  | lam _ _ _ _ _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | app _ _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  | letIn _ _ _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

/-- Surjectivity: every one of the 7 `LawOrigin` roles is inhabited by a clean-`S1` `DaoliUCIC.Term`. -/
theorem lawOrigin_surjective (o : LawOrigin) :
    ∃ t : Term, termLawOrigin t = o ∧ IsCleanS1Term t := by
  cases o with
  | ge_sort => exact ⟨Term.prop, rfl, fun _ h => nomatch h⟩
  | jing_var => exact ⟨.var 0, rfl, fun _ h => nomatch h⟩
  | die_ge_const => exact ⟨Term.constSimple 0, rfl, fun _ h => nomatch h⟩
  | heng_pi =>
    refine ⟨Term.piClean Term.prop Term.prop, rfl, fun e he => ?_⟩
    cases he with
    | head => exact cleanS1_isCleanS1Taint
    | tail _ he₁ =>
      cases he₁ with
      | head => exact cleanS1_isCleanS1Taint
      | tail _ he₂ => cases he₂
  | heng_lam =>
    refine ⟨Term.lamClean Term.prop (.var 0), rfl, fun e he => ?_⟩
    cases he with
    | head => exact cleanS1_isCleanS1Taint
    | tail _ he₁ =>
      cases he₁ with
      | head => exact cleanS1_isCleanS1Taint
      | tail _ he₂ => cases he₂
  | heng_app => exact ⟨.app (.var 0) (.var 1), rfl, fun _ h => nomatch h⟩
  | jing_let => exact ⟨.letIn Term.prop (.var 0) (.var 0), rfl, fun _ h => nomatch h⟩

private theorem wenli_mem_append_split {α : Type} {x : α} {xs ys : List α}
    (h : x ∈ xs ++ ys) : x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact .inr h
  | cons _ _ ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ ht =>
      cases ih ht with
      | inl hl => exact .inl (.tail _ hl)
      | inr hr => exact .inr hr

/-! ### Clean-`S1` `CoreTerm n` Smart Constructors Covering All 7 `DaoliUCIC.Term` Forms -/

/-- `格` (`sort`): constructs a clean `S1` universe term in `CoreTerm n`. -/
def CoreTerm.mkSort (n : Nat) (l : Level) : CoreTerm n where
  body := .sort l
  clean := fun _ h => nomatch h
  status := .ding
  isDing := rfl

/-- `境` (`var`): constructs a clean `S1` telescope projection variable in `CoreTerm n`. -/
def CoreTerm.mkVar (n : Nat) (i : Nat) : CoreTerm n where
  body := .var i
  clean := fun _ h => nomatch h
  status := .ding
  isDing := rfl

/-- `迭 + 格` (`const`): constructs a clean `S1` constant reference given clean taint arguments. -/
def CoreTerm.mkConst (n : Nat) (id : ConstId) (lvls : List Level) (effs : List TaintEffect)
    (hClean : ∀ e, e ∈ effs → IsCleanS1Taint e) : CoreTerm n where
  body := .const id lvls effs
  clean := hClean
  status := .ding
  isDing := rfl

/-- `衡` (`pi`): constructs a clean `S1` dependent product in `CoreTerm n`. -/
def CoreTerm.mkPi {n : Nat} (role : RoleSlot) (domEff latentEff : TaintEffect)
    (hDomEff : IsCleanS1Taint domEff) (hLatEff : IsCleanS1Taint latentEff)
    (dom cod : CoreTerm n) : CoreTerm n where
  body := .pi role domEff latentEff dom.body cod.body
  clean := fun e he => by
    cases he with
    | head => exact hDomEff
    | tail _ he₁ =>
      cases he₁ with
      | head => exact hLatEff
      | tail _ he₂ =>
        cases wenli_mem_append_split he₂ with
        | inl hd => exact dom.clean e hd
        | inr hc => exact cod.clean e hc
  status := .ding
  isDing := rfl

/-- `衡` (`lam`): constructs a clean `S1` adjoint-transpose abstraction in `CoreTerm n`. -/
def CoreTerm.mkLam {n : Nat} (role : RoleSlot) (domEff captureEff : TaintEffect)
    (hDomEff : IsCleanS1Taint domEff) (hCapEff : IsCleanS1Taint captureEff)
    (dom body : CoreTerm n) : CoreTerm n where
  body := .lam role domEff captureEff dom.body body.body
  clean := fun e he => by
    cases he with
    | head => exact hDomEff
    | tail _ he₁ =>
      cases he₁ with
      | head => exact hCapEff
      | tail _ he₂ =>
        cases wenli_mem_append_split he₂ with
        | inl hd => exact dom.clean e hd
        | inr hb => exact body.clean e hb
  status := .ding
  isDing := rfl

/-- `衡 + 境` (`app`): constructs a clean `S1` counit application in `CoreTerm n`. -/
def CoreTerm.mkApp {n : Nat} (fn arg : CoreTerm n) : CoreTerm n where
  body := .app fn.body arg.body
  clean := fun e he => by
    cases wenli_mem_append_split he with
    | inl hf => exact fn.clean e hf
    | inr ha => exact arg.clean e ha
  status := .ding
  isDing := rfl

/-- `境` (`letIn`): constructs a clean `S1` direct section binding in `CoreTerm n`. -/
def CoreTerm.mkLetIn {n : Nat} (dom val body : CoreTerm n) : CoreTerm n where
  body := .letIn dom.body val.body body.body
  clean := fun e he => by
    cases wenli_mem_append_split he with
    | inl hdv =>
      cases wenli_mem_append_split hdv with
      | inl hd => exact dom.clean e hd
      | inr hv => exact val.clean e hv
    | inr hb => exact body.clean e hb
  status := .ding
  isDing := rfl

structure SmartCtorOriginRecord (n : Nat) (l : Level) (i : Nat) (id : ConstId)
    (dom cod body arg val : CoreTerm n) : Prop where
  sortOrigin : termLawOrigin (Seal (CoreTerm.mkSort n l)).term = .ge_sort
  varOrigin : termLawOrigin (Seal (CoreTerm.mkVar n i)).term = .jing_var
  constOrigin : termLawOrigin (Seal (CoreTerm.mkConst n id [] [] (fun _ h => nomatch h))).term = .die_ge_const
  piOrigin : termLawOrigin (Seal (CoreTerm.mkPi .any .cleanS1 .cleanS1 cleanS1_isCleanS1Taint cleanS1_isCleanS1Taint dom cod)).term = .heng_pi
  lamOrigin : termLawOrigin (Seal (CoreTerm.mkLam .any .cleanS1 .cleanS1 cleanS1_isCleanS1Taint cleanS1_isCleanS1Taint dom body)).term = .heng_lam
  appOrigin : termLawOrigin (Seal (CoreTerm.mkApp body arg)).term = .heng_app
  letInOrigin : termLawOrigin (Seal (CoreTerm.mkLetIn dom val body)).term = .jing_let

/-- Every smart constructor carries its exact expected `LawOrigin` and seals cleanly (`rfl`). -/
theorem coreTerm_smart_ctors_origin (n : Nat) (l : Level) (i : Nat) (id : ConstId)
    (dom cod body arg val : CoreTerm n) :
    SmartCtorOriginRecord n l i id dom cod body arg val where
  sortOrigin := rfl
  varOrigin := rfl
  constOrigin := rfl
  piOrigin := rfl
  lamOrigin := rfl
  appOrigin := rfl
  letInOrigin := rfl

/-- `Seal` commutes definitionally with `CoreTerm.betaContract`, `CoreTerm.zetaContract`, and
`DaoliUCIC.Term.subst` on smart-constructed terms. -/
theorem seal_derived_reductions_commute {n : Nat} (depth : Nat) (body arg val : CoreTerm n) :
    (Seal (CoreTerm.betaContract body arg)).term = Term.substTop (Seal body).term (Seal arg).term ∧
    (Seal (CoreTerm.zetaContract val body)).term = Term.substTop (Seal body).term (Seal val).term ∧
    (Seal (body.subst depth arg)).term = (Seal body).term.subst depth (Seal arg).term :=
  ⟨rfl, rfl, rfl⟩

/-! ## 4. Constructive Syntactic-to-Semantic CwF Interpretation (`TypedCoreCtx` / `TypedCoreTerm`) -/

/-- Type codes for the constructive typed core fragment (`TypedCoreTerm`), interpreted into
`Type` via `evalCoreTy` and §2's `PiFam`. -/
inductive CoreTy : Type where
  | universe (l : Level)
  | base (id : ConstId)
  | pi (dom cod : CoreTy)

/-- Forgetful erasure of a `CoreTy` code into a clean-`S1` `DaoliUCIC.Term`. -/
def CoreTy.toUCIC : CoreTy → Term
  | .universe l => .sort l
  | .base id => Term.constSimple id
  | .pi dom cod => Term.piClean dom.toUCIC (cod.toUCIC.shift 1 0)

/-- Semantic decoding of `CoreTy` into `Type`, using §2's `PiFam` for function spaces. -/
def evalCoreTy (baseTy : ConstId → Type) : CoreTy → Type
  | .universe _ => CoreTy
  | .base id => baseTy id
  | .pi dom cod =>
      PiFam (Γ := Unit) (A := fun _ => evalCoreTy baseTy dom)
        (fun _ => evalCoreTy baseTy cod) ()

/-- Semantic interpretation environment for `TypedCoreTerm`: interprets base types and constants. -/
structure CoreSemEnv where
  baseTy : ConstId → Type
  constVal : (id : ConstId) → (lvls : List Level) → (effs : List TaintEffect) →
    (A : CoreTy) → evalCoreTy baseTy A

/-- Typed core context telescope (`Γ_n = Γ_{n-1}.A_{n-1} → … → Γ_0 = 1`). -/
inductive TypedCoreCtx : Type where
  | nil : TypedCoreCtx
  | ext (Γ : TypedCoreCtx) (A : CoreTy) : TypedCoreCtx

/-- Evaluates a `TypedCoreCtx` directly into a nested §1 `TelExt` comprehension telescope. -/
def evalCoreCtx (baseTy : ConstId → Type) : TypedCoreCtx → Type
  | .nil => PUnit
  | .ext Γ A => TelExt (evalCoreCtx baseTy Γ) (fun _ => evalCoreTy baseTy A)

/-- Well-scoped, well-typed de Bruijn variable in `TypedCoreCtx`. -/
inductive TypedCoreVar : TypedCoreCtx → CoreTy → Type where
  | vz {Γ : TypedCoreCtx} {A : CoreTy} : TypedCoreVar (.ext Γ A) A
  | vs {Γ : TypedCoreCtx} {A B : CoreTy} : TypedCoreVar Γ A → TypedCoreVar (.ext Γ B) A

/-- Forgetful erasure of `TypedCoreVar` to a raw de Bruijn index `Nat`. -/
def TypedCoreVar.toIndex : {Γ : TypedCoreCtx} → {A : CoreTy} → TypedCoreVar Γ A → Nat
  | _, _, .vz => 0
  | _, _, .vs v => v.toIndex + 1

/-- Evaluates `TypedCoreVar` via §1's `genericVar` (`var 0`) and `displayView` (`p_A`) projections. -/
def evalCoreVar (baseTy : ConstId → Type) :
    {Γ : TypedCoreCtx} → {A : CoreTy} → TypedCoreVar Γ A →
    (γ : evalCoreCtx baseTy Γ) → evalCoreTy baseTy A
  | _, _, @TypedCoreVar.vz Γ A =>
      fun p => genericVar (Γ := evalCoreCtx baseTy Γ) (A := fun _ => evalCoreTy baseTy A) p
  | _, _, @TypedCoreVar.vs Γ _ B v =>
      fun p => evalCoreVar baseTy v
        ((displayView (evalCoreCtx baseTy Γ) (fun _ => evalCoreTy baseTy B)).proj p)

/-- Well-typed core syntax fragment covering all 7 `DaoliUCIC.Term` forms
(`sort`, `var`, `const`, `pi`, `lam`, `app`, `letIn`). -/
inductive TypedCoreTerm : TypedCoreCtx → CoreTy → Type where
  | sort {Γ : TypedCoreCtx} (l : Level) :
      TypedCoreTerm Γ (.universe (.succ l))
  | var {Γ : TypedCoreCtx} {A : CoreTy} (v : TypedCoreVar Γ A) :
      TypedCoreTerm Γ A
  | const {Γ : TypedCoreCtx} (id : ConstId) (lvls : List Level) (effs : List TaintEffect)
      (A : CoreTy) :
      TypedCoreTerm Γ A
  | pi {Γ : TypedCoreCtx} (role : RoleSlot) (domEff latentEff : TaintEffect)
      {l₁ l₂ : Level}
      (dom : TypedCoreTerm Γ (.universe l₁))
      (cod : TypedCoreTerm (.ext Γ (.universe l₁)) (.universe l₂)) :
      TypedCoreTerm Γ (.universe (.imax l₁ l₂))
  | lam {Γ : TypedCoreCtx} (role : RoleSlot) (domEff captureEff : TaintEffect)
      {A B : CoreTy}
      (body : TypedCoreTerm (.ext Γ A) B) :
      TypedCoreTerm Γ (.pi A B)
  | app {Γ : TypedCoreCtx} {A B : CoreTy}
      (fn : TypedCoreTerm Γ (.pi A B))
      (arg : TypedCoreTerm Γ A) :
      TypedCoreTerm Γ B
  | letIn {Γ : TypedCoreCtx} {A B : CoreTy}
      (val : TypedCoreTerm Γ A)
      (body : TypedCoreTerm (.ext Γ A) B) :
      TypedCoreTerm Γ B

/-- Forgetful erasure from `TypedCoreTerm` to untyped `DaoliUCIC.Term` covering all 7 forms. -/
def TypedCoreTerm.toUCIC : {Γ : TypedCoreCtx} → {A : CoreTy} → TypedCoreTerm Γ A → Term
  | _, _, .sort l => .sort l
  | _, _, .var v => .var v.toIndex
  | _, _, .const id lvls effs _ => .const id lvls effs
  | _, _, .pi role domEff latentEff dom cod =>
      .pi role domEff latentEff dom.toUCIC cod.toUCIC
  | _, _, @TypedCoreTerm.lam _ role domEff captureEff A _ body =>
      .lam role domEff captureEff A.toUCIC body.toUCIC
  | _, _, .app fn arg => .app fn.toUCIC arg.toUCIC
  | _, _, @TypedCoreTerm.letIn _ A _ val body =>
      .letIn A.toUCIC val.toUCIC body.toUCIC

/-- Exhaustive 7-arm law-origin classification directly on `TypedCoreTerm` (zero wildcards). -/
def TypedCoreTerm.lawOrigin : {Γ : TypedCoreCtx} → {A : CoreTy} → TypedCoreTerm Γ A → LawOrigin
  | _, _, .sort _ => .ge_sort
  | _, _, .var _ => .jing_var
  | _, _, .const _ _ _ _ => .die_ge_const
  | _, _, .pi _ _ _ _ _ => .heng_pi
  | _, _, .lam _ _ _ _ => .heng_lam
  | _, _, .app _ _ => .heng_app
  | _, _, .letIn _ _ => .jing_let

/-- Forgetful erasure `TypedCoreTerm.toUCIC` preserves `termLawOrigin` identically across all 7
constructors (`rfl`, `0` axioms). -/
theorem typedCoreTerm_toUCIC_matches_origin {Γ : TypedCoreCtx} {A : CoreTy}
    (t : TypedCoreTerm Γ A) :
    termLawOrigin t.toUCIC = t.lawOrigin := by
  cases t <;> rfl

/-- Every one of the 7 `LawOrigin` roles is inhabited by a well-typed `TypedCoreTerm` whose
forgetful erasure `toUCIC` matches that exact `termLawOrigin`. -/
theorem typedCoreTerm_covers_all_seven_origins (o : LawOrigin) :
    ∃ (Γ : TypedCoreCtx) (A : CoreTy) (t : TypedCoreTerm Γ A),
      termLawOrigin t.toUCIC = o := by
  cases o with
  | ge_sort => exact ⟨.nil, .universe (.succ .zero), .sort .zero, rfl⟩
  | jing_var => exact ⟨.ext .nil (.base 0), .base 0, .var .vz, rfl⟩
  | die_ge_const => exact ⟨.nil, .base 0, .const 0 [] [] (.base 0), rfl⟩
  | heng_pi =>
      exact ⟨.nil, .universe (.imax (.succ .zero) (.succ .zero)),
        .pi .any .cleanS1 .cleanS1 (.sort .zero) (.sort .zero), rfl⟩
  | heng_lam =>
      exact ⟨.nil, .pi (.base 0) (.base 0),
        .lam .any .cleanS1 .cleanS1 (.var .vz), rfl⟩
  | heng_app =>
      exact ⟨.ext (.ext .nil (.pi (.base 0) (.base 0))) (.base 0), .base 0,
        .app (.var (.vs .vz)) (.var .vz), rfl⟩
  | jing_let =>
      exact ⟨.ext .nil (.base 0), .base 0,
        .letIn (.var .vz) (.var .vz), rfl⟩

/-- Constructive semantic evaluation of `TypedCoreTerm` directly into §1–§2 CwF combinators
(`genericVar`, `displayView`, `sectionMap`, `piTranspose`, `piApp`, `letSection`). -/
def evalCoreTerm (env : CoreSemEnv) :
    {Γ : TypedCoreCtx} → {A : CoreTy} → TypedCoreTerm Γ A →
    (γ : evalCoreCtx env.baseTy Γ) → evalCoreTy env.baseTy A
  | _, _, .sort l => fun _ => .universe l
  | _, _, .var v => evalCoreVar env.baseTy v
  | _, _, .const id lvls effs A => fun _ => env.constVal id lvls effs A
  | _, _, .pi _ _ _ dom cod =>
      fun γ =>
        .pi (evalCoreTerm env dom γ)
            (evalCoreTerm env cod ((sectionMap (evalCoreTerm env dom)).proj γ))
  | _, _, @TypedCoreTerm.lam Γ _ _ _ A B body =>
      piTranspose (Γ := evalCoreCtx env.baseTy Γ)
        (A := fun _ => evalCoreTy env.baseTy A)
        (B := fun _ => evalCoreTy env.baseTy B)
        (evalCoreTerm env body)
  | _, _, @TypedCoreTerm.app Γ A B fn arg =>
      piApp (Γ := evalCoreCtx env.baseTy Γ)
        (A := fun _ => evalCoreTy env.baseTy A)
        (B := fun _ => evalCoreTy env.baseTy B)
        (evalCoreTerm env fn) (evalCoreTerm env arg)
  | _, _, @TypedCoreTerm.letIn Γ A B val body =>
      letSection (Γ := evalCoreCtx env.baseTy Γ)
        (A := fun _ => evalCoreTy env.baseTy A)
        (B := fun _ => evalCoreTy env.baseTy B)
        (evalCoreTerm env val) (evalCoreTerm env body)

/-- Variable-on-section soundness (`rfl`, `0` axioms): evaluating `var .vz` along
`sectionMap (evalCoreTerm env val)` recovers `evalCoreTerm env val`, instantiating §1's
`genericVar_on_section`. -/
theorem evalCoreTerm_var0_on_section (env : CoreSemEnv) {Γ : TypedCoreCtx} {A : CoreTy}
    (val : TypedCoreTerm Γ A) (γ : evalCoreCtx env.baseTy Γ) :
    evalCoreTerm env (.var (@TypedCoreVar.vz Γ A)) ((sectionMap (evalCoreTerm env val)).proj γ) =
      evalCoreTerm env val γ :=
  genericVar_on_section (evalCoreTerm env val) γ

/-- **Constructive `β`-soundness (`evalCoreTerm_beta_sound`, `rfl`, `0` axioms):**
Evaluating syntactic `app (lam ... body) arg` equals evaluating `body` reindexed along
`sectionMap (evalCoreTerm env arg)`, directly instantiating §2's `fibrational_beta`. -/
theorem evalCoreTerm_beta_sound (env : CoreSemEnv) {Γ : TypedCoreCtx} {A B : CoreTy}
    (role : RoleSlot) (domEff captureEff : TaintEffect)
    (body : TypedCoreTerm (.ext Γ A) B) (arg : TypedCoreTerm Γ A) :
    evalCoreTerm env (.app (.lam role domEff captureEff body) arg) =
      fun γ => evalCoreTerm env body ((sectionMap (evalCoreTerm env arg)).proj γ) :=
  fibrational_beta (evalCoreTerm env body) (evalCoreTerm env arg)

/-- **Constructive `η`-soundness (`evalCoreTerm_eta_sound`, `rfl`, `0` axioms):**
Transposing the §2 counit applied to `evalCoreTerm env fn` recovers `evalCoreTerm env fn`,
directly instantiating §2's `fibrational_eta`. -/
theorem evalCoreTerm_eta_sound (env : CoreSemEnv) {Γ : TypedCoreCtx} {A B : CoreTy}
    (fn : TypedCoreTerm Γ (.pi A B)) :
    piTranspose (Γ := evalCoreCtx env.baseTy Γ)
      (A := fun _ => evalCoreTy env.baseTy A)
      (B := fun _ => evalCoreTy env.baseTy B)
      (fun p => piCounit (B := fun _ => evalCoreTy env.baseTy B) (p := p) (evalCoreTerm env fn p.1)) =
      evalCoreTerm env fn :=
  fibrational_eta (Γ := evalCoreCtx env.baseTy Γ)
    (A := fun _ => evalCoreTy env.baseTy A)
    (B := fun _ => evalCoreTy env.baseTy B)
    (evalCoreTerm env fn)

/-- **Constructive `ζ`-soundness (`evalCoreTerm_zeta_sound`, `rfl`, `0` axioms):**
Evaluating syntactic `letIn val body` equals evaluating `body` reindexed along
`sectionMap (evalCoreTerm env val)`, directly instantiating §2's `fibrational_zeta`. -/
theorem evalCoreTerm_zeta_sound (env : CoreSemEnv) {Γ : TypedCoreCtx} {A B : CoreTy}
    (val : TypedCoreTerm Γ A) (body : TypedCoreTerm (.ext Γ A) B) :
    evalCoreTerm env (.letIn val body) =
      fun γ => evalCoreTerm env body ((sectionMap (evalCoreTerm env val)).proj γ) :=
  fibrational_zeta (evalCoreTerm env val) (evalCoreTerm env body)

/-- **Constructive `ζ = β` coherence (`evalCoreTerm_let_equals_beta`, `rfl`, `0` axioms):**
Syntactic `letIn val body` and `app (lam ... body) val` have definitionally identical CwF
interpretations, directly instantiating §2's `fibrational_let_equals_beta`. -/
theorem evalCoreTerm_let_equals_beta (env : CoreSemEnv) {Γ : TypedCoreCtx} {A B : CoreTy}
    (role : RoleSlot) (domEff captureEff : TaintEffect)
    (val : TypedCoreTerm Γ A) (body : TypedCoreTerm (.ext Γ A) B) :
    evalCoreTerm env (.letIn val body) =
      evalCoreTerm env (.app (.lam role domEff captureEff body) val) :=
  fibrational_let_equals_beta (evalCoreTerm env val) (evalCoreTerm env body)

/-! ## 5. `StepReach` (`迭`) Initial-Algebra Induction & `DeclKind` Anchoring -/

/-- Initial-algebra recursor (`recursor`) for Law 3 (`迭`): any relation `P : S → S → Prop`
closed under the `StepReach` constructors (`.refl` and `.step`) contains `StepReach R`. -/
theorem stepReach_ind {S : Type u} {R : S → S → Prop} (P : S → S → Prop)
    (hBase : ∀ s, P s s)
    (hStep : ∀ {a b c}, R a b → StepReach R b c → P b c → P a c) :
    ∀ {a b}, StepReach R a b → P a b
  | _, _, .refl s => hBase s
  | _, _, .step hab hbc => hStep hab hbc (stepReach_ind P hBase hStep hbc)

/-- Initial-algebra base computation law (`ι_refl`) for `StepReach` induction (`rfl`, `0` axioms). -/
theorem stepReach_ind_base {S : Type u} {R : S → S → Prop} (P : S → S → Prop)
    (hBase : ∀ s, P s s)
    (hStep : ∀ {a b c}, R a b → StepReach R b c → P b c → P a c)
    (s : S) :
    stepReach_ind P hBase hStep (.refl s) = hBase s :=
  rfl

/-- Initial-algebra step computation law (`ι_step`) for `StepReach` induction (`rfl`, `0` axioms). -/
theorem stepReach_ind_step {S : Type u} {R : S → S → Prop} (P : S → S → Prop)
    (hBase : ∀ s, P s s)
    (hStep : ∀ {a b c}, R a b → StepReach R b c → P b c → P a c)
    {a b c : S} (hab : R a b) (hbc : StepReach R b c) :
    stepReach_ind P hBase hStep (.step hab hbc) =
      hStep hab hbc (stepReach_ind P hBase hStep hbc) :=
  rfl

/-- Initial-algebra characterization of `StepReach R` (`迭`): `StepReach R` realizes both
constructor introduction rules (`.refl`, `.step`) and the least-relation recursor `stepReach_ind`. -/
theorem stepReach_initial_algebra {S : Type u} (R : S → S → Prop) :
    (∀ s, StepReach R s s) ∧
    (∀ {a b c}, R a b → StepReach R b c → StepReach R a c) ∧
    (∀ P : S → S → Prop,
      (∀ s, P s s) →
      (∀ {a b c}, R a b → StepReach R b c → P b c → P a c) →
      ∀ {a b}, StepReach R a b → P a b) :=
  ⟨StepReach.refl, fun hab hbc => .step hab hbc, fun P hBase hStep => stepReach_ind P hBase hStep⟩

/-- Exact origin of each `DaoliUCIC.DeclKind` declaration form. -/
inductive DeclLawOrigin where
  | jing_def
  | heng_thm
  | die_inductive
  | die_ctor
  | die_recursor

/-- Exhaustive 5-arm classification of `DaoliUCIC.DeclKind` (zero wildcards). -/
def declKindOrigin : DeclKind → DeclLawOrigin
  | .def_ _ _ => .jing_def
  | .thm _ => .heng_thm
  | .inductive _ => .die_inductive
  | .ctor _ => .die_ctor
  | .recursor _ => .die_recursor

def DeclLawOrigin.primaryLaw : DeclLawOrigin → CoreLaw
  | .jing_def => .jing
  | .heng_thm => .heng
  | .die_inductive => .die
  | .die_ctor => .die
  | .die_recursor => .die

/-- Boolean predicate identifying the `迭`-anchored inductive/ctor/recursor triad (zero wildcards). -/
def isDieInductiveTriad : DeclKind → Bool
  | .def_ _ _ => false
  | .thm _ => false
  | .inductive _ => true
  | .ctor _ => true
  | .recursor _ => true

/-- Every inductive declaration, constructor, and recursor in `DaoliUCIC.DeclKind` classifies
under Law 3 (`迭`). -/
theorem declKind_inductive_triad_anchored_in_die :
    ∀ k : DeclKind, isDieInductiveTriad k = true ↔ (declKindOrigin k).primaryLaw = .die
  | .def_ _ _ => ⟨fun h => Bool.noConfusion h, fun h => CoreLaw.noConfusion h⟩
  | .thm _ => ⟨fun h => Bool.noConfusion h, fun h => CoreLaw.noConfusion h⟩
  | .inductive _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .ctor _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .recursor _ => ⟨fun _ => rfl, fun _ => rfl⟩

/-- Semantic realization predicate linking the `DeclKind.{inductive, ctor, recursor}` triad
directly to the `StepReach` (`迭`) initial algebra: carrier (`inductive`), introduction rules
(`ctor`), and `stepReach_ind` elimination (`recursor`). -/
def declKindStepReachRole {S : Type u} (R : S → S → Prop) : DeclKind → Prop
  | .def_ _ _ => True
  | .thm _ => True
  | .inductive _ => ∃ F : S → S → Prop, ∀ a b, F a b ↔ StepReach R a b
  | .ctor _ => (∀ s, StepReach R s s) ∧ (∀ {a b c}, R a b → StepReach R b c → StepReach R a c)
  | .recursor _ =>
      ∀ (P : S → S → Prop),
        (∀ s, P s s) →
        (∀ {a b c}, R a b → StepReach R b c → P b c → P a c) →
        ∀ {a b}, StepReach R a b → P a b

/-- Anchors `DeclKind.{inductive, ctor, recursor}` constructively to the `StepReach` (`迭`)
initial-algebra carrier, constructors, and `stepReach_ind` recursor. -/
theorem declKind_triad_realized_by_stepReach {S : Type u} (R : S → S → Prop) :
    ∀ k : DeclKind, declKindStepReachRole R k
  | .def_ _ _ => trivial
  | .thm _ => trivial
  | .inductive _ => ⟨StepReach R, fun _ _ => Iff.rfl⟩
  | .ctor _ => ⟨StepReach.refl, fun hab hbc => .step hab hbc⟩
  | .recursor _ => fun P hBase hStep => stepReach_ind P hBase hStep

end WenLi
