import WenLi.Laws
import DaoliUCIC.LevelAlgebra
import DaoliUCIC.TaintLattice
import DaoliUCIC.Syntax

set_option genInjectivity false

/-!
# WenLi.Sealing — Zero-Duplication Sealing Bridge onto `DaoliUCIC` (`0` axioms, `Init`-only)

Directly imports `DaoliUCIC.LevelAlgebra`, `DaoliUCIC.TaintLattice`, and `DaoliUCIC.Syntax`
(ZERO duplicated AST, level algebra, or substitution code!) and establishes:
1. **Clean `S1` Sealing Discipline (`IsCleanS1Taint`, `IsCleanS1Term`):**
   Every annotation in `DaoliUCIC.Term.annotations` is strictly `S1` with `offers = []` and
   `effVars = []`, proven equivalent to `DaoliUCIC.TaintEffect.isCleanS1 = true`.
2. **Sealing Functor `Seal` & Embedding `Embed_n` (`Seal ∘ Embed_n = id` & `Embed_n ∘ Seal = id`):**
   Bridges `CoreTerm n` (`Core[li n, Disc, 定, D=[]]`) and `CleanS1Term` directly over
   `DaoliUCIC.Term`, preserving `DaoliUCIC.Term.subst`, `β`-contraction, `ζ`-contraction, and
   `DaoliUCIC.Level.eval_subst`.
3. **Universal `Pi`-Closure of Open Debt Premises (`closeCleanS1DebtWithPi`):**
   Closes clean `S1` residual debt lists into sealed `DaoliUCIC.Term.pi` telescopes.
4. **Wall-4 Soundness (`QuotedRef`, `wall4_quote_sound_lift`, `wall4_level_eval_subst`):**
   Strict `v < n` stratification guards + `DaoliUCIC.Term.instLevelsAndEffs_forbids_u`.
5. **Non-Sealability of All Five Barriers (`S2`, `S3`, `U`, `QueV`, `StepRetired`):**
   Machine-checked proofs that empirical `S2`, normative `S3`, reading `U`, open split `QueV`,
   and dynamically retired `StepRetired` claims cannot enter the clean `S1` `DCERT\x01` core.
-/

namespace WenLi

open DaoliUCIC

universe u v

/-! ## 1. Mode–Taint Roundtrip & Clean `S1` Discipline (Directly Over `DaoliUCIC`) -/

/-- Project `ModeEffect` directly onto its wrapped `DaoliUCIC.TaintEffect`. -/
def sealMode (m : ModeEffect) : TaintEffect :=
  m.taint

/-- Embed any `DaoliUCIC.TaintEffect` into `ModeEffect` at ambient Wall-4 stratum `n`. -/
def embedMode (n : Nat) (t : TaintEffect) : ModeEffect where
  base := ModeBase.ofUCICStratum n t.stratum
  taint := t
  stratumSync := (modeBase_to_of_ucicStratum n t.stratum).symm

theorem sealMode_embedMode_id (n : Nat) (t : TaintEffect) :
    sealMode (embedMode n t) = t :=
  rfl

/-- Clean `S1` (`理`, zero offers, zero effect variables) discipline for `DaoliUCIC.TaintEffect`. -/
def IsCleanS1Taint (t : TaintEffect) : Prop :=
  t.stratum = .S1 ∧ t.offers = [] ∧ t.effVars = []

theorem isCleanS1Taint_iff_bool (t : TaintEffect) :
    IsCleanS1Taint t ↔ t.isCleanS1 = true := by
  cases t with
  | mk s offs vars =>
    constructor
    · intro ⟨hs, ho, hv⟩
      subst hs; subst ho; subst hv
      rfl
    · intro h
      unfold TaintEffect.isCleanS1 at h
      have h12 := DaoliUCIC.and_true.mp h
      have h1 := DaoliUCIC.and_true.mp h12.1
      exact ⟨Stratum.beq_iff_eq.mp h1.1, TaintEffect.isEmpty_iff.mp h1.2,
             TaintEffect.isEmpty_iff.mp h12.2⟩

theorem cleanS1_isCleanS1Taint : IsCleanS1Taint TaintEffect.cleanS1 :=
  ⟨rfl, rfl, rfl⟩

theorem seal_mode_preserves_s1_clean (m : ModeEffect) (n : Nat)
    (hBase : m.base = .li n) (hOff : m.taint.offers = []) (hVars : m.taint.effVars = []) :
    IsCleanS1Taint (sealMode m) := by
  have hs : m.taint.stratum = .S1 := by
    have hSync := m.stratumSync
    rw [hBase] at hSync
    exact hSync
  exact ⟨hs, hOff, hVars⟩

theorem seal_mode_blocks_du (m : ModeEffect) :
    (sealMode m).stratum = .U ↔ m.base = .du := by
  cases m with
  | mk b t hSync =>
    change t.stratum = .U ↔ b = .du
    rw [hSync]
    cases b <;> constructor <;> intro h <;>
      first | rfl | exact Stratum.noConfusion h | exact ModeBase.noConfusion h

/-- Clean `S1` term predicate: every syntactic taint annotation in `t : DaoliUCIC.Term` is clean `S1`. -/
def IsCleanS1Term (t : Term) : Prop :=
  ∀ e : TaintEffect, e ∈ t.annotations → IsCleanS1Taint e

private theorem mem_append_elim {α : Type} {x : α} {xs ys : List α}
    (h : x ∈ xs ++ ys) : x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact .inr h
  | cons a xs ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ ht =>
      cases ih ht with
      | inl hl => exact .inl (.tail _ hl)
      | inr hr => exact .inr hr

private theorem mem_append_inl {α : Type} {x : α} {xs ys : List α} (h : x ∈ xs) :
    x ∈ xs ++ ys := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem mem_append_inr {α : Type} {x : α} {xs ys : List α} (h : x ∈ ys) :
    x ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact .tail _ ih

theorem rename_annotations (t : Term) (r : Nat → Nat) :
    (t.rename r).annotations = t.annotations := by
  induction t generalizing r with
  | sort _ | var _ | const _ _ _ => rfl
  | pi role de le a b ha hb | lam role de le a b ha hb =>
    simp only [Term.rename, Term.annotations]
    rw [ha r, hb (Term.upRen r)]
  | app f a hf ha =>
    simp only [Term.rename, Term.annotations]
    rw [hf r, ha r]
  | letIn a v b ha hv hb =>
    simp only [Term.rename, Term.annotations]
    rw [ha r, hv r, hb (Term.upRen r)]

theorem rename_preserves_cleanS1 (t : Term) (r : Nat → Nat) (ht : IsCleanS1Term t) :
    IsCleanS1Term (t.rename r) := by
  intro e he
  rw [rename_annotations] at he
  exact ht e he

theorem bind_preserves_cleanS1 (t : Term) (s : Nat → Term)
    (ht : IsCleanS1Term t) (hs : ∀ i, IsCleanS1Term (s i)) :
    IsCleanS1Term (t.bind s) := by
  induction t generalizing s with
  | sort _ => intro _ h; cases h
  | var i => exact hs i
  | const _ _ _ => exact ht
  | pi role de le a b ha hb | lam role de le a b ha hb =>
    have hde : IsCleanS1Taint de := ht de (.head _)
    have hle : IsCleanS1Taint le := ht le (.tail _ (.head _))
    have haClean : IsCleanS1Term a :=
      fun e he => ht e (.tail _ (.tail _ (mem_append_inl he)))
    have hbClean : IsCleanS1Term b :=
      fun e he => ht e (.tail _ (.tail _ (mem_append_inr he)))
    have hUp : ∀ i, IsCleanS1Term (Term.upSub s i) := by
      intro i
      cases i with
      | zero => intro _ h; cases h
      | succ j => exact rename_preserves_cleanS1 (s j) Nat.succ (hs j)
    intro e he
    cases he with
    | head => exact hde
    | tail _ he₁ =>
      cases he₁ with
      | head => exact hle
      | tail _ he₂ =>
        cases mem_append_elim he₂ with
        | inl hea => exact ha s haClean hs e hea
        | inr heb => exact hb (Term.upSub s) hbClean hUp e heb
  | app f a hf ha =>
    have hfClean : IsCleanS1Term f := fun e he => ht e (mem_append_inl he)
    have haClean : IsCleanS1Term a := fun e he => ht e (mem_append_inr he)
    intro e he
    cases mem_append_elim he with
    | inl hef => exact hf s hfClean hs e hef
    | inr hea => exact ha s haClean hs e hea
  | letIn a v b ha hv hb =>
    have haClean : IsCleanS1Term a :=
      fun e he => ht e (mem_append_inl (mem_append_inl he))
    have hvClean : IsCleanS1Term v :=
      fun e he => ht e (mem_append_inl (mem_append_inr he))
    have hbClean : IsCleanS1Term b :=
      fun e he => ht e (mem_append_inr he)
    have hUp : ∀ i, IsCleanS1Term (Term.upSub s i) := by
      intro i
      cases i with
      | zero => intro _ h; cases h
      | succ j => exact rename_preserves_cleanS1 (s j) Nat.succ (hs j)
    intro e he
    cases mem_append_elim he with
    | inl heav =>
      cases mem_append_elim heav with
      | inl hea => exact ha s haClean hs e hea
      | inr hev => exact hv s hvClean hs e hev
    | inr heb => exact hb (Term.upSub s) hbClean hUp e heb

theorem subst_preserves_cleanS1 (depth : Nat) (t arg : Term)
    (ht : IsCleanS1Term t) (hArg : IsCleanS1Term arg) :
    IsCleanS1Term (t.subst depth arg) := by
  apply bind_preserves_cleanS1 t (Term.replace depth arg) ht
  intro i
  unfold Term.replace
  cases Term.cutIndex depth i with
  | none => exact hArg
  | some _ => intro _ h; cases h

/-! ## 2. Sealing Functor `Seal` & Embedding `Embed_n` (`Seal ∘ Embed_n = id`) -/

/-- Proof-carrying clean `S1` `DaoliUCIC.Term` target. -/
structure CleanS1Term where
  term : Term
  clean : IsCleanS1Term term

/-- Ambient Wall-4 stratum `n`, zero-debt, `定`-grounded `WenLi` core carrier
(`Core[li n, Disc, 定, D=[]]`), directly wrapping `DaoliUCIC.Term`. -/
structure CoreTerm (n : Nat) where
  body : Term
  clean : IsCleanS1Term body
  status : EpistemicStatus
  isDing : status = .ding

/-- Embedding `Embed_n`: lifts a clean `S1` `DaoliUCIC.Term` into `CoreTerm n`. -/
def Embed_n (n : Nat) (t : CleanS1Term) : CoreTerm n where
  body := t.term
  clean := t.clean
  status := .ding
  isDing := rfl

/-- Sealing functor `Seal`: projects a `CoreTerm n` down to the frozen `DaoliUCIC.Term` core. -/
def Seal {n : Nat} (c : CoreTerm n) : CleanS1Term where
  term := c.body
  clean := c.clean

theorem seal_embed_id (n : Nat) (t : CleanS1Term) :
    Seal (Embed_n n t) = t := by
  cases t with
  | mk u hu => rfl

theorem embed_seal_id (n : Nat) (c : CoreTerm n) :
    Embed_n n (Seal c) = c := by
  cases c with
  | mk b hb st hst =>
    cases hst
    rfl

/-- Substitution on `CoreTerm n`, directly reusing `DaoliUCIC.Term.subst`. -/
def CoreTerm.subst {n : Nat} (depth : Nat) (t arg : CoreTerm n) : CoreTerm n where
  body := t.body.subst depth arg.body
  clean := subst_preserves_cleanS1 depth t.body arg.body t.clean arg.clean
  status := .ding
  isDing := rfl

theorem seal_commutes_subst {n : Nat} (depth : Nat) (t arg : CoreTerm n) :
    (Seal (t.subst depth arg)).term = (Seal t).term.subst depth (Seal arg).term :=
  rfl

/-- `β`-contraction in `CoreTerm n` (`App(Lam(..., body), arg) ↦ body[arg/0]`), reusing `DaoliUCIC.Term.substTop`. -/
def CoreTerm.betaContract {n : Nat} (body arg : CoreTerm n) : CoreTerm n :=
  body.subst 0 arg

theorem seal_preserves_beta {n : Nat} (body arg : CoreTerm n) :
    (Seal (CoreTerm.betaContract body arg)).term =
    Term.substTop (Seal body).term (Seal arg).term :=
  rfl

/-- `ζ`-contraction in `CoreTerm n` (`Let(dom, val, body) ↦ body[val/0]`), reusing `DaoliUCIC.Term.substTop`. -/
def CoreTerm.zetaContract {n : Nat} (val body : CoreTerm n) : CoreTerm n :=
  body.subst 0 val

theorem seal_preserves_zeta {n : Nat} (val body : CoreTerm n) :
    (Seal (CoreTerm.zetaContract val body)).term =
    Term.substTop (Seal body).term (Seal val).term :=
  rfl

/-- Universe-level substitution soundness bridged directly from `DaoliUCIC.Level.eval_subst`. -/
theorem wall4_level_eval_subst (l : Level) (args : List Level) (v : Nat → Nat) :
    (l.subst args).eval v = l.eval (fun p => (Level.lookup args p).getD .zero |>.eval v) :=
  Level.eval_subst l args v

/-! ## 3. Universal `Pi`-Closure of Clean `S1` Debt Telescopes (`closeCleanS1DebtWithPi`) -/

/-- Clean `S1` discipline over serialized `Pi`-closure debt premises directly over `DaoliUCIC`. -/
def AllCleanDebtPremises :
    List (RoleSlot × TaintEffect × TaintEffect × Term) → Prop
  | [] => True
  | (_, dEff, lEff, dom) :: rest =>
    IsCleanS1Taint dEff ∧ IsCleanS1Taint lEff ∧ IsCleanS1Term dom ∧ AllCleanDebtPremises rest

/-- Universally closes a finite list of open debt premises via `DaoliUCIC.Term.pi`. -/
def closeDebtWithPi :
    List (RoleSlot × TaintEffect × TaintEffect × Term) → Term → Term
  | [], body => body
  | (role, dEff, lEff, dom) :: rest, body =>
    .pi role dEff lEff dom (closeDebtWithPi rest body)

theorem closeDebtWithPi_preserves_clean_s1 :
    ∀ (debts : List (RoleSlot × TaintEffect × TaintEffect × Term)) (body : Term),
      AllCleanDebtPremises debts → IsCleanS1Term body → IsCleanS1Term (closeDebtWithPi debts body)
  | [], _, _, hBody => hBody
  | (_, _, _, _) :: rest, body, ⟨hd, hl, hDom, hRest⟩, hBody => by
    intro e he
    cases he with
    | head => exact hd
    | tail _ he₁ =>
      cases he₁ with
      | head => exact hl
      | tail _ he₂ =>
        cases mem_append_elim he₂ with
        | inl hed => exact hDom e hed
        | inr her => exact closeDebtWithPi_preserves_clean_s1 rest body hRest hBody e her

/-- Universally closes clean `S1` residual debt premises onto `CoreTerm n`. -/
def closeCleanS1DebtWithPi (n : Nat)
    (debts : List (RoleSlot × TaintEffect × TaintEffect × Term))
    (hDebts : AllCleanDebtPremises debts)
    (body : CoreTerm n) : CoreTerm n where
  body := closeDebtWithPi debts body.body
  clean := closeDebtWithPi_preserves_clean_s1 debts body.body hDebts body.clean
  status := .ding
  isDing := rfl

theorem seal_closeDebtWithPi_nil {n : Nat} (body : CoreTerm n) :
    (Seal (closeCleanS1DebtWithPi n [] trivial body)).term = (Seal body).term :=
  rfl

theorem seal_closeDebtWithPi_cons {n : Nat}
    (role : RoleSlot) (dEff lEff : TaintEffect) (dom : Term)
    (rest : List (RoleSlot × TaintEffect × TaintEffect × Term))
    (hDebts : AllCleanDebtPremises ((role, dEff, lEff, dom) :: rest))
    (body : CoreTerm n) :
    (Seal (closeCleanS1DebtWithPi n ((role, dEff, lEff, dom) :: rest) hDebts body)).term =
    .pi role dEff lEff dom (closeDebtWithPi rest body.body) :=
  rfl

/-! ## 4. Wall-4 Soundness (`StrictQuote` + `DaoliUCIC` Instantiation Guard) -/

/-- A Wall-4 quoted reference inside ambient stratum `n`, carrying a strict `v < n` proof. -/
structure QuotedRef (v n : Nat) where
  strict : StrictQuote v n
  inner : CoreTerm v

structure Wall4QuoteSoundness (v n : Nat) (q : QuotedRef v n) : Prop where
  strictLt : v < n
  distinctStrata : v ≠ n
  liftedHom : ModeHom (.li v) (.li n)
  cleanS1Seal : IsCleanS1Term (Seal q.inner).term

/-- **Wall-4 Quoting Soundness (`wall4_quote_sound_lift`):**
Every valid `QuotedRef v n` strictly separates `v ≠ n`, lifts via `ModeHom (.li v) (.li n)`,
and seals cleanly to `CleanS1Term` without self-quotation. -/
theorem wall4_quote_sound_lift {v n : Nat} (q : QuotedRef v n) :
    Wall4QuoteSoundness v n q where
  strictLt := q.strict
  distinctStrata := (ge_chu_ge_stratum_lift q.strict).2
  liftedHom := (ge_chu_ge_stratum_lift q.strict).1
  cleanS1Seal := q.inner.clean

/-- Self-quotation `QuotedRef n n` is strictly uninhabited. -/
theorem wall4_no_self_quotedRef (n : Nat) : ¬ Nonempty (QuotedRef n n) :=
  fun ⟨q⟩ => strictQuote_irrefl n q.strict

/-! ## 5. Non-Sealability of All Five Barriers (`S2`, `S3`, `U`, `QueV`, `StepRetired`) -/

/-- **Barrier 1 (`S2` Non-Sealability):** Empirical `S2` (`yan`) constants cannot enter `CleanS1Term`. -/
theorem non_sealable_s2 (id : ConstId) (lvls : List Level) (offs vars : List Nat) :
    ¬ IsCleanS1Term (.const id lvls [⟨.S2, offs, vars⟩]) :=
  fun hClean => Stratum.noConfusion (hClean ⟨.S2, offs, vars⟩ (.head _)).1

/-- **Barrier 2 (`S3` Non-Sealability):** Normative `S3` (`yuan`) constants cannot enter `CleanS1Term`. -/
theorem non_sealable_s3 (id : ConstId) (lvls : List Level) (offs vars : List Nat) :
    ¬ IsCleanS1Term (.const id lvls [⟨.S3, offs, vars⟩]) :=
  fun hClean => Stratum.noConfusion (hClean ⟨.S3, offs, vars⟩ (.head _)).1

/-- **Barrier 3 (`U` Non-Sealability):** Reading `U` (`du`) constants fail both `IsCleanS1Term`
and `DaoliUCIC.Term.instLevelsAndEffs` instantiation. -/
theorem non_sealable_u (id : ConstId) (lvls : List Level) (offs vars : List Nat)
    (instLvls : List Level) (instEffs : List TaintEffect) :
    ¬ IsCleanS1Term (.const id lvls [⟨.U, offs, vars⟩]) ∧
    (Term.const id lvls [⟨.U, offs, vars⟩]).instLevelsAndEffs instLvls instEffs = none :=
  ⟨fun hClean => Stratum.noConfusion (hClean ⟨.U, offs, vars⟩ (.head _)).1,
   Term.instLevelsAndEffs_forbids_u
     (.const id lvls [⟨.U, offs, vars⟩]) instLvls instEffs ⟨.U, offs, vars⟩ (.head _) rfl⟩

/-- **Barrier 4 (`QueV` Non-Sealability):** An open split `QueV v A b` refutes `DingV v A b`,
blocking any grounded `定` sealing witness over `(v, A, b)`. -/
theorem non_sealable_queV {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hQ : QueV v A b) :
    ¬ DingV v A b :=
  fun hD => dingV_not_queV hD hQ

/-- **Barrier 5 (`StepRetired` Non-Sealability):** A dynamically retired predicate (`退`)
cannot be sealed as a persistent `StepCarries` invariant nor as `DingV` at `s₂`. -/
theorem non_sealable_stepRetired {State : Type u} {Outer : Type v}
    {Step : State → State → Prop} {P : State → Prop} {s₁ s₂ : State}
    (ret : StepRetired Step P s₁ s₂) (view : View State Outer) :
    ¬ StepCarries Step P ∧ ¬ DingV view P (view.proj s₂) :=
  ⟨stepRetired_refutes_closed ret, fun hD => ret.retired (hD.2 s₂ rfl)⟩

structure FiveBarrierNonSealable
    {Inner : Type u} {Outer : Type v} {State : Type u}
    (id : ConstId) (lvls : List Level) (offs vars : List Nat)
    (v : View Inner Outer) (A : Inner → Prop) (b : Outer)
    (Step : State → State → Prop) (P : State → Prop) (s₁ s₂ : State)
    (sView : View State Outer) : Prop where
  blocksS2 : ¬ IsCleanS1Term (.const id lvls [⟨.S2, offs, vars⟩])
  blocksS3 : ¬ IsCleanS1Term (.const id lvls [⟨.S3, offs, vars⟩])
  blocksU : ¬ IsCleanS1Term (.const id lvls [⟨.U, offs, vars⟩])
  blocksQueV : ¬ DingV v A b
  blocksStepRetired : ¬ StepCarries Step P ∧ ¬ DingV sView P (sView.proj s₂)

/-- Unified five-barrier non-sealability theorem (`S2`, `S3`, `U`, `QueV`, `StepRetired`). -/
theorem non_sealable_five_barriers
    {Inner : Type u} {Outer : Type v} {State : Type u}
    (id : ConstId) (lvls : List Level) (offs vars : List Nat)
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hQ : QueV v A b)
    {Step : State → State → Prop} {P : State → Prop} {s₁ s₂ : State}
    (ret : StepRetired Step P s₁ s₂) (sView : View State Outer) :
    FiveBarrierNonSealable id lvls offs vars v A b Step P s₁ s₂ sView where
  blocksS2 := non_sealable_s2 id lvls offs vars
  blocksS3 := non_sealable_s3 id lvls offs vars
  blocksU := (non_sealable_u id lvls offs vars [] []).1
  blocksQueV := non_sealable_queV hQ
  blocksStepRetired := non_sealable_stepRetired ret sView

end WenLi
