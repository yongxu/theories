import DaoliUCIC.ModelSoundness

set_option warningAsError true
set_option genInjectivity false
set_option backward.match.sparseCases false

/-! PRC5 Aczel semantics for bounded universes.

The marked evaluator commutes with renaming and substitution. It interprets
the closed Eq.rec cast and its type in the two constant instances used by the
term. The membership and identity-action proofs use constant-family products.

`TopProduct` locates the remaining closure question at the upper endpoint of
the bounded judgment. The classical companion proves all three closures.
General elaboration, standard-environment validity and consistency remain open.
-/

namespace DaoliUCIC
namespace AczelConsistency

open AczelV AczelBoundedUniverses

abbrev Val := AczelV.{3}

/-- This finite domain has exactly four elements; no level is truncated. -/
def sortVal (n : Fin 4) : Val :=
  match n.val with
  | 0 => sort0
  | 1 => sort1
  | 2 => sort2
  | _ + 3 => sort3

def IsPropSet (S : Val) : Prop := S ∈v sort0

theorem sort0_equiv_propU : sort0 ≈v (propU : Val) :=
  equiv_trans
    (liftV_equiv_iff.mpr
      (equiv_trans (liftV_equiv_iff.mpr liftV_propU) liftV_propU))
    liftV_propU

theorem isPropSet_iff {S : Val} : IsPropSet S ↔ S ∈v propU :=
  mem_congr_right sort0_equiv_propU

theorem isPropSet_congr {S T : Val} (h : S ≈v T) : IsPropSet S ↔ IsPropSet T :=
  mem_congr_left h

theorem propSet_isPropSet (P : Prop) : IsPropSet (propSet P) :=
  isPropSet_iff.mpr (propSet_mem_propU P)

theorem proof_value_equiv_empty {S v : Val} (hS : IsPropSet S) (hv : v ∈v S) :
    v ≈v empty :=
  AczelModelBoundary.member_of_propU_is_proof_irrelevant (isPropSet_iff.mp hS) hv

theorem erase_proof {S v : Val} (hS : IsPropSet S) (hv : v ∈v S) : empty ∈v S :=
  (mem_congr_left (proof_value_equiv_empty hS hv)).mp hv

theorem proof_values_equiv {S v w : Val} (hS : IsPropSet S)
    (hv : v ∈v S) (hw : w ∈v S) : v ≈v w :=
  equiv_trans (proof_value_equiv_empty hS hv) (equiv_symm (proof_value_equiv_empty hS hw))

theorem propPiSet_isPropSet (A : Val) (B : Val → Val) : IsPropSet (propPiSet A B) :=
  isPropSet_iff.mpr (propPiSet_mem_propU A B)

theorem erased_app_mem {A f x : Val} {B : Val → Val}
    (hB : ∀ a, a ∈v A → IsPropSet (B a))
    (hf : f ∈v propPiSet A B) (hx : x ∈v A) : empty ∈v B x :=
  propPiSet_app (fun a ha => isPropSet_iff.mp (hB a ha)) hf hx

/-- Conversion of value membership is unconditional. A syntax interpretation
must separately establish that its evaluation relation respects this change. -/
theorem value_type_conversion {S T v : Val} (h : S ≈v T) : v ∈v S ↔ v ∈v T :=
  mem_congr_right h

universe u

/-- Predicative Pi closure, including a family chosen only in the ambient
carrier. Defining this proposition does not establish it for `typeU`. -/
def PiClosed (U : AczelV.{u}) : Prop :=
  ∀ (A : AczelV.{u}) (B : AczelV.{u} → AczelV.{u}),
    A ∈v U → FamilyExt A B → (∀ x, x ∈v A → B x ∈v U) → piSet A B ∈v U

/-- The closure theorem actually provided by lifting: the lower family `B`
and its agreement with `C` are data/premises of this theorem. -/
theorem pi_mem_typeU_of_representation
    {A : AczelV.{u}} {A' : AczelV.{u + 1}}
    {B : AczelV.{u} → AczelV.{u}}
    {C : AczelV.{u + 1} → AczelV.{u + 1}}
    (hA : liftV A ≈v A') (extB : FamilyExt A B) (extC : FamilyExt A' C)
    (agree : ∀ a, a ∈v A → liftV (B a) ≈v C (liftV a)) :
    piSet A' C ∈v typeU := by
  have extC' : FamilyExt (liftV A) C := fun x y hx hy he =>
    extC x y ((mem_congr_right hA).mp hx) ((mem_congr_right hA).mp hy) he
  have he := equiv_trans (liftV_piSet extB extC' agree)
    (piSet_congr extC' extC hA (fun x _ => equiv_refl (C x)))
  exact (mem_congr_left he).mp (liftV_mem_typeU (piSet A B))

/-- A universe-valued function graph gives a total coherent relational family.
No output code is selected into a Lean function here. -/
theorem graph_relFamily {A U f : AczelV.{u}}
    (hf : f ∈v piSet A (fun _ => U)) : RelFamily A U (AppRel f) := by
  have hext : FamilyExt A (fun _ => U) := fun _ _ _ _ _ => equiv_refl U
  have h := (mem_piSet_iff hext).mp hf
  constructor
  · intro x hx
    obtain ⟨y, hy⟩ := h.total x hx
    exact ⟨y, (h.app_typed hext hy).2, hy⟩
  · intro x B C he hr
    exact (app_congr (equiv_refl f) (equiv_refl x) he).mp hr
  · intro x x' B C _ _ he hB hC
    exact h.unique x' B C ((app_congr (equiv_refl f) he (equiv_refl B)).mp hB) hC

def decodedFamily (U f : AczelV.{u}) : AczelV.{u} → AczelV.{u} :=
  collectFiber U (AppRel f)

theorem decoded_family_ext {A U f : AczelV.{u}}
    (hf : f ∈v piSet A (fun _ => U)) : FamilyExt A (decodedFamily U f) :=
  collectFiber_familyExt (graph_relFamily hf)

theorem decoded_family_small {A U f x : AczelV.{u}}
    (hf : f ∈v piSet A (fun _ => U)) (hx : x ∈v A) : decodedFamily U f x ∈v U :=
  collectFiber_mem_universe (graph_relFamily hf) hx

/-- The exact missing use of Pi closure is explicit, rather than silently
deduced from pointwise smallness or from `collectFiber_familyExt`. -/
theorem decoded_product_small_of_piClosed {A U f : AczelV.{u}}
    (closed : PiClosed U) (hA : A ∈v U) (hf : f ∈v piSet A (fun _ => U)) :
    piSet A (decodedFamily U f) ∈v U :=
  closed A (decodedFamily U f) hA (decoded_family_ext hf)
    (fun _ hx => decoded_family_small hf hx)

theorem decoded_family_at_application {A U f x y : AczelV.{u}}
    (hf : f ∈v piSet A (fun _ => U)) (hxy : AppRel f x y) :
    decodedFamily U f x ≈v y := by
  have hext : FamilyExt A (fun _ => U) := fun _ _ _ _ _ => equiv_refl U
  have h := (mem_piSet_iff hext).mp hf
  exact collectFiber_equiv (h.app_typed hext hxy).2 hxy
    (fun B C he hr => (app_congr (equiv_refl f) (equiv_refl x) he).mp hr)
    (fun B C hB hC => h.unique x B C hB hC)

/-- Every extensional ambient family with values in U has a universe-valued
graph. This construction selects no lower-universe representatives. -/
theorem family_has_graph {A U : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (extB : FamilyExt A B) (hB : ∀ x, x ∈v A → B x ∈v U) :
    ∃ f, f ∈v piSet A (fun _ => U) ∧ ∀ x, x ∈v A → AppRel f x (B x) := by
  let r : GraphRel A (fun _ => U) := fun i j => B (A.child i) ≈v U.child j
  have hr : Admissible r := by
    constructor
    · intro i
      exact mem_iff.mp (hB _ (mem_child A i))
    · intro i k j l hik hij hkl
      exact equiv_trans (equiv_symm hij)
        (equiv_trans (extB _ _ (mem_child A i) (mem_child A k) hik) hkl)
  refine ⟨graphSet r, ⟨⟨r, hr⟩, equiv_refl _⟩, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iff.mp hx
  obtain ⟨j, hj⟩ := mem_iff.mp (hB _ (mem_child A i))
  exact app_graphSet_iff.mpr ⟨i, j, hj, hi,
    equiv_trans (extB _ _ hx (mem_child A i) hi) hj⟩

/-- Closure restricted to decoded graph families: the precise semantic demand
made by `∀ x : A, F x` in arbitrary valid assignments of A and F. -/
def DecodedPiClosed (U : AczelV.{u}) : Prop :=
  ∀ A f, A ∈v U → f ∈v piSet A (fun _ => U) → piSet A (decodedFamily U f) ∈v U

/-- The decoded-family obligation is equivalent to general Pi closure, so
passing through relational evaluation does not by itself remove this premise. -/
theorem piClosed_iff_decodedPiClosed (U : AczelV.{u}) : PiClosed U ↔ DecodedPiClosed U := by
  constructor
  · intro closed A f hA hf
    exact decoded_product_small_of_piClosed closed hA hf
  · intro closed A B hA extB hB
    obtain ⟨f, hf, hApp⟩ := family_has_graph extB hB
    have he : piSet A B ≈v piSet A (decodedFamily U f) :=
      piSet_congr extB (decoded_family_ext hf) (equiv_refl A)
        (fun x hx => equiv_symm (decoded_family_at_application hf (hApp x hx)))
    exact (mem_congr_left he).mpr (closed A f hA hf)

/-- The type `∀ A : Type₀, ∀ F : A → Type₀, ∀ x : A, F x` exercises precisely
the universe-valued family case. It belongs to the actual bounded syntax. -/
def dependentProduct : Term :=
  .piClean .type0
    (.piClean (.piClean (.var 0) .type0)
      (.piClean (.var 1) (.app (.var 1) (.var 0))))

theorem dependentProduct_checked :
    checkClosedTermBounded 2 8 VerifiedEnv.standard dependentProduct
      (.sort (.succ (.succ .zero))) .cleanS1 = true := rfl

theorem dependentProduct_typed :
    ∃ eff, HasTypeLe 2 VerifiedEnv.standard [] dependentProduct
      (.sort (.succ (.succ .zero))) eff := by
  obtain ⟨eff, h, _⟩ := checkClosedTermBounded_sound dependentProduct_checked
  exact ⟨eff, h⟩

/-- A universe assignment and constant denotations form the parameters of raw
evaluation. Admitting declarations additionally requires a proof that their
denotations inhabit their interpreted types and satisfy the computation rules. -/
structure Interpretation where
  sort : Level → Val → Prop
  const : ConstId → List Level → List TaintEffect → Val → Prop

/-- Products, lambdas and applications record the zero/positive branch of the
codomain sort. Every positive annotation selects the same data branch. The
original binder and effect annotations survive erasure. -/
inductive Marked where
  | sort (l : Level)
  | var (i : Nat)
  | const (id : ConstId) (ls : List Level) (es : List TaintEffect)
  | pi (n : Nat) (r : RoleSlot) (de le : TaintEffect) (a b : Marked)
  | lam (n : Nat) (r : RoleSlot) (de ce : TaintEffect) (a b : Marked)
  | app (n : Nat) (f a : Marked)
  | letIn (a v b : Marked)

namespace Marked

def erase : Marked → Term
  | .sort l => .sort l
  | .var i => .var i
  | .const c ls es => .const c ls es
  | .pi _ r d l a b => .pi r d l a.erase b.erase
  | .lam _ r d c a b => .lam r d c a.erase b.erase
  | .app _ f a => .app f.erase a.erase
  | .letIn a v b => .letIn a.erase v.erase b.erase

def rename (σ : Nat → Nat) : Marked → Marked
  | .sort l => .sort l
  | .var i => .var (σ i)
  | .const c ls es => .const c ls es
  | .pi n r d l a b => .pi n r d l (a.rename σ) (b.rename (Term.upRen σ))
  | .lam n r d c a b => .lam n r d c (a.rename σ) (b.rename (Term.upRen σ))
  | .app n f a => .app n (f.rename σ) (a.rename σ)
  | .letIn a v b => .letIn (a.rename σ) (v.rename σ) (b.rename (Term.upRen σ))

def under (σ : Nat → Marked) : Nat → Marked
  | 0 => .var 0
  | i + 1 => (σ i).rename Nat.succ

def bind (σ : Nat → Marked) : Marked → Marked
  | .sort l => .sort l
  | .var i => σ i
  | .const c ls es => .const c ls es
  | .pi n r d l a b => .pi n r d l (a.bind σ) (b.bind (under σ))
  | .lam n r d c a b => .lam n r d c (a.bind σ) (b.bind (under σ))
  | .app n f a => .app n (f.bind σ) (a.bind σ)
  | .letIn a v b => .letIn (a.bind σ) (v.bind σ) (b.bind (under σ))

private theorem cong₂ {α β γ : Type} (f : α → β → γ) {a a' b b'}
    (ha : a = a') (hb : b = b') : f a b = f a' b' := by cases ha; cases hb; rfl

private theorem cong₃ {α : Type} (f : α → α → α → α) {a a' b b' c c'}
    (ha : a = a') (hb : b = b') (hc : c = c') : f a b c = f a' b' c' := by
  cases ha; cases hb; cases hc; rfl

theorem erase_rename (e : Marked) (σ : Nat → Nat) :
    (e.rename σ).erase = e.erase.rename σ := by
  induction e generalizing σ with
  | sort | var | const => rfl
  | pi _ r d l _ _ ha hb => exact cong₂ (Term.pi r d l) (ha σ) (hb _)
  | lam _ r d c _ _ ha hb => exact cong₂ (Term.lam r d c) (ha σ) (hb _)
  | app _ _ _ hf ha => exact cong₂ Term.app (hf σ) (ha σ)
  | letIn _ _ _ ha hv hb => exact cong₃ Term.letIn (ha σ) (hv σ) (hb _)

theorem erase_bind (e : Marked) (σ : Nat → Marked) (τ : Nat → Term)
    (h : ∀ i, (σ i).erase = τ i) : (e.bind σ).erase = e.erase.bind τ := by
  have liftEq {s : Nat → Marked} {t : Nat → Term} (hs : ∀ i, (s i).erase = t i) :
      ∀ i, (under s i).erase = Term.upSub t i := by
    intro i
    cases i with
    | zero => rfl
    | succ i => exact (erase_rename _ _).trans (congrArg (Term.rename Nat.succ) (hs i))
  induction e generalizing σ τ with
  | sort | const => rfl
  | var i => exact h i
  | pi _ r d l _ _ ha hb => exact cong₂ (Term.pi r d l) (ha _ _ h) (hb _ _ (liftEq h))
  | lam _ r d c _ _ ha hb => exact cong₂ (Term.lam r d c) (ha _ _ h) (hb _ _ (liftEq h))
  | app _ _ _ hf ha => exact cong₂ Term.app (hf _ _ h) (ha _ _ h)
  | letIn _ _ _ ha hv hb => exact cong₃ Term.letIn (ha _ _ h) (hv _ _ h) (hb _ _ (liftEq h))

end Marked

abbrev ValueRel := Val → Prop
abbrev Assignment := Nat → ValueRel

def extend (ρ : Assignment) (x : Val) : Assignment
  | 0 => fun y => y ≈v x
  | i + 1 => ρ i

/-- A product reads one extensional family interpreting its codomain throughout
its domain. Relational fiber collection supplies such families for small fibers. -/
def piEval (n : Nat) (dom : ValueRel) (cod : Val → ValueRel) (v : Val) : Prop :=
  ∃ A B, dom A ∧ FamilyExt A B ∧ (∀ x, x ∈v A → cod x (B x)) ∧ v ≈v splitPiSet n A B

def lamEval (n : Nat) (dom : ValueRel) (body : Val → ValueRel) (v : Val) : Prop :=
  match n with
  | 0 => v ≈v empty
  | _ + 1 => ∃ A, dom A ∧ ∀ z, z ∈v v ↔
      ∃ x y, x ∈v A ∧ body x y ∧ z ≈v pair x y

def appEval (n : Nat) (fn arg : ValueRel) (v : Val) : Prop :=
  match n with
  | 0 => v ≈v empty
  | _ + 1 => ∃ f x, fn f ∧ arg x ∧ AppRel f x v

def letEval (arg : ValueRel) (body : Val → ValueRel) (v : Val) : Prop :=
  ∃ x, arg x ∧ body x v

def eval (M : Interpretation) (ρ : Assignment) : Marked → ValueRel
  | .sort l => M.sort l
  | .var i => ρ i
  | .const c ls es => M.const c ls es
  | .pi n _ _ _ a b => piEval n (eval M ρ a) (fun x => eval M (extend ρ x) b)
  | .lam n _ _ _ a b => lamEval n (eval M ρ a) (fun x => eval M (extend ρ x) b)
  | .app n f a => appEval n (eval M ρ f) (eval M ρ a)
  | .letIn _ arg b => letEval (eval M ρ arg) (fun x => eval M (extend ρ x) b)

private theorem piEval_congr {D D' : ValueRel} {C C' : Val → ValueRel}
    (hd : ∀ x, D x ↔ D' x) (hc : ∀ x y, C x y ↔ C' x y) (n v) :
    piEval n D C v ↔ piEval n D' C' v :=
  ⟨fun ⟨A,B,ha,he,hb,hv⟩ => ⟨A,B,(hd A).mp ha,he,fun x hx => (hc x _).mp (hb x hx),hv⟩,
   fun ⟨A,B,ha,he,hb,hv⟩ => ⟨A,B,(hd A).mpr ha,he,fun x hx => (hc x _).mpr (hb x hx),hv⟩⟩

private theorem lamEval_congr {D D' : ValueRel} {C C' : Val → ValueRel}
    (hd : ∀ x, D x ↔ D' x) (hc : ∀ x y, C x y ↔ C' x y) (n v) :
    lamEval n D C v ↔ lamEval n D' C' v := by
  cases n with
  | zero => exact Iff.rfl
  | succ n =>
    have edges (A z : Val) :
        (∃ x y, x ∈v A ∧ C x y ∧ z ≈v pair x y) ↔
        (∃ x y, x ∈v A ∧ C' x y ∧ z ≈v pair x y) :=
      ⟨fun ⟨x,y,hx,hy,hz⟩ => ⟨x,y,hx,(hc x y).mp hy,hz⟩,
       fun ⟨x,y,hx,hy,hz⟩ => ⟨x,y,hx,(hc x y).mpr hy,hz⟩⟩
    exact ⟨fun ⟨A,ha,hv⟩ => ⟨A,(hd A).mp ha,fun z => (hv z).trans (edges A z)⟩,
      fun ⟨A,ha,hv⟩ => ⟨A,(hd A).mpr ha,fun z => (hv z).trans (edges A z).symm⟩⟩

private theorem appEval_congr {F F' A A' : ValueRel} (hf : ∀ x, F x ↔ F' x)
    (ha : ∀ x, A x ↔ A' x) (n v) : appEval n F A v ↔ appEval n F' A' v := by
  cases n with
  | zero => exact Iff.rfl
  | succ n => exact ⟨fun ⟨f,x,h,g,k⟩ => ⟨f,x,(hf f).mp h,(ha x).mp g,k⟩,
      fun ⟨f,x,h,g,k⟩ => ⟨f,x,(hf f).mpr h,(ha x).mpr g,k⟩⟩

private theorem letEval_congr {A A' : ValueRel} {C C' : Val → ValueRel}
    (ha : ∀ x, A x ↔ A' x) (hc : ∀ x y, C x y ↔ C' x y) (v) :
    letEval A C v ↔ letEval A' C' v :=
  ⟨fun ⟨x,h,k⟩ => ⟨x,(ha x).mp h,(hc x v).mp k⟩,
   fun ⟨x,h,k⟩ => ⟨x,(ha x).mpr h,(hc x v).mpr k⟩⟩

theorem eval_rename (M : Interpretation) (e : Marked) (σ : Nat → Nat)
    (ρ τ : Assignment) (h : ∀ i v, τ (σ i) v ↔ ρ i v) (v : Val) :
    eval M τ (e.rename σ) v ↔ eval M ρ e v := by
  have under {r : Nat → Nat} {s t : Assignment} (he : ∀ i y, t (r i) y ↔ s i y) (x : Val) :
      ∀ i y, extend t x (Term.upRen r i) y ↔ extend s x i y := by
    intro i y
    cases i with
    | zero => exact Iff.rfl
    | succ i => exact he i y
  induction e generalizing σ ρ τ v with
  | sort | const => exact Iff.rfl
  | var i => exact h i v
  | pi n _ _ _ a b ha hb =>
    exact piEval_congr (ha _ _ _ h) (fun x => hb _ _ _ (under h x)) n v
  | lam n _ _ _ a b ha hb =>
    exact lamEval_congr (ha _ _ _ h) (fun x => hb _ _ _ (under h x)) n v
  | app n f a hf ha => exact appEval_congr (hf _ _ _ h) (ha _ _ _ h) n v
  | letIn _ a b _ ha hb =>
    exact letEval_congr (ha _ _ _ h) (fun x => hb _ _ _ (under h x)) v

theorem eval_bind (M : Interpretation) (e : Marked) (σ : Nat → Marked)
    (ρ τ : Assignment) (h : ∀ i v, eval M τ (σ i) v ↔ ρ i v) (v : Val) :
    eval M τ (e.bind σ) v ↔ eval M ρ e v := by
  have under {s : Nat → Marked} {r t : Assignment} (he : ∀ i y, eval M t (s i) y ↔ r i y)
      (x : Val) : ∀ i y, eval M (extend t x) (Marked.under s i) y ↔ extend r x i y := by
    intro i y
    cases i with
    | zero => exact Iff.rfl
    | succ i => exact (eval_rename M (s i) Nat.succ t (extend t x)
        (fun _ _ => Iff.rfl) y).trans (he i y)
  induction e generalizing σ ρ τ v with
  | sort | const => exact Iff.rfl
  | var i => exact h i v
  | pi n _ _ _ a b ha hb =>
    exact piEval_congr (ha _ _ _ h) (fun x => hb _ _ _ (under h x)) n v
  | lam n _ _ _ a b ha hb =>
    exact lamEval_congr (ha _ _ _ h) (fun x => hb _ _ _ (under h x)) n v
  | app n f a hf ha => exact appEval_congr (hf _ _ _ h) (ha _ _ _ h) n v
  | letIn _ a b _ ha hb =>
    exact letEval_congr (ha _ _ _ h) (fun x => hb _ _ _ (under h x)) v

def Marked.single (arg : Marked) : Nat → Marked
  | 0 => arg
  | i + 1 => .var i

theorem erase_substTop (body arg : Marked) :
    (body.bind (Marked.single arg)).erase = body.erase.substTop arg.erase := by
  apply Marked.erase_bind
  intro i
  cases i <;> rfl

theorem eval_substTop (M : Interpretation) (body arg : Marked) (ρ : Assignment)
    (x : Val) (hx : ∀ y, eval M ρ arg y ↔ y ≈v x) (v : Val) :
    eval M ρ (body.bind (Marked.single arg)) v ↔ eval M (extend ρ x) body v := by
  apply eval_bind
  intro i y
  cases i with
  | zero => exact hx y
  | succ i => exact Iff.rfl

/-- A relation denotes one value up to set equivalence. -/
def Denotes (R : ValueRel) (v : Val) : Prop := ∀ w, R w ↔ w ≈v v

def SemValid (M : Interpretation) (ρ : Assignment) (e : Marked) (T : Val) : Prop :=
  ∃ v, Denotes (eval M ρ e) v ∧ v ∈v T

theorem denotes_unique {R : ValueRel} {v w : Val}
    (hv : Denotes R v) (hw : Denotes R w) : v ≈v w :=
  (hw v).mp ((hv v).mpr (equiv_refl _))

theorem semValid_conv {M ρ e S T} (h : SemValid M ρ e S) (he : S ≈v T) :
    SemValid M ρ e T := by
  obtain ⟨v, hv, hm⟩ := h
  exact ⟨v, hv, cast_is_identity he hm⟩

theorem semValid_proofIrrel {M ρ e e' S} (hs : IsPropSet S)
    (h : SemValid M ρ e S) (h' : SemValid M ρ e' S) {v w}
    (hv : eval M ρ e v) (hw : eval M ρ e' w) : v ≈v w := by
  obtain ⟨a,ha,hA⟩ := h
  obtain ⟨b,hb,hB⟩ := h'
  exact equiv_trans ((ha _).mp hv) (equiv_trans (proof_values_equiv hs hA hB)
    (equiv_symm ((hb _).mp hw)))

theorem denotes_pi {D : ValueRel} {C : Val → ValueRel} {A : Val} {B : Val → Val}
    (hd : Denotes D A) (hb : FamilyExt A B) (hc : ∀ x, x ∈v A → Denotes (C x) (B x))
    (n : Nat) : Denotes (piEval n D C) (splitPiSet n A B) := by
  intro v
  constructor
  · intro ⟨A',B',ha',hb',hc',hv⟩
    have ha := (hd A').mp ha'
    exact equiv_trans hv (splitPiSet_congr hb' hb ha (fun x hx =>
      (hc x ((mem_congr_right ha).mp hx) _).mp (hc' x hx)))
  · intro hv
    exact ⟨A,B,(hd A).mpr (equiv_refl _),hb,
      fun x hx => (hc x hx _).mpr (equiv_refl _),hv⟩

/-- A graph for a supplied meta-level function. The index is the original
domain index, so constructing graphs of identities and constants needs no choice. -/
def mapGraph (A : Val) (F : Val → Val) : Val :=
  .mk A.Index (fun i => pair (A.child i) (F (A.child i)))

theorem mapGraph_edges {A : Val} {F : Val → Val} (he : FamilyExt A F) (z : Val) :
    z ∈v mapGraph A F ↔ ∃ x, x ∈v A ∧ z ≈v pair x (F x) := by
  constructor
  · intro ⟨i, hi⟩
    exact ⟨A.child i, mem_child A i, hi⟩
  · intro ⟨x,hx,hp⟩
    obtain ⟨i,hi⟩ := mem_iff.mp hx
    exact ⟨i,equiv_trans hp (pair_equiv_iff.mpr ⟨hi,he _ _ hx (mem_child A i) hi⟩)⟩

theorem mapGraph_app {A x y : Val} {F : Val → Val} (he : FamilyExt A F) :
    AppRel (mapGraph A F) x y ↔ x ∈v A ∧ y ≈v F x := by
  constructor
  · intro ha
    obtain ⟨a,hm,hp⟩ := (mapGraph_edges he _).mp ha
    obtain ⟨hx,hy⟩ := pair_equiv_iff.mp hp
    have mx := (mem_congr_left hx).mpr hm
    exact ⟨mx,equiv_trans hy (he a x hm mx (equiv_symm hx))⟩
  · intro ⟨hx,hy⟩
    exact (mapGraph_edges he _).mpr ⟨x,hx,pair_equiv_iff.mpr ⟨equiv_refl _,hy⟩⟩

theorem mapGraph_congr {A A' : Val} {F G : Val → Val} (ha : A ≈v A')
    (hf : FamilyExt A F) (hg : FamilyExt A' G) (h : ∀ x, x ∈v A → F x ≈v G x) :
    mapGraph A F ≈v mapGraph A' G := by
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,he⟩ := (mapGraph_edges hf _).mp hz
    exact (mapGraph_edges hg _).mpr ⟨x,(mem_congr_right ha).mp hx,
      equiv_trans he (pair_equiv_iff.mpr ⟨equiv_refl _, h x hx⟩)⟩
  · intro hz
    obtain ⟨x,hx,he⟩ := (mapGraph_edges hg _).mp hz
    have hm := (mem_congr_right ha).mpr hx
    exact (mapGraph_edges hf _).mpr ⟨x,hm,
      equiv_trans he (pair_equiv_iff.mpr ⟨equiv_refl _, equiv_symm (h x hm)⟩)⟩

theorem mapGraph_mem {A : Val} {B F : Val → Val} (hb : FamilyExt A B) (hf : FamilyExt A F)
    (ht : ∀ x, x ∈v A → F x ∈v B x) : mapGraph A F ∈v piSet A B := by
  apply (mem_piSet_iff hb).mpr
  constructor
  · intro z hz
    obtain ⟨x,hx,hp⟩ := (mapGraph_edges hf _).mp hz
    exact ⟨x,F x,hx,ht _ hx,hp⟩
  · intro x hx
    exact ⟨F x,(mapGraph_app hf).mpr ⟨hx,equiv_refl _⟩⟩
  · intro x y z hy hz
    exact equiv_trans ((mapGraph_app hf).mp hy).2 (equiv_symm ((mapGraph_app hf).mp hz).2)

theorem denotes_lam {D : ValueRel} {C : Val → ValueRel} {A : Val} {F : Val → Val}
    (hd : Denotes D A) (he : FamilyExt A F) (hc : ∀ x, x ∈v A → Denotes (C x) (F x))
    (n : Nat) : Denotes (lamEval (n+1) D C) (mapGraph A F) := by
  intro v
  constructor
  · intro ⟨a, ha, hv⟩
    have haa := (hd _).mp ha
    apply ext.mp
    intro z
    constructor
    · intro hz
      obtain ⟨x,y,hx,hy,hp⟩ := (hv z).mp hz
      have hx' := (mem_congr_right haa).mp hx
      exact (mapGraph_edges he _).mpr ⟨x,hx',equiv_trans hp
        (pair_equiv_iff.mpr ⟨equiv_refl _,(hc x hx' _).mp hy⟩)⟩
    · intro hz
      obtain ⟨x,hx,hp⟩ := (mapGraph_edges he _).mp hz
      exact (hv z).mpr ⟨x,F x,(mem_congr_right haa).mpr hx,(hc x hx _).mpr (equiv_refl _),hp⟩
  · intro hv
    refine ⟨A,(hd A).mpr (equiv_refl _),?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨x,hx,hp⟩ := (mapGraph_edges he _).mp ((mem_congr_right hv).mp hz)
      exact ⟨x,F x,hx,(hc x hx _).mpr (equiv_refl _),hp⟩
    · intro ⟨x,y,hx,hy,hp⟩
      exact (mem_congr_right hv).mpr ((mapGraph_edges he _).mpr ⟨x,hx,equiv_trans hp
        (pair_equiv_iff.mpr ⟨equiv_refl _,(hc x hx _).mp hy⟩)⟩)

theorem denotes_app {F X : ValueRel} {f x y A : Val} {B : Val → Val}
    (hf : Denotes F f) (hx : Denotes X x) (hb : FamilyExt A B) (ht : f ∈v piSet A B)
    (hr : AppRel f x y) (n : Nat) : Denotes (appEval (n+1) F X) y := by
  intro v
  constructor
  · intro ⟨g,z,hg,hz,ha⟩
    exact app_unique hb ht ((app_congr ((hf _).mp hg) ((hx _).mp hz) (equiv_refl _)).mp ha) hr
  · intro he
    exact ⟨f,x,(hf _).mpr (equiv_refl _),(hx _).mpr (equiv_refl _),
      (app_congr (equiv_refl _) (equiv_refl _) (equiv_symm he)).mp hr⟩

/-- The environment condition is pointwise, including relations assigned to
unused or out-of-range variables. -/
theorem eval_env_congr (M : Interpretation) (e : Marked) (ρ τ : Assignment)
    (h : ∀ i v, ρ i v ↔ τ i v) (v : Val) : eval M ρ e v ↔ eval M τ e v := by
  have under {s t : Assignment} (he : ∀ i y, s i y ↔ t i y) (x : Val) :
      ∀ i y, extend s x i y ↔ extend t x i y := by
    intro i y
    cases i with
    | zero => exact Iff.rfl
    | succ i => exact he i y
  induction e generalizing ρ τ v with
  | sort | const => exact Iff.rfl
  | var i => exact h i v
  | pi n _ _ _ a b ha hb => exact piEval_congr (ha _ _ h) (fun x => hb _ _ (under h x)) n v
  | lam n _ _ _ a b ha hb => exact lamEval_congr (ha _ _ h) (fun x => hb _ _ (under h x)) n v
  | app n f a hf ha => exact appEval_congr (hf _ _ h) (ha _ _ h) n v
  | letIn _ a b _ ha hb => exact letEval_congr (ha _ _ h) (fun x => hb _ _ (under h x)) v

theorem eval_under_equiv (M : Interpretation) (e : Marked) (ρ : Assignment)
    {x y : Val} (he : x ≈v y) (v : Val) :
    eval M (extend ρ x) e v ↔ eval M (extend ρ y) e v := by
  apply eval_env_congr
  intro i w
  cases i with
  | zero => exact ⟨fun h => equiv_trans h he,fun h => equiv_trans h (equiv_symm he)⟩
  | succ i => exact Iff.rfl

theorem eval_zeta (M : Interpretation) (a arg body : Marked) (ρ : Assignment)
    {x : Val} (hx : Denotes (eval M ρ arg) x) (v : Val) :
    eval M ρ (.letIn a arg body) v ↔ eval M ρ (body.bind (Marked.single arg)) v := by
  apply Iff.trans _ (eval_substTop M body arg ρ x hx v).symm
  exact ⟨fun ⟨y,hy,hb⟩ => (eval_under_equiv M body ρ ((hx y).mp hy) v).mp hb,
    fun hb => ⟨x,(hx x).mpr (equiv_refl _),hb⟩⟩

theorem mapGraph_cross {A A' : Val} {F G : Val → Val} (ha : A ≈v A')
    (h : ∀ x y, x ≈v y → F x ≈v G y) : mapGraph A F ≈v mapGraph A' G :=
  mapGraph_congr ha
    (fun x y _ _ he => equiv_trans (h x y he) (equiv_symm (h y y (equiv_refl y))))
    (fun x y _ _ he => equiv_trans (equiv_symm (h x x (equiv_refl x))) (h x y he))
    (fun x _ => h x x (equiv_refl x))

theorem piSet_cross {A A' : Val} {F G : Val → Val} (ha : A ≈v A')
    (h : ∀ x y, x ≈v y → F x ≈v G y) : piSet A F ≈v piSet A' G :=
  piSet_congr
    (fun x y _ _ he => equiv_trans (h x y he) (equiv_symm (h y y (equiv_refl y))))
    (fun x y _ _ he => equiv_trans (equiv_symm (h x x (equiv_refl x))) (h x y he))
    ha (fun x _ => h x x (equiv_refl x))

theorem eqSet_cross {A B a a' b b' : Val} (ha : a ≈v a') (hb : b ≈v b') :
    eqSet A a b ≈v eqSet B a' b' :=
  propSet_equiv_iff.mpr ⟨fun h => equiv_trans (equiv_symm ha) (equiv_trans h hb),
    fun h => equiv_trans ha (equiv_trans h (equiv_symm hb))⟩

def unionSet (s : Val) : Val :=
  .mk ((i : s.Index) × (s.child i).Index) (fun p => (s.child p.1).child p.2)

theorem mem_unionSet {s z : Val} : z ∈v unionSet s ↔ ∃ y, y ∈v s ∧ z ∈v y := by
  constructor
  · intro ⟨⟨i,j⟩,he⟩
    exact ⟨_,mem_child s i,mem_iff.mpr ⟨j,he⟩⟩
  · intro ⟨y,hy,hz⟩
    obtain ⟨i,hi⟩ := mem_iff.mp hy
    obtain ⟨j,hj⟩ := mem_iff.mp ((mem_congr_right hi).mp hz)
    exact ⟨⟨i,j⟩,hj⟩

/-- Kuratowski coding bounds all candidate outputs by the double union of the
graph. Fiber collection there gives a total operation on raw sets. -/
def readGraph (f x : Val) : Val := collectFiber (unionSet (unionSet f)) (AppRel f) x

theorem readGraph_mem {f x z : Val} : z ∈v readGraph f x ↔ ∃ y, AppRel f x y ∧ z ∈v y := by
  constructor
  · intro hz
    obtain ⟨i,hi,hm⟩ := mem_collectFiber_iff.mp hz
    exact ⟨_,hi,hm⟩
  · intro ⟨y,hr,hz⟩
    have hy : y ∈v unionSet (unionSet f) := mem_unionSet.mpr ⟨upair x y,
      mem_unionSet.mpr ⟨pair x y,hr,mem_upair_iff.mpr (.inr (equiv_refl _))⟩,
      mem_upair_iff.mpr (.inr (equiv_refl _))⟩
    obtain ⟨i,hi⟩ := mem_iff.mp hy
    exact mem_collectFiber_iff.mpr ⟨i,(app_congr (equiv_refl f) (equiv_refl x) hi).mp hr,
      (mem_congr_right hi).mp hz⟩

theorem readGraph_congr {f g x y : Val} (hf : f ≈v g) (hx : x ≈v y) :
    readGraph f x ≈v readGraph g y := by
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨v,h,hm⟩ := readGraph_mem.mp hz
    exact readGraph_mem.mpr ⟨v,(app_congr hf hx (equiv_refl v)).mp h,hm⟩
  · intro hz
    obtain ⟨v,h,hm⟩ := readGraph_mem.mp hz
    exact readGraph_mem.mpr ⟨v,(app_congr hf hx (equiv_refl v)).mpr h,hm⟩

theorem readGraph_map {A x : Val} {F : Val → Val} (he : FamilyExt A F) (hx : x ∈v A) :
    readGraph (mapGraph A F) x ≈v F x := by
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨y,hy,hm⟩ := readGraph_mem.mp hz
    exact (mem_congr_right ((mapGraph_app he).mp hy).2).mp hm
  · intro hz
    exact readGraph_mem.mpr ⟨F x,(mapGraph_app he).mpr ⟨hx,equiv_refl _⟩,hz⟩

theorem denotes_app_map {D X : ValueRel} {A x : Val} {F : Val → Val}
    (hd : Denotes D (mapGraph A F)) (ha : Denotes X x) (he : FamilyExt A F) (hx : x ∈v A)
    (n : Nat) : Denotes (appEval (n+1) D X) (F x) := by
  intro y
  constructor
  · intro ⟨g,z,hg,hz,hr⟩
    exact ((mapGraph_app he).mp
      ((app_congr ((hd _).mp hg) ((ha _).mp hz) (equiv_refl _)).mp hr)).2
  · intro hy
    exact ⟨_,_,(hd _).mpr (equiv_refl _),(ha _).mpr (equiv_refl _),(mapGraph_app he).mpr ⟨hx,hy⟩⟩

/-- Constant-family products need only two lower representatives. The
existentials for the domain and codomain can both be eliminated into Prop. -/
def ArrowClosed (U : AczelV.{u}) : Prop :=
  ∀ A B, A ∈v U → B ∈v U → piSet A (fun _ => B) ∈v U

private theorem lift_arrow_agrees {a b : AczelV.{u}} {A B : AczelV.{u+1}}
    (ha : liftV a ≈v A) (hb : liftV b ≈v B) :
    liftV (piSet a (fun _ => b)) ≈v piSet A (fun _ => B) := by
  have h := liftV_piSet (A := a) (B := fun _ => b) (C := fun _ => liftV b)
    (fun _ _ _ _ _ => equiv_refl _) (fun _ _ _ _ _ => equiv_refl _)
    (fun _ _ => equiv_refl _)
  exact equiv_trans h (piSet_congr (fun _ _ _ _ _ => equiv_refl _)
    (fun _ _ _ _ _ => equiv_refl _) ha (fun _ _ => hb))

theorem arrowClosed_typeU : ArrowClosed (typeU : AczelV.{u+1}) := by
  intro A B hA hB
  obtain ⟨a,ha⟩ := mem_typeU_iff.mp hA
  obtain ⟨b,hb⟩ := mem_typeU_iff.mp hB
  exact (mem_congr_left (lift_arrow_agrees (equiv_symm ha) (equiv_symm hb))).mp
    (liftV_mem_typeU _)

theorem arrowClosed_liftV {U : AczelV.{u}} (closed : ArrowClosed U) : ArrowClosed (liftV U) := by
  intro A B hA hB
  obtain ⟨a,ha,he⟩ := mem_liftV_iff.mp hA
  obtain ⟨b,hb,hf⟩ := mem_liftV_iff.mp hB
  exact (mem_congr_left (lift_arrow_agrees (equiv_symm he) (equiv_symm hf))).mp
    (liftV_mem_iff.mpr (closed a b ha hb))

theorem arrowClosed_sort1 : ArrowClosed sort1 := arrowClosed_liftV (arrowClosed_liftV arrowClosed_typeU)

/-- A lower-level subset can be indexed by the children of a lower-level
cover, using the ambient membership test only as a proposition. -/
def subsetCode (a : AczelV.{u}) (X : AczelV.{u+1}) : AczelV.{u} :=
  .mk {i : a.Index // liftV (a.child i) ∈v X} (fun i => a.child i.val)

theorem lift_subsetCode {a : AczelV.{u}} {X : AczelV.{u+1}}
    (cover : ∀ z, z ∈v X → z ∈v liftV a) : liftV (subsetCode a X) ≈v X := by
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨⟨i,hi⟩,he⟩ := mem_liftV_children_iff.mp hz
    exact (mem_congr_left he).mpr hi
  · intro hz
    obtain ⟨i,hi⟩ := mem_liftV_children_iff.mp (cover z hz)
    exact mem_liftV_children_iff.mpr ⟨⟨i,(mem_congr_left hi).mp hz⟩,hi⟩

def SubsetClosed (U : AczelV.{u}) : Prop :=
  ∀ A X, A ∈v U → (∀ z, z ∈v X → z ∈v A) → X ∈v U

theorem subsetClosed_typeU : SubsetClosed (typeU : AczelV.{u+1}) := by
  intro A X ha cover
  obtain ⟨a,he⟩ := mem_typeU_iff.mp ha
  exact mem_typeU_iff.mpr ⟨subsetCode a X,equiv_symm (lift_subsetCode
    (fun z hz => (mem_congr_right he).mp (cover z hz)))⟩

theorem subsetClosed_liftV {U : AczelV.{u}} (closed : SubsetClosed U) : SubsetClosed (liftV U) := by
  intro A X ha cover
  obtain ⟨a,hm,he⟩ := mem_liftV_iff.mp ha
  have hc : ∀ z, z ∈v X → z ∈v liftV a := fun z hz => (mem_congr_right he).mp (cover z hz)
  have low : subsetCode a X ∈v U := by
    apply closed a _ hm
    intro z hz
    obtain ⟨⟨i,_⟩,hi⟩ := hz
    exact mem_iff.mpr ⟨i,hi⟩
  exact mem_liftV_iff.mpr ⟨_,low,equiv_symm (lift_subsetCode hc)⟩

theorem pi_small_of_cover {U A W : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (arrows : ArrowClosed U) (subsets : SubsetClosed U) (ha : A ∈v U) (hw : W ∈v U)
    (he : FamilyExt A B) (cover : ∀ x, x ∈v A → ∀ y, y ∈v B x → y ∈v W) :
    piSet A B ∈v U := by
  apply subsets (piSet A (fun _ => W)) _ (arrows _ _ ha hw)
  intro f hf
  have h := (mem_piSet_iff he).mp hf
  apply (mem_piSet_iff (fun _ _ _ _ _ => equiv_refl W)).mpr
  refine ⟨?_,h.total,h.unique⟩
  intro z hz
  obtain ⟨x,y,hx,hy,hp⟩ := h.edges z hz
  exact ⟨x,y,hx,cover x hx y hy,hp⟩

theorem typeU_transitive {a X : AczelV.{u+1}} (h : a ∈v X) (hX : X ∈v typeU) :
    a ∈v typeU := by
  obtain ⟨s,hs⟩ := mem_typeU_iff.mp hX
  obtain ⟨v,_,hv⟩ := mem_liftV_iff.mp ((mem_congr_right hs).mp h)
  exact mem_typeU_iff.mpr ⟨v,hv⟩

theorem lift_transitive {U : AczelV.{u}} (trans : ∀ x X, x ∈v X → X ∈v U → x ∈v U)
    {y Y : AczelV.{u+1}} (hy : y ∈v Y) (hY : Y ∈v liftV U) : y ∈v liftV U := by
  obtain ⟨X,hX,hE⟩ := mem_liftV_iff.mp hY
  obtain ⟨x,hx,he⟩ := mem_liftV_iff.mp ((mem_congr_right hE).mp hy)
  exact mem_liftV_iff.mpr ⟨x,trans x X hx hX,he⟩

/-- For a top-level domain and fibers in Sort 2, Sort 2 itself covers every
fiber. This mixed universe case therefore needs no PiClosed hypotheses. -/
theorem top_pi_of_sort2_fibers {A : Val} {B : Val → Val} (ha : A ∈v sort3)
    (he : FamilyExt A B) (hb : ∀ x, x ∈v A → B x ∈v sort2) : piSet A B ∈v sort3 :=
  pi_small_of_cover arrowClosed_typeU subsetClosed_typeU ha sort2_mem_sort3 he
    (fun x hx _ hy => lift_transitive (fun _ _ h hm => typeU_transitive h hm) hy (hb x hx))

namespace Cast

open VerifiedEnv.UniverseTransport

private def arrowSet (A B : Val) : Val := piSet A (fun _ => B)
private def eqValue : Val := mapGraph sort2 (fun A =>
  mapGraph A (fun a => mapGraph A (fun b => eqSet A a b)))

private def motiveDomain (A : Val) : Val := piSet A (fun a => piSet A (fun b =>
  arrowSet (eqSet A a b) sort1))
private def minorDomain (A m : Val) : Val := piSet A (fun a =>
  readGraph (readGraph (readGraph m a) a) empty)

/-- The data-valued equality recursor at levels (2,1) returns the minor at the
left endpoint. The equality proof restricts the domain of the innermost graph. -/
private def recResult (A minor : Val) : Val := mapGraph A (fun a =>
  mapGraph A (fun b => mapGraph (eqSet A a b) (fun _ => readGraph minor a)))
private def recAtMotive (A m : Val) : Val := mapGraph (minorDomain A m) (recResult A)
private def recAt (A : Val) : Val := mapGraph (motiveDomain A) (recAtMotive A)
private def recValue : Val := mapGraph sort2 recAt

/-- Interpretation of the two constant instances actually read by the cast.
Its sort relation uses the bounded universe chain. -/
def fragment : Interpretation where
  sort l := SortDenotation (l.eval (fun _ => 0))
  const c ls es v :=
    (c = 17 ∧ ls = [two] ∧ es = [] ∧ v ≈v eqValue) ∨
    (c = 19 ∧ ls = [two,one] ∧ es = [] ∧ v ≈v recValue)

private abbrev app := Marked.app 1
private abbrev ml (A t : Marked) := Marked.lam 1 .any .cleanS1 .cleanS1 A t
private abbrev mp (A t : Marked) := Marked.pi 1 .any .cleanS1 .cleanS1 A t
private abbrev U := Marked.sort one
private abbrev eqAtM (a b : Marked) := app (app (app (.const 17 [two] []) U) a) b
private def motiveM := ml U (ml U (.lam 1 .domain .cleanS1 .cleanS1
  (eqAtM (.var 1) (.var 0)) (mp (.var 2) (.var 2))))
private def minorM := ml U (ml (.var 0) (.var 0))
def term := app (app (app (.const 19 [two,one] []) U) motiveM) minorM
def ty := mp U (mp U (.pi 1 .elim .cleanS1 .cleanS1 (eqAtM (.var 1) (.var 0))
  (app (app (app motiveM (.var 2)) (.var 1)) (.var 0))))

theorem term_erases : term.erase = castTerm := rfl
theorem ty_erases : ty.erase = castTy := rfl

private theorem sortDen (ρ : Assignment) : Denotes (eval fragment ρ U) sort1 := by
  intro v
  constructor
  · intro h
    rcases h with ⟨hn,_⟩ | ⟨_,he⟩ | ⟨hn,_⟩ | ⟨hn,_⟩
    · exact False.elim ((of_decide_eq_false rfl : ¬ (1 : Nat) = 0) hn)
    · exact he
    · exact False.elim ((of_decide_eq_false rfl : ¬ (1 : Nat) = 2) hn)
    · exact False.elim ((of_decide_eq_false rfl : ¬ (1 : Nat) = 3) hn)
  · intro he
    exact .inr (.inl ⟨rfl,he⟩)

private theorem eqDen (ρ : Assignment) : Denotes (eval fragment ρ (.const 17 [two] [])) eqValue := by
  intro v
  exact ⟨fun h => h.elim (fun p => p.2.2.2) (fun p => False.elim ((of_decide_eq_false rfl : ¬ (17 : Nat) = 19) p.1)),
    fun he => .inl ⟨rfl,rfl,rfl,he⟩⟩

private theorem recDen (ρ : Assignment) :
    Denotes (eval fragment ρ (.const 19 [two,one] [])) recValue := by
  intro v
  exact ⟨fun h => h.elim (fun p => False.elim ((of_decide_eq_false rfl : ¬ (19 : Nat) = 17) p.1)) (fun p => p.2.2.2),
    fun he => .inr ⟨rfl,rfl,rfl,he⟩⟩

private def motiveV : Val := mapGraph sort1 (fun A => mapGraph sort1 (fun B =>
  mapGraph (eqSet sort1 A B) (fun _ => arrowSet A B)))
private def minorV : Val := mapGraph sort1 (fun A => mapGraph A id)

local macro "respect" : tactic => `(tactic|
  repeat' first | assumption | exact equiv_refl _
                | apply mapGraph_cross | apply piSet_cross
                | apply eqSet_cross | apply readGraph_congr | intro)

private theorem eqAt_den {ρ : Assignment} {a b : Marked} {A B : Val}
    (ha : Denotes (eval fragment ρ a) A) (hb : Denotes (eval fragment ρ b) B)
    (hA : A ∈v sort1) (hB : B ∈v sort1) :
    Denotes (eval fragment ρ (eqAtM a b)) (eqSet sort1 A B) := by
  apply denotes_app_map (A := sort1) (F := fun b => eqSet sort1 A b) _ hb _ hB
  · apply denotes_app_map (A := sort1) (F := fun a => mapGraph sort1 (fun b => eqSet sort1 a b)) _ ha _ hA
    · apply denotes_app_map (A := sort2) (F := fun A => mapGraph A (fun a => mapGraph A (fun b => eqSet A a b))) _ (sortDen ρ) _ sort1_mem_sort2
      · exact eqDen ρ
      · intro x y _ _ h; respect
    · intro x y _ _ h; respect
  · intro x y _ _ h; respect

private theorem motive_den (ρ : Assignment) : Denotes (eval fragment ρ motiveM) motiveV := by
  apply denotes_lam (sortDen ρ)
  · intro x y _ _ h; respect
  · intro A hA
    apply denotes_lam (sortDen _)
    · intro x y _ _ h; respect
    · intro B hB
      apply denotes_lam (eqAt_den (fun _ => Iff.rfl) (fun _ => Iff.rfl) hA hB)
      · intro x y _ _ h; exact equiv_refl _
      · intro p _
        apply denotes_pi (fun _ => Iff.rfl) (fun _ _ _ _ _ => equiv_refl _) (fun _ _ _ => Iff.rfl)

private theorem minor_den (ρ : Assignment) : Denotes (eval fragment ρ minorM) minorV := by
  apply denotes_lam (sortDen ρ)
  · intro x y _ _ h; respect
  · intro A _
    apply denotes_lam (fun _ => Iff.rfl) (fun _ _ _ _ h => h)
    intro x _ v
    exact Iff.rfl

private theorem motive_mem : motiveV ∈v motiveDomain sort1 := by
  apply mapGraph_mem
  · intro x y _ _ h; respect
  · intro x y _ _ h; respect
  · intro A hA
    apply mapGraph_mem
    · intro x y _ _ h; respect
    · intro x y _ _ h; respect
    · intro B hB
      apply mapGraph_mem
      · intro x y _ _ h; respect
      · intro x y _ _ h; respect
      · intro _ _
        exact arrowClosed_sort1 A B hA hB

private theorem motive_read {A B p : Val} (hA : A ∈v sort1) (hB : B ∈v sort1)
    (hp : p ∈v eqSet sort1 A B) :
    readGraph (readGraph (readGraph motiveV A) B) p ≈v arrowSet A B := by
  have h₁ : readGraph motiveV A ≈v mapGraph sort1 (fun b =>
      mapGraph (eqSet sort1 A b) (fun _ => arrowSet A b)) := by
    apply readGraph_map _ hA
    intro x y _ _ h; respect
  have h₂ : readGraph (readGraph motiveV A) B ≈v
      mapGraph (eqSet sort1 A B) (fun _ => arrowSet A B) := by
    apply equiv_trans (readGraph_congr h₁ (equiv_refl B))
    apply readGraph_map _ hB
    intro x y _ _ h; respect
  exact equiv_trans (readGraph_congr h₂ (equiv_refl p))
    (readGraph_map (fun _ _ _ _ _ => equiv_refl _) hp)

private theorem minor_mem : minorV ∈v minorDomain sort1 motiveV := by
  apply mapGraph_mem
  · intro x y _ _ h; respect
  · intro x y _ _ h; respect
  · intro A hA
    apply (mem_congr_right (motive_read hA hA (eqSet_refl sort1 A))).mpr
    apply mapGraph_mem (fun _ _ _ _ _ => equiv_refl _) (fun _ _ _ _ h => h)
    exact fun _ hx => hx

def value : Val := recResult sort1 minorV
def typeValue : Val := piSet sort1 (fun A => piSet sort1 (fun B =>
  piSet (eqSet sort1 A B) (fun _ => arrowSet A B)))

theorem term_denotes (ρ : Assignment) :
    Denotes (eval fragment ρ term) value := by
  apply denotes_app_map (A := minorDomain sort1 motiveV) (F := recResult sort1)
    _ (minor_den ρ) _ minor_mem
  · apply denotes_app_map (A := motiveDomain sort1) (F := recAtMotive sort1)
      _ (motive_den ρ) _ motive_mem
    · apply denotes_app_map (A := sort2) (F := recAt) (recDen ρ) (sortDen ρ) _ sort1_mem_sort2
      intro x y _ _ h; respect
    · intro x y _ _ h; respect
  · intro x y _ _ h; respect

private theorem motive_app_den {ρ : Assignment} {a b p : Marked} {A B P : Val}
    (ha : Denotes (eval fragment ρ a) A) (hb : Denotes (eval fragment ρ b) B)
    (hp : Denotes (eval fragment ρ p) P) (hA : A ∈v sort1) (hB : B ∈v sort1)
    (hP : P ∈v eqSet sort1 A B) :
    Denotes (eval fragment ρ (app (app (app motiveM a) b) p)) (arrowSet A B) := by
  apply denotes_app_map (A := eqSet sort1 A B) (F := fun _ => arrowSet A B) _ hp _ hP
  · apply denotes_app_map (A := sort1) (F := fun b => mapGraph (eqSet sort1 A b) (fun _ => arrowSet A b))
      _ hb _ hB
    · apply denotes_app_map (A := sort1)
        (F := fun a => mapGraph sort1 (fun b => mapGraph (eqSet sort1 a b) (fun _ => arrowSet a b)))
        (motive_den ρ) ha _ hA
      intro x y _ _ h; respect
    · intro x y _ _ h; respect
  · intro x y _ _ h; respect

theorem type_denotes (ρ : Assignment) : Denotes (eval fragment ρ ty) typeValue := by
  apply denotes_pi (sortDen ρ)
  · intro x y _ _ h; respect
  · intro A hA
    apply denotes_pi (sortDen _)
    · intro x y _ _ h; respect
    · intro B hB
      apply denotes_pi (eqAt_den (fun _ => Iff.rfl) (fun _ => Iff.rfl) hA hB)
        (fun _ _ _ _ _ => equiv_refl _)
      intro p hp
      exact motive_app_den (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) hA hB hp

theorem value_mem : value ∈v typeValue := by
  unfold value recResult typeValue
  apply mapGraph_mem
  · intro x y _ _ h; respect
  · intro x y _ _ h; respect
  · intro A hA
    apply mapGraph_mem
    · intro x y _ _ h; respect
    · intro x y _ _ h; respect
    · intro B _
      apply mapGraph_mem
      · intro x y _ _ h; respect
      · intro x y _ _ h; respect
      · intro p hp
        have he := (mem_propSet_iff.mp hp).2
        have hm : readGraph minorV A ≈v mapGraph A id := by
          apply readGraph_map _ hA
          intro x y _ _ h; respect
        apply (mem_congr_left hm).mpr
        apply mapGraph_mem (fun _ _ _ _ _ => equiv_refl _) (fun _ _ _ _ h => h)
        exact fun _ hx => cast_is_identity he hx

/-- Denotation and type membership for the exact closed Eq.rec cast. This
specializes the evaluator to its two constant instances. -/
theorem castTerm_aczel_sound (ρ : Assignment) :
    term.erase = castTerm ∧ ty.erase = castTy ∧
    Denotes (eval fragment ρ term) value ∧ Denotes (eval fragment ρ ty) typeValue ∧
    value ∈v typeValue :=
  ⟨term_erases,ty_erases,term_denotes ρ,type_denotes ρ,value_mem⟩

theorem cast_application_identity {A B p x : Val} (ha : A ∈v sort1) (hb : B ∈v sort1)
    (hp : p ∈v eqSet sort1 A B) (hx : x ∈v A) :
    readGraph (readGraph (readGraph (readGraph value A) B) p) x ≈v x ∧ x ∈v B := by
  have h₁ : readGraph value A ≈v mapGraph sort1 (fun b =>
      mapGraph (eqSet sort1 A b) (fun _ => readGraph minorV A)) := by
    unfold value recResult
    apply readGraph_map _ ha
    intro x y _ _ h; respect
  have h₂ : readGraph (readGraph value A) B ≈v
      mapGraph (eqSet sort1 A B) (fun _ => readGraph minorV A) := by
    apply equiv_trans (readGraph_congr h₁ (equiv_refl _))
    apply readGraph_map _ hb
    intro x y _ _ h; respect
  have h₃ := equiv_trans (readGraph_congr h₂ (equiv_refl _))
    (readGraph_map (fun _ _ _ _ _ => equiv_refl _) hp)
  have h₄ : readGraph minorV A ≈v mapGraph A id := by
    apply readGraph_map _ ha
    intro x y _ _ h; respect
  exact ⟨equiv_trans (readGraph_congr (equiv_trans h₃ h₄) (equiv_refl x))
    (readGraph_map (fun _ _ _ _ h => h) hx), cast_is_identity (mem_propSet_iff.mp hp).2 hx⟩

end Cast

/- This open judgment tests the quantifiers of soundness over assignments.
The context declares A : Sort 3 and F : A → Sort 3. Both local types pass the
bounded judgment's context scan. Forming Sort 3 as a term would require a
separate, higher bound. -/
namespace TopProduct

open BoundedExamples

def ctx : Ctx := [⟨.piClean (.var 0) (.sort three),.cleanS1,none⟩,
  ⟨.sort three,.cleanS1,none⟩]
def term : Marked := .pi 3 .any .cleanS1 .cleanS1 (.var 1) (.app 3 (.var 1) (.var 0))

theorem typed : HasTypeLe 2 VerifiedEnv.standard ctx term.erase
    (.sort (.imax three three)) .cleanS1 :=
  ((BoundedChecker.infer 2 5 VerifiedEnv.standard ctx term.erase).get (by rfl)).typed

def assignment (A f : Val) := extend (extend (fun _ _ => False) A) f

theorem denotes (M : Interpretation) (A U f : Val) (hf : f ∈v piSet A (fun _ => U)) :
    Denotes (eval M (assignment A f) term) (piSet A (decodedFamily U f)) := by
  apply denotes_pi (fun _ => Iff.rfl) (decoded_family_ext hf)
  intro x hx
  have he : FamilyExt A (fun _ => U) := fun _ _ _ _ _ => equiv_refl U
  obtain ⟨y,hy,_⟩ := app_exists he hf hx
  have hd := decoded_family_at_application hf hy
  apply denotes_app (f := f) (x := x) (fun _ => Iff.rfl) (fun _ => Iff.rfl) he hf
  exact (app_congr (equiv_refl f) (equiv_refl x) (equiv_symm hd)).mp hy

/-- Validity for this one marked product and all of the displayed assignments
is exactly Pi closure. No context well-formedness property is inferred here. -/
theorem validity_iff_piClosed (M : Interpretation) (U : Val) :
    (∀ A f, A ∈v U → f ∈v piSet A (fun _ => U) →
      SemValid M (assignment A f) term U) ↔ PiClosed U := by
  constructor
  · intro valid
    apply (piClosed_iff_decodedPiClosed U).mpr
    intro A f ha hf
    obtain ⟨v,hv,hm⟩ := valid A f ha hf
    exact (mem_congr_left (denotes_unique hv (denotes M A U f hf))).mp hm
  · intro closed A f ha hf
    exact ⟨_,denotes M A U f hf,decoded_product_small_of_piClosed closed ha hf⟩

theorem lower_sorts_valid (M : Interpretation) (hPi1 : PiClosed sort1) (hPi2 : PiClosed sort2) :
    (∀ A f, A ∈v sort1 → f ∈v piSet A (fun _ => sort1) →
      SemValid M (assignment A f) term sort1) ∧
    (∀ A f, A ∈v sort2 → f ∈v piSet A (fun _ => sort2) →
      SemValid M (assignment A f) term sort2) :=
  ⟨(validity_iff_piClosed M sort1).mpr hPi1,(validity_iff_piClosed M sort2).mpr hPi2⟩

end TopProduct

/-- Atomic sorts, constants, and variable assignments respect equivalence of
their output. This suffices for saturation of evaluation of every marked term. -/
def Saturated (R : ValueRel) := ∀ x y, x ≈v y → R x → R y

theorem eval_saturated (M : Interpretation) (hs : ∀ l, Saturated (M.sort l))
    (hc : ∀ c ls es, Saturated (M.const c ls es)) (e : Marked) (ρ : Assignment)
    (hρ : ∀ i, Saturated (ρ i)) : Saturated (eval M ρ e) := by
  have extSat {r : Assignment} (h : ∀ i, Saturated (r i)) (a : Val) :
      ∀ i, Saturated (extend r a i) := by
    intro i
    cases i with
    | zero => exact fun _ _ he hx => equiv_trans (equiv_symm he) hx
    | succ i => exact h i
  induction e generalizing ρ with
  | sort l => exact hs l
  | const c ls es => exact hc c ls es
  | var i => exact hρ i
  | pi n _ _ _ a b _ _ =>
    intro x y he ⟨A,B,ha,hb,ht,hx⟩
    exact ⟨A,B,ha,hb,ht,equiv_trans (equiv_symm he) hx⟩
  | lam n _ _ _ a b _ _ =>
    cases n with
    | zero => exact fun _ _ he hx => equiv_trans (equiv_symm he) hx
    | succ n =>
      intro x y he ⟨A,ha,hg⟩
      exact ⟨A,ha,fun z => (mem_congr_right he).symm.trans (hg z)⟩
  | app n f a _ _ =>
    cases n with
    | zero => exact fun _ _ he hx => equiv_trans (equiv_symm he) hx
    | succ n =>
      intro x y he ⟨f,a,hf,ha,hr⟩
      exact ⟨f,a,hf,ha,(app_congr (equiv_refl _) (equiv_refl _) he).mp hr⟩
  | letIn a arg b _ _ ih =>
    intro x y he ⟨v,hv,hb⟩
    exact ⟨v,hv,ih (extend ρ v) (extSat hρ v) _ _ he hb⟩

theorem eval_beta_data (M : Interpretation) (ρ : Assignment) (dom arg body : Marked)
    (n : Nat) (r de ce) {A x : Val}
    (hd : Denotes (eval M ρ dom) A) (ha : Denotes (eval M ρ arg) x) (hx : x ∈v A)
    (sat : Saturated (eval M (extend ρ x) body))
    (graph : ∃ f, eval M ρ (.lam (n+1) r de ce dom body) f) (v : Val) :
    eval M ρ (.app (n+1) (.lam (n+1) r de ce dom body) arg) v ↔
      eval M ρ (body.bind (Marked.single arg)) v := by
  apply Iff.trans _ (eval_substTop M body arg ρ x ha v).symm
  constructor
  · intro ⟨_,z,⟨_,_,hg⟩,hz,hr⟩
    obtain ⟨w,y,_,hy,hp⟩ := (hg _).mp hr
    have he := pair_equiv_iff.mp hp
    have hw := equiv_trans (equiv_symm he.1) ((ha z).mp hz)
    exact sat _ _ (equiv_symm he.2) ((eval_under_equiv M body ρ hw y).mp hy)
  · intro hb
    obtain ⟨f,D,hD,hg⟩ := graph
    exact ⟨f,x,⟨D,hD,hg⟩,(ha x).mpr (equiv_refl _),(hg _).mpr
      ⟨x,v,(mem_congr_right ((hd _).mp hD)).mpr hx,hb,equiv_refl _⟩⟩

theorem eval_beta_prop (M : Interpretation) (ρ : Assignment) (dom arg body : Marked)
    (r de ce) {x : Val} (ha : Denotes (eval M ρ arg) x)
    (bodyProof : Denotes (eval M (extend ρ x) body) empty) (v : Val) :
    eval M ρ (.app 0 (.lam 0 r de ce dom body) arg) v ↔
      eval M ρ (body.bind (Marked.single arg)) v :=
  (bodyProof v).symm.trans (eval_substTop M body arg ρ x ha v).symm

/-- Eta for data functions, using all three functional-graph properties.
Every member of the original value must be a typed edge. -/
theorem eval_eta_data (M : Interpretation) (ρ : Assignment) (dom fn : Marked)
    (n : Nat) (r de ce) {A f : Val} {B : Val → Val}
    (hd : Denotes (eval M ρ dom) A) (hf : Denotes (eval M ρ fn) f)
    (he : FamilyExt A B) (ht : f ∈v piSet A B) :
    Denotes (eval M ρ (.lam (n+1) r de ce dom
      (.app (n+1) (fn.rename Nat.succ) (.var 0)))) f := by
  have graph := (mem_piSet_iff he).mp ht
  have atArg (x y : Val) :
      eval M (extend ρ x) (.app (n+1) (fn.rename Nat.succ) (.var 0)) y ↔ AppRel f x y := by
    have weak := eval_rename M fn Nat.succ ρ (extend ρ x) (fun _ _ => Iff.rfl)
    constructor
    · intro ⟨g,z,hg,hz,hr⟩
      exact (app_congr ((hf g).mp ((weak g).mp hg)) hz (equiv_refl _)).mp hr
    · intro hr
      exact ⟨f,x,(weak f).mpr ((hf f).mpr (equiv_refl _)),equiv_refl _,hr⟩
  have edges (z : Val) : z ∈v f ↔
      ∃ x y, x ∈v A ∧ eval M (extend ρ x) (.app (n+1) (fn.rename Nat.succ) (.var 0)) y ∧
        z ≈v pair x y := by
    constructor
    · intro hz
      obtain ⟨x,y,hx,_,hp⟩ := graph.edges z hz
      exact ⟨x,y,hx,(atArg x y).mpr ((mem_congr_left hp).mp hz),hp⟩
    · intro ⟨x,y,_,hy,hp⟩
      exact (mem_congr_left hp).mpr ((atArg x y).mp hy)
  intro v
  constructor
  · intro ⟨a,ha,hg⟩
    have haa := (hd _).mp ha
    apply ext.mp
    intro z
    constructor
    · intro hz
      obtain ⟨x,y,hx,hy,hp⟩ := (hg z).mp hz
      exact (edges z).mpr ⟨x,y,(mem_congr_right haa).mp hx,hy,hp⟩
    · intro hz
      obtain ⟨x,y,hx,hy,hp⟩ := (edges z).mp hz
      exact (hg z).mpr ⟨x,y,(mem_congr_right haa).mpr hx,hy,hp⟩
  · intro hv
    exact ⟨A,(hd A).mpr (equiv_refl _),fun z => (mem_congr_right hv).trans (edges z)⟩

/-- Tower data are explicit premises in the metatheory. The closure field has
the same predicative meaning as the bounded universe obligations. -/
structure UniverseTower.{w} where
  U : Nat → AczelV.{w}
  prop : U 0 ≈v propU
  successor : ∀ n, U n ∈v U (n+1)
  cumulative : ∀ i j, i ≤ j → ∀ x, x ∈v U i → x ∈v U j
  piClosed : ∀ n, PiClosed (U (n+1))
  unitSmall : unitSet ∈v U 1
  boolSmall : boolSet ∈v U 1
  natSmall : natSet ∈v U 1

namespace UniverseTower

theorem sort_rule (W : UniverseTower) (ν : Nat → Nat) (l : Level) :
    W.U (l.eval ν) ∈v W.U ((Level.succ l).eval ν) := W.successor _

theorem sort_conversion (W : UniverseTower) (ν : Nat → Nat) {l k : Level}
    (h : levelEq l k = true) : W.U (l.eval ν) ≈v W.U (k.eval ν) := by
  rw [(levelEq_iff _ _).mp h ν]
  exact equiv_refl _

theorem pi_formation (W : UniverseTower.{u}) (ν : Nat → Nat) (l k : Level)
    {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (ha : A ∈v W.U (l.eval ν)) (he : FamilyExt A B)
    (hb : ∀ x, x ∈v A → B x ∈v W.U (k.eval ν)) :
    splitPiSet (k.eval ν) A B ∈v W.U ((Level.imax l k).eval ν) := by
  change splitPiSet (k.eval ν) A B ∈v W.U
    (match k.eval ν with | 0 => 0 | n+1 => Nat.max (l.eval ν) (n+1))
  generalize hk : k.eval ν = m at hb ⊢
  cases m with
  | zero => exact (mem_congr_right W.prop).mpr (propPiSet_mem_propU A B)
  | succ n =>
    let m := Nat.max (l.eval ν) (n+1)
    have hl : l.eval ν ≤ m := by
      change l.eval ν ≤ if l.eval ν ≤ n+1 then n+1 else l.eval ν
      split
      · assumption
      · exact Nat.le_refl _
    have hr : n+1 ≤ m := by
      change n+1 ≤ if l.eval ν ≤ n+1 then n+1 else l.eval ν
      split
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (Nat.lt_of_not_ge ‹¬ l.eval ν ≤ n+1›)
    have closed : PiClosed (W.U m) := by
      cases hm : m with
      | zero => exact False.elim (Nat.not_succ_le_zero n (hm ▸ hr))
      | succ t => exact W.piClosed t
    exact closed A B (W.cumulative _ _ hl _ ha) he
      (fun x hx => W.cumulative _ _ hr _ (hb x hx))

end UniverseTower

def emptyAssignment : Assignment := fun _ _ => False

/-- An inhabited closed semantic judgment includes elaborations of both actual
syntax trees, their denotations, and elementhood in the interpreted type. -/
def ClosedRealizes (M : Interpretation) (e T : Term) : Prop :=
  ∃ (m t : Marked) (v S : Val), m.erase = e ∧ t.erase = T ∧
    Denotes (eval M emptyAssignment m) v ∧ Denotes (eval M emptyAssignment t) S ∧ v ∈v S

theorem cast_realizes : ClosedRealizes Cast.fragment VerifiedEnv.UniverseTransport.castTerm
    VerifiedEnv.UniverseTransport.castTy :=
  ⟨Cast.term,Cast.ty,Cast.value,Cast.typeValue,Cast.castTerm_aczel_sound emptyAssignment⟩

theorem cast_bounded_instance :
    HasTypeLe 2 VerifiedEnv.standard [] VerifiedEnv.UniverseTransport.castTerm
      VerifiedEnv.UniverseTransport.castTy .cleanS1 ∧
    ClosedRealizes Cast.fragment VerifiedEnv.UniverseTransport.castTerm VerifiedEnv.UniverseTransport.castTy :=
  ⟨BoundedUniverseTransport.castTerm_typed_le,cast_realizes⟩

private theorem erase_const_inversion {m : Marked} {id ls es}
    (h : m.erase = .const id ls es) : m = .const id ls es := by
  cases m <;> cases h
  rfl

theorem empty_has_no_realizer {M : Interpretation}
    (emptyMeaning : Denotes (M.const 0 [] []) emptySet) (e : Term) :
    ¬ ClosedRealizes M e (.const 0 [] []) := by
  intro ⟨_,t,v,S,_,ht,_,hS,hv⟩
  cases erase_const_inversion ht
  exact propSet_false_empty v ((mem_congr_right (denotes_unique hS emptyMeaning)).mp hv)

/-- The remaining semantic implication needed by the closed consistency
argument is visible in the signature. -/
theorem consistency_of_closed_realization {M : Interpretation} {env : Env} {bound : Nat}
    (emptyMeaning : Denotes (M.const 0 [] []) emptySet)
    (realize : ∀ e eff, HasTypeLe bound env [] e (.const 0 [] []) eff →
      ClosedRealizes M e (.const 0 [] [])) :
    ¬ ∃ e eff, HasTypeLe bound env [] e (.const 0 [] []) eff :=
  fun ⟨e,eff,h⟩ => empty_has_no_realizer emptyMeaning e (realize e eff h)

/-- Syntactic consistency implies rejection at every fuel and allowed effect. -/
theorem checker_rejects_of_consistency {bound : Nat} {env : Env} {T : Term}
    (consistent : ¬ ∃ e eff, HasTypeLe bound env [] e T eff)
    (fuel : Nat) (term : Term) (eff : TaintEffect) :
    checkClosedTermBounded bound fuel env term T eff = false := by
  cases hh : checkClosedTermBounded bound fuel env term T eff with
  | false => rfl
  | true =>
    obtain ⟨ef,h,_⟩ := checkClosedTermBounded_sound hh
    exact False.elim (consistent ⟨term,ef,h⟩)

end AczelConsistency
end DaoliUCIC
