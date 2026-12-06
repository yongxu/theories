import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import Becoming.FinitePrefixFirewall

/-!
# Relational Expressibility Limits (`MetamathematicalMinimalBasis.RelationalExpressibilityLimits`)

Row `MMB1`, Stage 4 (`0`-axiom `[]`, strictly `Init`-only + `Becoming.Kernel.Modal`,
`Becoming.Kernel.Diagonal`, `Becoming.FinitePrefixFirewall`; zero `propext`, zero `Classical.choice`,
zero `Quot.sound`, zero `Mathlib`).

Establishes three foundational expressibility boundaries for bare relational signatures and fixed
syntaxes:

1. **Automorphism-Invariance Non-Definability
   (`automorphism_invariant_pred_cannot_separate_orbit`,
   `uncoupled_quantity_unreadable_from_relations`):**
   For any carrier `α`, relational signature `R : α → α → Prop`, and automorphism `σ : RelAuto R`,
   every automorphism-invariant predicate and every automorphism-invariant reading agrees on `x`
   and `σ.toFun x`. Routing orbit agreement through `Becoming.Kernel.Modal.Closed` and
   `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier` refutes every invariant sound
   and complete separator on any split orbit pair. Instantiated on the symmetric two-site
   relational world `(Bool, twoSiteRel)` with uncoupled hidden counts `(1, 2)`, proving no
   relation-preserving reading recovers uncoupled amounts (generalizing
   `Becoming.World.standing_not_read` to arbitrary relation-preserving bijections).

2. **Fixed-Syntax Diagonal Undefinability
   (`lawvere_diagonal_no_surjective_truth_pred`, `fixed_relational_syntax_undefinability`):**
   Pure `0`-axiom Lawvere/Tarski diagonal theorem proving no fixed syntax encoding
   `code : Code → (Code → Prop)` can define every predicate on `Code`, its diagonal negation
   `fun c => ¬ code c c`, or a Tarski truth predicate with internal diagonal negation without
   contradiction; joined to `Becoming.Kernel.Diagonal.Unfolds` to prove that iterative gap-adjoining
   extensions never close, produce pairwise non-equivalent diagonal gaps, and never return to an
   earlier expressive scope, constructively inhabited by `propUnfolding_unfolds`.

3. **Finite Relational Fragment Expressibility
   (`finite_rel_fragment_pairing_and_bounded_comprehension`,
   `symmetric_two_node_cannot_interpret_ordered_pair`):**
   Constructively characterizes finite relational graphs with an explicit asymmetric anchor that
   faithfully interpret ordered pairing and bounded comprehension:
   - Positive realization (`anchorGraph n` for every `n : Nat`): an explicit finite relational
     graph whose unique self-loop `anchor` is fixed by every automorphism and enables first-order
     `RelFormula` definitions separating `(a, b)` from `(b, a)` and realizing every bounded
     comprehension subset `p : Fin n → Bool`.
   - Sharp symmetric contrast (`symmetric_two_node_cannot_interpret_ordered_pair`): inhabited proof
     that the symmetric 2-node graph `(Bool, twoSiteRel)` without a distinguishing anchor admits the
     swap automorphism `twoSiteSwap` and cannot separate `(false, true)` from `(true, false)` by any
     2-variable `RelFormula`, invariant binary predicate, or invariant pair encoding.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace MetamathematicalMinimalBasis.RelationalExpressibilityLimits

open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall

universe u v w

/-! ## 1. Automorphism-Invariance Non-Definability -/

/-- Relation-preserving bijection between `(α, R₁)` and `(β, R₂)`. -/
structure RelIso {α : Type u} {β : Type v} (R₁ : α → α → Prop) (R₂ : β → β → Prop) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_rel : ∀ x y, R₂ (toFun x) (toFun y) ↔ R₁ x y

/-- Automorphism of a relational signature `R : α → α → Prop`: a relation-preserving bijection
from `(α, R)` to itself. -/
structure RelAuto {α : Type u} (R : α → α → Prop) where
  toFun : α → α
  invFun : α → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_rel : ∀ x y, R (toFun x) (toFun y) ↔ R x y

/-- View a relational automorphism as a self-isomorphism. -/
def RelAuto.toIso {α : Type u} {R : α → α → Prop} (σ : RelAuto R) : RelIso R R where
  toFun := σ.toFun
  invFun := σ.invFun
  left_inv := σ.left_inv
  right_inv := σ.right_inv
  map_rel := σ.map_rel

/-- Inverse automorphism of `σ : RelAuto R`. -/
def RelAuto.symm {α : Type u} {R : α → α → Prop} (σ : RelAuto R) : RelAuto R where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv
  map_rel x y :=
    have h := σ.map_rel (σ.invFun x) (σ.invFun y)
    have hxy : R (σ.toFun (σ.invFun x)) (σ.toFun (σ.invFun y)) ↔ R x y :=
      ⟨fun h1 => Eq.subst (motive := fun z => R z y) (σ.right_inv x)
         (Eq.subst (motive := fun z => R (σ.toFun (σ.invFun x)) z) (σ.right_inv y) h1),
       fun h1 => Eq.subst (motive := fun z => R z (σ.toFun (σ.invFun y))) (σ.right_inv x).symm
         (Eq.subst (motive := fun z => R x z) (σ.right_inv y).symm h1)⟩
    ⟨fun hInv => hxy.mp (h.mpr hInv), fun hRel => h.mp (hxy.mpr hRel)⟩

/-- Orbit equivalence relation induced by `RelAuto R`: `y` is an automorphic image of `x`. -/
def OrbitAgree {α : Type u} (R : α → α → Prop) (x y : α) : Prop :=
  ∃ σ : RelAuto R, σ.toFun x = y

/-- A predicate `P : α → Prop` is automorphism-invariant under `R` when every automorphism
preserves and reflects `P`. -/
def AutoInvariantPred {α : Type u} (R : α → α → Prop) (P : α → Prop) : Prop :=
  ∀ (σ : RelAuto R) (x : α), P x ↔ P (σ.toFun x)

/-- A reading `q : α → Q` is automorphism-invariant under `R` when it assigns equal outputs along
every automorphism orbit. -/
def AutoInvariantReading {α : Type u} {Q : Type v} (R : α → α → Prop) (q : α → Q) : Prop :=
  ∀ (σ : RelAuto R) (x : α), q (σ.toFun x) = q x

/-- A bare-relation reading `Ψ : (α : Type) → (α → α → Prop) → α → V` respects arbitrary
relation-preserving bijections across relational structures. -/
def RelIsoRespects {V : Type v} (Ψ : (α : Type) → (α → α → Prop) → α → V) : Prop :=
  ∀ {α β : Type} (R₁ : α → α → Prop) (R₂ : β → β → Prop) (e : RelIso R₁ R₂) (x : α),
    Ψ β R₂ (e.toFun x) = Ψ α R₁ x

/-- Equivalence between `AutoInvariantPred R P` and modal closure `Closed (OrbitAgree R) P`. -/
theorem closed_orbitAgree_iff_autoInvariantPred {α : Type u} {R : α → α → Prop} {P : α → Prop} :
    Closed (OrbitAgree R) P ↔ AutoInvariantPred R P :=
  ⟨fun hClosed σ x =>
     ⟨fun hx => hClosed x hx (σ.toFun x) ⟨σ, rfl⟩,
      fun hσ => hClosed (σ.toFun x) hσ x ⟨σ.symm, Eq.trans rfl (σ.left_inv x)⟩⟩,
   fun hInv x hx _ ⟨σ, hy⟩ =>
     Eq.subst (motive := P) hy ((hInv σ x).mp hx)⟩

/-- Any `RelIso`-respecting bare-relation reading is invariant under every `RelAuto R`. -/
theorem relIso_respects_autoInvariant {V : Type v}
    (Ψ : (α : Type) → (α → α → Prop) → α → V) (hIso : RelIsoRespects Ψ)
    {α : Type} (R : α → α → Prop) :
    AutoInvariantReading R (Ψ α R) :=
  fun σ x => hIso R R σ.toIso x

/-- Named witness bundling orbit agreement, modal closure impossibility, and decoder failure for
automorphism-invariant predicates and readings on `(α, R)`. -/
structure OrbitInseparability {α : Type u} (R : α → α → Prop) (σ : RelAuto R) (x : α)
    (P : α → Prop) : Prop where
  pred_agrees_on_orbit : AutoInvariantPred R P → (P x ↔ P (σ.toFun x))
  closed_agrees_on_orbit : Closed (OrbitAgree R) P → (P x ↔ P (σ.toFun x))
  reading_agrees_on_orbit : ∀ {Q : Type v} (q : α → Q),
    AutoInvariantReading R q → q (σ.toFun x) = q x
  orbit_split_refutes_closed_cert :
    P x → ¬ P (σ.toFun x) → ∀ cert : α → Prop, Closed (OrbitAgree R) cert →
      ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u))

/-- **Automorphism-Invariance Non-Definability (`automorphism_invariant_pred_cannot_separate_orbit`):**
For any carrier `α`, relational signature `R : α → α → Prop`, automorphism `σ : RelAuto R`, and
predicate `P : α → Prop`, every automorphism-invariant predicate and reading agrees on `x` and
`σ.toFun x`, and any split `P x ∧ ¬ P (σ.toFun x)` refutes every `OrbitAgree R`-closed exact
certificate via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem automorphism_invariant_pred_cannot_separate_orbit {α : Type u} {R : α → α → Prop}
    (σ : RelAuto R) (x : α) (P : α → Prop) :
    OrbitInseparability R σ x P where
  pred_agrees_on_orbit hInv := hInv σ x
  closed_agrees_on_orbit hClosed := closed_orbitAgree_iff_autoInvariantPred.mp hClosed σ x
  reading_agrees_on_orbit _ hRead := hRead σ x
  orbit_split_refutes_closed_cert hYes hNo cert hClosed :=
    (agree_refutes_exact_classifier (Agree := OrbitAgree R) (TailProp := P)
      ⟨σ, rfl⟩ hYes hNo cert hClosed).2.2

/-- No judge reading only an automorphism-invariant summary `q : α → Q` can recover a target
quantity `val : α → V` that takes non-alike values at `x` and `σ.toFun x`, routed through
`Becoming.Kernel.Modal.merged_reads_alike`. -/
theorem autoInvariant_summary_cannot_decode_orbit_split {α : Type u} {Q : Type v} {W : Type w}
    {V : Type} {R : α → α → Prop} {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → same a b)
    (σ : RelAuto R) (x : α) (q : α → Q) (val : α → V)
    (hInv : AutoInvariantReading R q) (hApart : ¬ same (val x) (val (σ.toFun x))) :
    ¬ ∃ judge : Q → W, ∀ u, reads (judge (q u)) (val u) :=
  fun ⟨_, hJudge⟩ =>
    hApart (merged_reads_alike hOne (hInv σ x).symm (hJudge x) (hJudge (σ.toFun x)))

/-- Symmetric two-site relational graph on `Bool`: an edge joins the two distinct sites `false`
and `true`, with no self-loops and no unary distinguishing mark. -/
def twoSiteRel (a b : Bool) : Prop := a ≠ b

/-- Relation preservation helper for `Bool.not` on `twoSiteRel`. -/
theorem twoSiteRel_not_iff : ∀ a b : Bool, twoSiteRel (!a) (!b) ↔ twoSiteRel a b
  | false, false => ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
  | false, true => ⟨(fun _ e => nomatch e), (fun _ e => nomatch e)⟩
  | true, false => ⟨(fun _ e => nomatch e), (fun _ e => nomatch e)⟩
  | true, true => ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩

/-- Swap automorphism `Bool.not` on `(Bool, twoSiteRel)`. -/
def twoSiteSwap : RelAuto twoSiteRel where
  toFun := Bool.not
  invFun := Bool.not
  left_inv
    | false => rfl
    | true => rfl
  right_inv
    | false => rfl
    | true => rfl
  map_rel := twoSiteRel_not_iff

/-- Unequal hidden counts `(1, 2)` attached to the two sites (`false ↦ 1`, `true ↦ 2`), uncoupled
from `twoSiteRel`. -/
def twoSiteHiddenCount : Bool → Nat
  | false => 1
  | true => 2

/-- Swapped hidden counts `(2, 1)` on the isomorphic two-site world. -/
def twoSiteHiddenCountSwapped : Bool → Nat
  | false => 2
  | true => 1

/-- General orbit-split impossibility for any `RelIso`-respecting bare-relation reading. -/
theorem relIso_reading_cannot_recover_orbit_split
    {α : Type} {R : α → α → Prop} (σ : RelAuto R) (x : α)
    (val : α → Nat) (hDiff : val x ≠ val (σ.toFun x))
    (Ψ : (β : Type) → (β → β → Prop) → β → Nat)
    (hIso : RelIsoRespects Ψ) :
    Ψ α R (σ.toFun x) = Ψ α R x ∧ ¬ (∀ u : α, Ψ α R u = val u) :=
  have hEq : Ψ α R (σ.toFun x) = Ψ α R x := relIso_respects_autoInvariant Ψ hIso R σ x
  ⟨hEq, fun hRec =>
    hDiff ((hRec x).symm.trans (hEq.symm.trans (hRec (σ.toFun x))))⟩

/-- Named witness proving that no `RelIso`-respecting bare-relation reading can uniquely recover
the uncoupled counts `(1, 2)` on `(Bool, twoSiteRel)`, nor distinguish `(Bool, twoSiteRel)` with
counts `(1, 2)` from its isomorphic swapped copy with counts `(2, 1)`. -/
structure UncoupledQuantityUnreadableWitness
    (Ψ : (α : Type) → (α → α → Prop) → α → Nat) : Prop where
  agrees_across_sites : Ψ Bool twoSiteRel true = Ψ Bool twoSiteRel false
  fails_on_one_two : ¬ (∀ x : Bool, Ψ Bool twoSiteRel x = twoSiteHiddenCount x)
  fails_on_isomorphic_swap_pair :
    ¬ ((∀ x : Bool, Ψ Bool twoSiteRel x = twoSiteHiddenCount x) ∧
       (∀ x : Bool, Ψ Bool twoSiteRel x = twoSiteHiddenCountSwapped x))

/-- **Uncoupled Quantity Unreadable from Bare Relations
(`uncoupled_quantity_unreadable_from_relations`):**
On the symmetric two-site relational world `(Bool, twoSiteRel)` with unequal hidden counts
`(1, 2)`, every `RelIso`-respecting bare-relation reading assigns equal values to `false` and
`true`, hence cannot recover `twoSiteHiddenCount` (generalizing `Becoming.World.standing_not_read`
to arbitrary relation-preserving bijections). -/
theorem uncoupled_quantity_unreadable_from_relations
    (Ψ : (α : Type) → (α → α → Prop) → α → Nat)
    (hIso : RelIsoRespects Ψ) :
    UncoupledQuantityUnreadableWitness Ψ :=
  have hDiff : twoSiteHiddenCount false ≠ twoSiteHiddenCount (twoSiteSwap.toFun false) :=
    fun h => Nat.noConfusion (Nat.succ.inj h)
  have hGen :=
    relIso_reading_cannot_recover_orbit_split twoSiteSwap false twoSiteHiddenCount hDiff Ψ hIso
  ⟨show Ψ Bool twoSiteRel (twoSiteSwap.toFun false) = Ψ Bool twoSiteRel false from hGen.1,
   hGen.2,
   fun ⟨hOne, _⟩ => hGen.2 hOne⟩

/-! ## 2. Fixed-Syntax Diagonal Undefinability -/

/-- Named Lawvere/Tarski obstruction witness for a fixed syntax encoding
`code : Code → (Code → Prop)`. -/
structure LawvereTarskiObstruction {Code : Type u} (code : Code → (Code → Prop)) : Prop where
  no_surjective_encoding : ¬ (∀ P : Code → Prop, Says Iff code P)
  no_diagonal_negation : ¬ Says Iff code (gap Not code)
  no_tarski_truth_with_diag_neg :
    ∀ (truth : Code → Prop) (selfCode : Code → Code),
      (∀ c, truth (selfCode c) ↔ code c c) →
      ¬ Says Iff code (fun c => ¬ truth (selfCode c))
  no_internal_neg_and_self_code :
    ∀ (neg : Code → Code),
      (∀ c x, code (neg c) x ↔ ¬ code c x) →
      ¬ ∃ d : Code, ∀ x, code d x ↔ code x x

/-- **Lawvere/Tarski Fixed-Syntax Diagonal Undefinability
(`lawvere_diagonal_no_surjective_truth_pred`):**
Pure `0`-axiom Lawvere/Tarski diagonal theorem showing no fixed syntax encoding
`code : Code → (Code → Prop)` can define every predicate on `Code`, define its diagonal negation
`gap Not code`, admit a Tarski truth predicate with expressible diagonal negation, or combine
internal negation with a diagonal self-reading code. -/
theorem lawvere_diagonal_no_surjective_truth_pred {Code : Type u}
    (code : Code → (Code → Prop)) :
    LawvereTarskiObstruction code where
  no_surjective_encoding := claims_incomplete code
  no_diagonal_negation := claims_gap code
  no_tarski_truth_with_diag_neg _ _ hT hNeg :=
    claims_gap code (Says.congr (fun _ _ _ h₁ h₂ => h₁.trans h₂) hNeg
      (fun c => ⟨fun hN hC => hN ((hT c).mpr hC), fun hNC hTr => hNC ((hT c).mp hTr)⟩))
  no_internal_neg_and_self_code neg hNeg := fun ⟨d, hd⟩ =>
    moves_not (code (neg d) (neg d))
      ⟨fun h _ => ((hNeg d (neg d)).mp h) ((hd (neg d)).mpr h),
       fun hn => (hNeg d (neg d)).mpr (fun h => hn ((hd (neg d)).mp h))⟩

/-- Named open-unfolding witness for a sequence of relational syntaxes
`φ : Nat → Code → (Code → Prop)` satisfying `Becoming.Kernel.Diagonal.Unfolds Iff Not φ`. -/
structure OpenSyntaxUnfoldingObstruction {Code : Type u}
    (φ : Nat → Code → (Code → Prop)) : Prop where
  stage_incomplete : ∀ n, ¬ Says Iff (φ n) (gap Not (φ n))
  later_gap_undefinable_earlier : ∀ m k, ¬ Says Iff (φ m) (gap Not (φ (m + k)))
  stage_gaps_distinct : ∀ m k, ¬ ∀ c, gap Not (φ m) c ↔ gap Not (φ (m + 1 + k)) c
  never_returns_to_earlier_scope :
    ∀ n k, ¬ ∀ g, Says Iff (φ (n + 1 + k)) g → Says Iff (φ n) g

/-- **Fixed Relational Syntax Undefinability and Open Unfolding
(`fixed_relational_syntax_undefinability`):**
Joins fixed-syntax Tarski/Lawvere undefinability to `Becoming.Kernel.Diagonal.Unfolds`: any
unfolding sequence of relational syntaxes retaining earlier definitions and adjoining each stage's
diagonal negation remains incomplete at every stage, leaves every later gap undefinable earlier,
generates non-equivalent stage gaps, and never returns to an earlier expressive scope. -/
theorem fixed_relational_syntax_undefinability {Code : Type u}
    (φ : Nat → Code → (Code → Prop)) (hUnfolds : Unfolds Iff Not φ) :
    OpenSyntaxUnfoldingObstruction φ where
  stage_incomplete := hUnfolds.incomplete moves_not
  later_gap_undefinable_earlier := hUnfolds.gap_new moves_not
  stage_gaps_distinct := hUnfolds.gaps_differ moves_not (fun _ _ _ h₁ h₂ => h₁.trans h₂)
  never_returns_to_earlier_scope := hUnfolds.never_returns moves_not

/-- Constructive `Prop`-valued lift of `Becoming.Kernel.Diagonal.unfolding`. -/
def propUnfolding (n a x : Nat) : Prop :=
  unfolding n a x = true

/-- Helper equivalence between boolean negation and propositional negation on `b = true`. -/
theorem neg_bool_eq_true_iff : ∀ b : Bool, ((!b) = true) ↔ ¬ (b = true)
  | true => ⟨(fun h _ => nomatch h), (fun hn => False.elim (hn rfl))⟩
  | false => ⟨(fun _ h => nomatch h), (fun _ => rfl)⟩

/-- Constructive `0`-axiom witness that `propUnfolding` satisfies `Unfolds Iff Not`. -/
theorem propUnfolding_unfolds : Unfolds Iff Not propUnfolding where
  keeps n _ := fun ⟨a, ha⟩ =>
    match decEq a (n + 1) with
    | isTrue e => ⟨0, fun x =>
        ⟨fun h0 =>
           have hFalse : false = true := (unfolding_zero (n + 1) x).symm.trans h0
           False.elim (nomatch hFalse),
         fun hg =>
           have hFalse : false = true :=
             (unfolding_fresh n a (e ▸ Nat.lt_succ_self n) x).symm.trans ((ha x).mpr hg)
           False.elim (nomatch hFalse)⟩⟩
    | isFalse ne => ⟨a, fun x =>
        have hEq : unfolding (n + 1) a x = unfolding n a x :=
          show (if a = n + 1 then !(unfolding n x x) else unfolding n a x) = unfolding n a x from
            if_neg ne
        Iff.trans
          ⟨fun h => Eq.subst (motive := fun b => b = true) hEq h,
           fun h => Eq.subst (motive := fun b => b = true) hEq.symm h⟩
          (ha x)⟩
  chases n := ⟨n + 1, fun x =>
    have hEq : unfolding (n + 1) (n + 1) x = !(unfolding n x x) :=
      show (if n + 1 = n + 1 then !(unfolding n x x) else unfolding n (n + 1) x) =
        !(unfolding n x x) from if_pos rfl
    Iff.trans
      ⟨fun h => Eq.subst (motive := fun b => b = true) hEq h,
       fun h => Eq.subst (motive := fun b => b = true) hEq.symm h⟩
      (neg_bool_eq_true_iff (unfolding n x x))⟩

/-- Constructive non-vacuity witness instantiating `fixed_relational_syntax_undefinability` at
`propUnfolding`. -/
theorem propUnfolding_obstruction : OpenSyntaxUnfoldingObstruction propUnfolding :=
  fixed_relational_syntax_undefinability propUnfolding propUnfolding_unfolds

/-! ## 3. Finite Relational Fragment Expressibility -/

/-- First-order relational formulas over equality and one binary relation symbol, using `Nat`
de Bruijn variable indices. -/
inductive RelFormula : Type where
  | eq : Nat → Nat → RelFormula
  | rel : Nat → Nat → RelFormula
  | bot : RelFormula
  | imp : RelFormula → RelFormula → RelFormula
  | conj : RelFormula → RelFormula → RelFormula
  | disj : RelFormula → RelFormula → RelFormula
  | ex : RelFormula → RelFormula
  | all : RelFormula → RelFormula

/-- Shift a variable assignment by binding `x` at index `0`. -/
def extendEnv {α : Type u} (x : α) (env : Nat → α) : Nat → α
  | 0 => x
  | n + 1 => env n

/-- Satisfaction of a `RelFormula` in `(α, R)` under environment `env`. -/
def RelFormula.eval {α : Type u} (R : α → α → Prop) (env : Nat → α) : RelFormula → Prop
  | .eq i j => env i = env j
  | .rel i j => R (env i) (env j)
  | .bot => False
  | .imp φ ψ => RelFormula.eval R env φ → RelFormula.eval R env ψ
  | .conj φ ψ => RelFormula.eval R env φ ∧ RelFormula.eval R env ψ
  | .disj φ ψ => RelFormula.eval R env φ ∨ RelFormula.eval R env ψ
  | .ex φ => ∃ x : α, RelFormula.eval R (extendEnv x env) φ
  | .all φ => ∀ x : α, RelFormula.eval R (extendEnv x env) φ

/-- Syntactic bound asserting all free variable indices of `φ` are strictly below `k`. -/
def RelFormula.freeVarsLt (k : Nat) : RelFormula → Prop
  | .eq i j => i < k ∧ j < k
  | .rel i j => i < k ∧ j < k
  | .bot => True
  | .imp φ ψ => RelFormula.freeVarsLt k φ ∧ RelFormula.freeVarsLt k ψ
  | .conj φ ψ => RelFormula.freeVarsLt k φ ∧ RelFormula.freeVarsLt k ψ
  | .disj φ ψ => RelFormula.freeVarsLt k φ ∧ RelFormula.freeVarsLt k ψ
  | .ex φ => RelFormula.freeVarsLt (k + 1) φ
  | .all φ => RelFormula.freeVarsLt (k + 1) φ

/-- Satisfaction depends only on variable indices below `k` whenever `RelFormula.freeVarsLt k φ`. -/
theorem relFormula_eval_congr_lt {α : Type u} (R : α → α → Prop) :
    ∀ {φ : RelFormula} {k : Nat} {env₁ env₂ : Nat → α},
      RelFormula.freeVarsLt k φ → (∀ i, i < k → env₁ i = env₂ i) →
      (RelFormula.eval R env₁ φ ↔ RelFormula.eval R env₂ φ)
  | .eq i j, _, _, _, ⟨hi, hj⟩, hEnv =>
    ⟨fun h => (hEnv i hi).symm.trans (h.trans (hEnv j hj)),
     fun h => (hEnv i hi).trans (h.trans (hEnv j hj).symm)⟩
  | .rel i j, _, env₁, env₂, ⟨hi, hj⟩, hEnv =>
    have h₁ := hEnv i hi
    have h₂ := hEnv j hj
    ⟨fun h => Eq.subst (motive := fun z => R z (env₂ j)) h₁
        (Eq.subst (motive := fun z => R (env₁ i) z) h₂ h),
     fun h => Eq.subst (motive := fun z => R z (env₁ j)) h₁.symm
        (Eq.subst (motive := fun z => R (env₂ i) z) h₂.symm h)⟩
  | .bot, _, _, _, _, _ => Iff.rfl
  | .imp φ ψ, k, env₁, env₂, ⟨hφ, hψ⟩, hEnv =>
    have ih₁ := relFormula_eval_congr_lt R (φ := φ) (k := k) (env₁ := env₁) (env₂ := env₂) hφ hEnv
    have ih₂ := relFormula_eval_congr_lt R (φ := ψ) (k := k) (env₁ := env₁) (env₂ := env₂) hψ hEnv
    ⟨fun h p => ih₂.mp (h (ih₁.mpr p)), fun h p => ih₂.mpr (h (ih₁.mp p))⟩
  | .conj φ ψ, k, env₁, env₂, ⟨hφ, hψ⟩, hEnv =>
    have ih₁ := relFormula_eval_congr_lt R (φ := φ) (k := k) (env₁ := env₁) (env₂ := env₂) hφ hEnv
    have ih₂ := relFormula_eval_congr_lt R (φ := ψ) (k := k) (env₁ := env₁) (env₂ := env₂) hψ hEnv
    ⟨fun ⟨p, q⟩ => ⟨ih₁.mp p, ih₂.mp q⟩, fun ⟨p, q⟩ => ⟨ih₁.mpr p, ih₂.mpr q⟩⟩
  | .disj φ ψ, k, env₁, env₂, ⟨hφ, hψ⟩, hEnv =>
    have ih₁ := relFormula_eval_congr_lt R (φ := φ) (k := k) (env₁ := env₁) (env₂ := env₂) hφ hEnv
    have ih₂ := relFormula_eval_congr_lt R (φ := ψ) (k := k) (env₁ := env₁) (env₂ := env₂) hψ hEnv
    ⟨fun h => match h with | Or.inl p => Or.inl (ih₁.mp p) | Or.inr q => Or.inr (ih₂.mp q),
     fun h => match h with | Or.inl p => Or.inl (ih₁.mpr p) | Or.inr q => Or.inr (ih₂.mpr q)⟩
  | .ex φ, k, env₁, env₂, hφ, hEnv =>
    have hExt : ∀ x : α, ∀ i, i < k + 1 → extendEnv x env₁ i = extendEnv x env₂ i :=
      fun _ i hi => match i with
        | 0 => rfl
        | n + 1 => hEnv n (Nat.lt_of_succ_lt_succ hi)
    ⟨fun ⟨x, hx⟩ => ⟨x, (relFormula_eval_congr_lt R (φ := φ) (k := k + 1) hφ (hExt x)).mp hx⟩,
     fun ⟨x, hx⟩ => ⟨x, (relFormula_eval_congr_lt R (φ := φ) (k := k + 1) hφ (hExt x)).mpr hx⟩⟩
  | .all φ, k, env₁, env₂, hφ, hEnv =>
    have hExt : ∀ x : α, ∀ i, i < k + 1 → extendEnv x env₁ i = extendEnv x env₂ i :=
      fun _ i hi => match i with
        | 0 => rfl
        | n + 1 => hEnv n (Nat.lt_of_succ_lt_succ hi)
    ⟨fun h x => (relFormula_eval_congr_lt R (φ := φ) (k := k + 1) hφ (hExt x)).mp (h x),
     fun h x => (relFormula_eval_congr_lt R (φ := φ) (k := k + 1) hφ (hExt x)).mpr (h x)⟩

/-- Every `RelFormula` is invariant under every relational automorphism `σ : RelAuto R`. -/
theorem relFormula_auto_invariant {α : Type u} {R : α → α → Prop} (σ : RelAuto R) :
    ∀ (φ : RelFormula) {env₁ env₂ : Nat → α},
      (∀ i, env₂ i = σ.toFun (env₁ i)) →
      (RelFormula.eval R env₂ φ ↔ RelFormula.eval R env₁ φ)
  | .eq i j, env₁, _, hEnv =>
    have hi := hEnv i
    have hj := hEnv j
    ⟨fun h =>
       have hσ : σ.toFun (env₁ i) = σ.toFun (env₁ j) := hi.symm.trans (h.trans hj)
       (σ.left_inv (env₁ i)).symm.trans ((congrArg σ.invFun hσ).trans (σ.left_inv (env₁ j))),
     fun h => hi.trans ((congrArg σ.toFun h).trans hj.symm)⟩
  | .rel i j, env₁, env₂, hEnv =>
    have hi := hEnv i
    have hj := hEnv j
    ⟨fun h => (σ.map_rel (env₁ i) (env₁ j)).mp
       (Eq.subst (motive := fun z => R z (σ.toFun (env₁ j))) hi
         (Eq.subst (motive := fun z => R (env₂ i) z) hj h)),
     fun h =>
       Eq.subst (motive := fun z => R z (env₂ j)) hi.symm
         (Eq.subst (motive := fun z => R (σ.toFun (env₁ i)) z) hj.symm
           ((σ.map_rel (env₁ i) (env₁ j)).mpr h))⟩
  | .bot, _, _, _ => Iff.rfl
  | .imp φ ψ, _, _, hEnv =>
    have ih₁ := relFormula_auto_invariant σ φ hEnv
    have ih₂ := relFormula_auto_invariant σ ψ hEnv
    ⟨fun h p => ih₂.mp (h (ih₁.mpr p)), fun h p => ih₂.mpr (h (ih₁.mp p))⟩
  | .conj φ ψ, _, _, hEnv =>
    have ih₁ := relFormula_auto_invariant σ φ hEnv
    have ih₂ := relFormula_auto_invariant σ ψ hEnv
    ⟨fun ⟨p, q⟩ => ⟨ih₁.mp p, ih₂.mp q⟩, fun ⟨p, q⟩ => ⟨ih₁.mpr p, ih₂.mpr q⟩⟩
  | .disj φ ψ, _, _, hEnv =>
    have ih₁ := relFormula_auto_invariant σ φ hEnv
    have ih₂ := relFormula_auto_invariant σ ψ hEnv
    ⟨fun h => match h with | Or.inl p => Or.inl (ih₁.mp p) | Or.inr q => Or.inr (ih₂.mp q),
     fun h => match h with | Or.inl p => Or.inl (ih₁.mpr p) | Or.inr q => Or.inr (ih₂.mpr q)⟩
  | .ex φ, env₁, env₂, hEnv =>
    ⟨fun ⟨x, hx⟩ =>
       have hExt : ∀ i, extendEnv x env₂ i = σ.toFun (extendEnv (σ.invFun x) env₁ i) :=
         fun i => match i with
           | 0 => (σ.right_inv x).symm
           | n + 1 => hEnv n
       ⟨σ.invFun x, (relFormula_auto_invariant σ φ hExt).mp hx⟩,
     fun ⟨x, hx⟩ =>
       have hExt : ∀ i, extendEnv (σ.toFun x) env₂ i = σ.toFun (extendEnv x env₁ i) :=
         fun i => match i with
           | 0 => rfl
           | n + 1 => hEnv n
       ⟨σ.toFun x, (relFormula_auto_invariant σ φ hExt).mpr hx⟩⟩
  | .all φ, env₁, env₂, hEnv =>
    ⟨fun h x =>
       have hExt : ∀ i, extendEnv (σ.toFun x) env₂ i = σ.toFun (extendEnv x env₁ i) :=
         fun i => match i with
           | 0 => rfl
           | n + 1 => hEnv n
       (relFormula_auto_invariant σ φ hExt).mp (h (σ.toFun x)),
     fun h x =>
       have hExt : ∀ i, extendEnv x env₂ i = σ.toFun (extendEnv (σ.invFun x) env₁ i) :=
         fun i => match i with
           | 0 => (σ.right_inv x).symm
           | n + 1 => hEnv n
       (relFormula_auto_invariant σ φ hExt).mpr (h (σ.invFun x))⟩

/-- Three-slot variable environment `(0 ↦ a, 1 ↦ b, _ ↦ d)`. -/
def pairEnv {α : Type u} (a b d : α) : Nat → α
  | 0 => a
  | 1 => b
  | _ + 2 => d

/-- Swap-automorphism obstruction on a 2-node symmetric relational graph: any pair of elements
swapped by a `RelAuto R` cannot be separated by any 2-variable `RelFormula`. -/
theorem swap_automorphism_forbids_pair_formula_separation {α : Type u} {R : α → α → Prop}
    (σ : RelAuto R) {a b d : α} (hab : σ.toFun a = b) (hba : σ.toFun b = a)
    {φ : RelFormula} (hVars : RelFormula.freeVarsLt 2 φ) :
    RelFormula.eval R (pairEnv a b d) φ ↔ RelFormula.eval R (pairEnv b a d) φ :=
  have hSwap := relFormula_auto_invariant σ φ
    (env₁ := pairEnv a b d) (env₂ := pairEnv b a (σ.toFun d))
    (fun i => match i with
      | 0 => hab.symm
      | 1 => hba.symm
      | _ + 2 => rfl)
  have hCongr := relFormula_eval_congr_lt R (φ := φ) (k := 2)
    (env₁ := pairEnv b a (σ.toFun d)) (env₂ := pairEnv b a d) hVars
    (fun i hi => match i with
      | 0 => rfl
      | 1 => rfl
      | n + 2 => False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))
  Iff.trans hSwap.symm hCongr

/-- Inhabited witness showing that the symmetric 2-node graph `(Bool, twoSiteRel)` admits a swap
automorphism and cannot separate `(false, true)` from `(true, false)`. -/
structure TwoNodeSymmObstruction : Prop where
  swap_automorphism : ∃ σ : RelAuto twoSiteRel, σ.toFun false = true ∧ σ.toFun true = false
  no_2var_pair_formula_separator :
    ∀ φ : RelFormula, RelFormula.freeVarsLt 2 φ →
      (RelFormula.eval twoSiteRel (pairEnv false true false) φ ↔
       RelFormula.eval twoSiteRel (pairEnv true false false) φ)
  no_invariant_pair_pred_separator :
    ∀ Φ : Bool → Bool → Prop,
      (∀ (σ : RelAuto twoSiteRel) a b, Φ a b ↔ Φ (σ.toFun a) (σ.toFun b)) →
      ¬ (Φ false true ∧ ¬ Φ true false)
  no_invariant_pair_injection :
    ∀ {Q : Type} (enc : Bool → Bool → Q),
      (∀ (σ : RelAuto twoSiteRel) a b, enc (σ.toFun a) (σ.toFun b) = enc a b) →
      ¬ (∀ a₁ b₁ a₂ b₂, enc a₁ b₁ = enc a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)

/-- **Symmetric Two-Node Ordered-Pair Impossibility
(`symmetric_two_node_cannot_interpret_ordered_pair`):**
Inhabited constructive proof that `(Bool, twoSiteRel)` (without a distinguishing asymmetric anchor)
admits the swap automorphism `twoSiteSwap` and cannot separate `(false, true)` from `(true, false)`
under any 2-variable `RelFormula`, any automorphism-invariant binary predicate, or any
automorphism-invariant pair encoding. -/
theorem symmetric_two_node_cannot_interpret_ordered_pair : TwoNodeSymmObstruction where
  swap_automorphism := ⟨twoSiteSwap, rfl, rfl⟩
  no_2var_pair_formula_separator φ hVars :=
    swap_automorphism_forbids_pair_formula_separation twoSiteSwap
      (a := false) (b := true) (d := false) rfl rfl (φ := φ) hVars
  no_invariant_pair_pred_separator _ hInv := fun ⟨hFT, hNotTF⟩ =>
    hNotTF ((hInv twoSiteSwap false true).mp hFT)
  no_invariant_pair_injection enc hInv := fun hInj =>
    have hSwap : enc (twoSiteSwap.toFun false) (twoSiteSwap.toFun true) = enc false true :=
      hInv twoSiteSwap false true
    have hEq := hInj true false false true hSwap
    (fun h : true = false => nomatch h) hEq.1

/-! ### Constructive Finite Anchored Relational Model & General Characterization -/

/-- Structural boolean equality on `Nat` with zero axioms. -/
def natEqb : Nat → Nat → Bool
  | 0, 0 => true
  | _ + 1, 0 => false
  | 0, _ + 1 => false
  | n + 1, m + 1 => natEqb n m

/-- Reflexivity of `natEqb` with zero axioms. -/
theorem natEqb_refl : ∀ x : Nat, natEqb x x = true
  | 0 => rfl
  | n + 1 => natEqb_refl n

/-- Soundness of `natEqb` with zero axioms. -/
theorem natEqb_eq : ∀ {x y : Nat}, natEqb x y = true → x = y
  | 0, 0, _ => rfl
  | _ + 1, 0, h => Bool.noConfusion h
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEqb_eq h)

/-- Pure `Bool`-valued natural equality equivalence. -/
theorem natEqb_iff (x y : Nat) : natEqb x y = true ↔ x = y :=
  ⟨natEqb_eq, fun h => Eq.subst (motive := fun z => natEqb x z = true) h (natEqb_refl x)⟩

/-- Powers of `2` defined structurally with zero axioms. -/
def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

/-- `pow2 n` is always strictly positive. -/
theorem pow2_pos : ∀ n : Nat, 0 < pow2 n
  | 0 => Nat.zero_lt_one
  | n + 1 =>
    have hp : 0 < pow2 n := pow2_pos n
    Eq.subst (motive := fun z => 0 < z) (Nat.two_mul (pow2 n)).symm
      (Nat.lt_of_lt_of_le hp (Nat.le_add_left (pow2 n) (pow2 n)))

/-- Exhaustive list of all `Fin n` indices in order `0 .. n - 1`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

/-- Membership helper for `List.map`. -/
theorem mem_list_map {α : Type u} {β : Type v} (f : α → β) {a : α} :
    ∀ {xs : List α}, a ∈ xs → f a ∈ xs.map f
  | _ :: _, .head _ => .head _
  | _ :: _, .tail b h => .tail (f b) (mem_list_map f h)

/-- Membership helper for `List.append`. -/
theorem mem_append_left {α : Type u} {a : α} : ∀ (xs ys : List α), a ∈ xs → a ∈ xs ++ ys
  | _ :: _, _, .head _ => .head _
  | _ :: xs, ys, .tail b h => .tail b (mem_append_left xs ys h)

/-- Membership helper for `List.append`. -/
theorem mem_append_right {α : Type u} {a : α} : ∀ (xs ys : List α), a ∈ ys → a ∈ xs ++ ys
  | [], _, h => h
  | b :: xs, ys, h => .tail b (mem_append_right xs ys h)

/-- Every `i : Fin n` lies in `finList n`. -/
theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => .head _
  | _ + 1, ⟨k + 1, hk⟩ =>
    .tail _ (mem_list_map Fin.succ (mem_finList ⟨k, Nat.lt_of_succ_lt_succ hk⟩))

/-- Structural parity bit (`m mod 2 == 1`) with zero `propext`. -/
def isOddNat : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => isOddNat n

/-- Structural halving (`m / 2`) with zero `propext`. -/
def halfNat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halfNat n + 1

/-- Bit `i` of a natural bitmask `m`, computed structurally without axioms. -/
def bitAt : Nat → Nat → Bool
  | m, 0 => isOddNat m
  | m, i + 1 => bitAt (halfNat m) i

/-- Helper: `2 * (m + 1) = 2 * m + 2`. -/
theorem two_mul_succ (m : Nat) : 2 * (m + 1) = 2 * m + 2 :=
  Eq.trans (Nat.two_mul (m + 1))
    (Eq.trans (Nat.add_assoc (m + 1) m 1).symm
      (Eq.trans (congrArg (fun z => z + 1) (Nat.add_assoc m 1 m))
        (Eq.trans (congrArg (fun z => (m + z) + 1) (Nat.add_comm 1 m))
          (Eq.trans (congrArg (fun z => z + 1) (Nat.add_assoc m m 1).symm)
            (congrArg (fun z => (z + 1) + 1) (Nat.two_mul m).symm)))))

/-- `isOddNat (2 * m) = false`. -/
theorem isOddNat_two_mul : ∀ m : Nat, isOddNat (2 * m) = false
  | 0 => rfl
  | m + 1 =>
    Eq.subst (motive := fun z => isOddNat z = false) (two_mul_succ m).symm (isOddNat_two_mul m)

/-- `isOddNat (1 + 2 * m) = true`. -/
theorem isOddNat_one_add_two_mul : ∀ m : Nat, isOddNat (1 + 2 * m) = true
  | 0 => rfl
  | m + 1 =>
    have hEq : 1 + 2 * (m + 1) = (1 + 2 * m) + 2 :=
      Eq.trans (congrArg (fun z => 1 + z) (two_mul_succ m)) (Nat.add_assoc 1 (2 * m) 2).symm
    Eq.subst (motive := fun z => isOddNat z = true) hEq.symm (isOddNat_one_add_two_mul m)

/-- `halfNat (2 * m) = m`. -/
theorem halfNat_two_mul : ∀ m : Nat, halfNat (2 * m) = m
  | 0 => rfl
  | m + 1 =>
    Eq.trans (congrArg halfNat (two_mul_succ m)) (congrArg Nat.succ (halfNat_two_mul m))

/-- `halfNat (1 + 2 * m) = m`. -/
theorem halfNat_one_add_two_mul : ∀ m : Nat, halfNat (1 + 2 * m) = m
  | 0 => rfl
  | m + 1 =>
    have hEq : 1 + 2 * (m + 1) = (1 + 2 * m) + 2 :=
      Eq.trans (congrArg (fun z => 1 + z) (two_mul_succ m)) (Nat.add_assoc 1 (2 * m) 2).symm
    Eq.trans (congrArg halfNat hEq) (congrArg Nat.succ (halfNat_one_add_two_mul m))

/-- Encode a predicate `p : Fin n → Bool` as a natural bitmask `< pow2 n`. -/
def maskOf : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, p =>
    (if p ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) + 2 * maskOf (fun i => p i.succ)

/-- Helper: `1 + 2 * a < 2 * b` whenever `a < b`. -/
theorem one_add_two_mul_lt_two_mul {a b : Nat} (h : a < b) : 1 + 2 * a < 2 * b :=
  have h1 : a + 1 ≤ b := h
  have h2 : 2 * (a + 1) ≤ 2 * b := Nat.mul_le_mul_left 2 h1
  have h3 : 2 * a + 2 = 2 * (a + 1) := (Nat.mul_add 2 a 1).symm
  have h4 : 1 + 2 * a = 2 * a + 1 := Nat.add_comm 1 (2 * a)
  have h5 : 1 + 2 * a < 2 * a + 2 :=
    Eq.subst (motive := fun z => z < 2 * a + 2) h4.symm (Nat.lt_succ_self (2 * a + 1))
  Nat.lt_of_lt_of_le h5 (Eq.subst (motive := fun z => z ≤ 2 * b) h3.symm h2)

/-- Helper: `0 + 2 * a < 2 * b` whenever `a < b`. -/
theorem zero_add_two_mul_lt_two_mul {a b : Nat} (h : a < b) : 0 + 2 * a < 2 * b :=
  have h1 : 0 + 2 * a < 1 + 2 * a :=
    Eq.subst (motive := fun z => 0 + 2 * a < z) (Nat.add_comm (2 * a) 1)
      (Eq.subst (motive := fun z => z < 2 * a + 1) (Nat.zero_add (2 * a)).symm
        (Nat.lt_succ_self (2 * a)))
  Nat.lt_trans h1 (one_add_two_mul_lt_two_mul h)

/-- Arithmetic bound `maskOf p < pow2 n` with zero axioms. -/
theorem maskOf_lt_pow2 : ∀ {n : Nat} (p : Fin n → Bool), maskOf p < pow2 n
  | 0, _ => Nat.zero_lt_one
  | n + 1, p =>
    have ih := maskOf_lt_pow2 (fun i : Fin n => p i.succ)
    match h0 : p ⟨0, Nat.zero_lt_succ n⟩ with
    | false =>
      have hHead : (if p ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) = 0 :=
        Eq.subst (motive := fun b => (if b = true then 1 else 0) = 0) h0.symm rfl
      Eq.subst (motive := fun z => z + 2 * maskOf (fun i => p i.succ) < pow2 (n + 1))
        hHead.symm (zero_add_two_mul_lt_two_mul ih)
    | true =>
      have hHead : (if p ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) = 1 :=
        Eq.subst (motive := fun b => (if b = true then 1 else 0) = 1) h0.symm rfl
      Eq.subst (motive := fun z => z + 2 * maskOf (fun i => p i.succ) < pow2 (n + 1))
        hHead.symm (one_add_two_mul_lt_two_mul ih)

/-- Correctness of `bitAt (maskOf p) i.val = p i` with zero axioms. -/
theorem bitAt_maskOf : ∀ {n : Nat} (p : Fin n → Bool) (i : Fin n),
    bitAt (maskOf p) i.val = p i
  | 0, _, i => Fin.elim0 i
  | n + 1, p, ⟨0, _⟩ =>
    match h0 : p ⟨0, Nat.zero_lt_succ n⟩ with
    | false =>
      have hHead : (if p ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) = 0 :=
        Eq.subst (motive := fun b => (if b = true then 1 else 0) = 0) h0.symm rfl
      have hVal : isOddNat (maskOf p) = false :=
        Eq.trans (congrArg isOddNat (Eq.trans (congrArg (fun z => z + 2 * maskOf (fun j => p j.succ)) hHead)
          (Nat.zero_add _))) (isOddNat_two_mul (maskOf (fun j => p j.succ)))
      hVal
    | true =>
      have hHead : (if p ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) = 1 :=
        Eq.subst (motive := fun b => (if b = true then 1 else 0) = 1) h0.symm rfl
      have hVal : isOddNat (maskOf p) = true :=
        Eq.trans (congrArg isOddNat (congrArg (fun z => z + 2 * maskOf (fun j => p j.succ)) hHead))
          (isOddNat_one_add_two_mul (maskOf (fun j => p j.succ)))
      hVal
  | n + 1, p, ⟨k + 1, hk⟩ =>
    have ih := bitAt_maskOf (fun j : Fin n => p j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hHalf : halfNat (maskOf p) = maskOf (fun j : Fin n => p j.succ) :=
      match h0 : p ⟨0, Nat.zero_lt_succ n⟩ with
      | false =>
        have hHead : (if p ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) = 0 :=
          Eq.subst (motive := fun b => (if b = true then 1 else 0) = 0) h0.symm rfl
        Eq.trans (congrArg halfNat (Eq.trans (congrArg (fun z => z + 2 * maskOf (fun j => p j.succ)) hHead)
          (Nat.zero_add _))) (halfNat_two_mul (maskOf (fun j => p j.succ)))
      | true =>
        have hHead : (if p ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) = 1 :=
          Eq.subst (motive := fun b => (if b = true then 1 else 0) = 1) h0.symm rfl
        Eq.trans (congrArg halfNat (congrArg (fun z => z + 2 * maskOf (fun j => p j.succ)) hHead))
          (halfNat_one_add_two_mul (maskOf (fun j => p j.succ)))
    Eq.trans (congrArg (fun m => bitAt m k) hHalf) ih

/-- Vertices of the explicit finite anchored relational graph `anchorGraph n`. -/
inductive AnchorVertex (n : Nat) : Type where
  | anchor : AnchorVertex n
  | base : Fin n → AnchorVertex n
  | pairFst : Fin n → Fin n → AnchorVertex n
  | pairSnd : Fin n → Fin n → AnchorVertex n
  | pair : Fin n → Fin n → AnchorVertex n
  | comp : Fin (pow2 n) → AnchorVertex n

/-- Outgoing edges from `anchor` (all 6 target constructors matched without `_sparseCasesOn`). -/
def anchorOutFromAnchor {n : Nat} : AnchorVertex n → Bool
  | .anchor => true
  | .base _ => true
  | .pairFst _ _ => false
  | .pairSnd _ _ => false
  | .pair _ _ => false
  | .comp _ => false

/-- Outgoing edges from `pair a b` (all 6 target constructors matched explicitly). -/
def anchorOutFromPair {n : Nat} (a b : Fin n) : AnchorVertex n → Bool
  | .anchor => false
  | .base _ => false
  | .pairFst a' b' => natEqb a.val a'.val && natEqb b.val b'.val
  | .pairSnd a' b' => natEqb a.val a'.val && natEqb b.val b'.val
  | .pair _ _ => false
  | .comp _ => false

/-- Outgoing edges from `pairFst a _` (all 6 target constructors matched explicitly). -/
def anchorOutFromPairFst {n : Nat} (a : Fin n) : AnchorVertex n → Bool
  | .anchor => true
  | .base x => natEqb a.val x.val
  | .pairFst _ _ => false
  | .pairSnd _ _ => false
  | .pair _ _ => false
  | .comp _ => false

/-- Outgoing edges from `pairSnd _ b` (all 6 target constructors matched explicitly). -/
def anchorOutFromPairSnd {n : Nat} (b : Fin n) : AnchorVertex n → Bool
  | .anchor => false
  | .base y => natEqb b.val y.val
  | .pairFst _ _ => false
  | .pairSnd _ _ => false
  | .pair _ _ => false
  | .comp _ => false

/-- Outgoing edges from `comp m` (all 6 target constructors matched explicitly). -/
def anchorOutFromComp {n : Nat} (m : Fin (pow2 n)) : AnchorVertex n → Bool
  | .anchor => false
  | .base i => bitAt m.val i.val
  | .pairFst _ _ => false
  | .pairSnd _ _ => false
  | .pair _ _ => false
  | .comp _ => false

/-- Boolean adjacency function for `AnchorVertex n` with a unique self-loop at `anchor` and zero
axioms. -/
def anchorEdgeBool {n : Nat} : AnchorVertex n → AnchorVertex n → Bool
  | .anchor, v => anchorOutFromAnchor v
  | .base _, _ => false
  | .pair a b, v => anchorOutFromPair a b v
  | .pairFst a _, v => anchorOutFromPairFst a v
  | .pairSnd _ b, v => anchorOutFromPairSnd b v
  | .comp m, v => anchorOutFromComp m v

/-- Binary edge relation on `AnchorVertex n`. -/
def anchorEdge {n : Nat} (u v : AnchorVertex n) : Prop :=
  anchorEdgeBool u v = true

/-- Helper to build all pairs `(a, b)` over `Fin n`. -/
def finPairs (n : Nat) : List (Fin n × Fin n) :=
  (finList n).flatMap fun a => (finList n).map fun b => (a, b)

/-- Membership helper for `List.flatMap`. -/
theorem mem_flatMap {α : Type u} {β : Type v} (f : α → List β) {b : β} :
    ∀ {xs : List α} {a : α}, a ∈ xs → b ∈ f a → b ∈ xs.flatMap f
  | _ :: _, _, .head _, hb => mem_append_left _ _ hb
  | _ :: _, _, .tail _ ha, hb => mem_append_right _ _ (mem_flatMap f ha hb)

/-- Every `(a, b) : Fin n × Fin n` lies in `finPairs n`. -/
theorem mem_finPairs {n : Nat} (a b : Fin n) : (a, b) ∈ finPairs n :=
  mem_flatMap (fun x => (finList n).map fun y => (x, y)) (mem_finList a)
    (mem_list_map (fun y => (a, y)) (mem_finList b))

/-- Exhaustive finite list of all vertices in `AnchorVertex n`. -/
def anchorVertices (n : Nat) : List (AnchorVertex n) :=
  [.anchor] ++
  (finList n).map AnchorVertex.base ++
  (finPairs n).map (fun p => AnchorVertex.pairFst p.1 p.2) ++
  (finPairs n).map (fun p => AnchorVertex.pairSnd p.1 p.2) ++
  (finPairs n).map (fun p => AnchorVertex.pair p.1 p.2) ++
  (finList (pow2 n)).map AnchorVertex.comp

/-- Every `v : AnchorVertex n` lies in `anchorVertices n`. -/
theorem mem_anchorVertices {n : Nat} : ∀ v : AnchorVertex n, v ∈ anchorVertices n
  | .anchor => mem_append_left _ _ (mem_append_left _ _ (mem_append_left _ _
      (mem_append_left _ _ (mem_append_left _ _ (.head _)))))
  | .base i => mem_append_left _ _ (mem_append_left _ _ (mem_append_left _ _
      (mem_append_left _ _ (mem_append_right _ _ (mem_list_map AnchorVertex.base (mem_finList i))))))
  | .pairFst a b => mem_append_left _ _ (mem_append_left _ _ (mem_append_left _ _
      (mem_append_right _ _ (mem_list_map (fun p : Fin n × Fin n => AnchorVertex.pairFst p.1 p.2)
        (mem_finPairs a b)))))
  | .pairSnd a b => mem_append_left _ _ (mem_append_left _ _
      (mem_append_right _ _ (mem_list_map (fun p : Fin n × Fin n => AnchorVertex.pairSnd p.1 p.2)
        (mem_finPairs a b))))
  | .pair a b => mem_append_left _ _
      (mem_append_right _ _ (mem_list_map (fun p : Fin n × Fin n => AnchorVertex.pair p.1 p.2)
        (mem_finPairs a b)))
  | .comp m =>
      mem_append_right _ _ (mem_list_map AnchorVertex.comp (mem_finList m))

/-- Finite relational graph record with an exhaustive vertex list and decidable edge test. -/
structure FiniteRelGraph where
  V : Type
  R : V → V → Prop
  nodes : List V
  nodes_complete : ∀ v : V, v ∈ nodes
  edgeBool : V → V → Bool
  edge_iff : ∀ u v, R u v ↔ edgeBool u v = true

/-- Concrete finite anchored relational graph at base size `n`. -/
def anchorGraph (n : Nat) : FiniteRelGraph where
  V := AnchorVertex n
  R := anchorEdge
  nodes := anchorVertices n
  nodes_complete := mem_anchorVertices
  edgeBool := anchorEdgeBool
  edge_iff _ _ := Iff.rfl

/-- `RelFormula` selecting the unique asymmetric anchor via its self-loop `R v₀ v₀`. -/
def fAnchor : RelFormula :=
  .rel 0 0

/-- `RelFormula` selecting `w` as an intermediate node from `p` (`v₀`) to base `x` (`v₁`) that
links back to the anchor (`v₂ = anchor`): encodes `isFst p x`.
Free variables: `0 ↦ p`, `1 ↦ x`, `2 ↦ anchor`. -/
def fPairFst : RelFormula :=
  .ex (.conj (.rel 1 0)
    (.conj (.imp (.rel 0 0) .bot)
      (.conj (.rel 0 3)
        (.conj (.rel 0 2)
          (.conj (.ex (.conj (.rel 0 0) (.rel 0 3))) (.imp (.rel 2 2) .bot))))))

/-- `RelFormula` selecting `w` as an intermediate node from `p` (`v₀`) to base `y` (`v₁`) that
does NOT link back to the anchor (`v₂ = anchor`): encodes `isSnd p y`.
Free variables: `0 ↦ p`, `1 ↦ y`, `2 ↦ anchor`. -/
def fPairSnd : RelFormula :=
  .ex (.conj (.rel 1 0)
    (.conj (.imp (.rel 0 0) .bot)
      (.conj (.imp (.rel 0 3) .bot)
        (.conj (.rel 0 2)
          (.conj (.ex (.conj (.rel 0 0) (.rel 0 3))) (.imp (.rel 2 2) .bot))))))

/-- `RelFormula` expressing bounded comprehension membership `mem c x` (free variables `0 ↦ c`,
`1 ↦ x`, `2 ↦ anchor`): `¬ R c c ∧ ¬ (∃ p, R p c) ∧ R c x ∧ IsBase x`. -/
def fCompMem : RelFormula :=
  .conj (.imp (.rel 0 0) .bot)
    (.conj (.imp (.ex (.rel 0 1)) .bot)
      (.conj (.rel 0 1)
        (.conj (.ex (.conj (.rel 0 0) (.rel 0 2))) (.imp (.rel 1 1) .bot))))

/-- Helper discriminator for `AnchorVertex.anchor` (all 6 constructors explicit). -/
def isAnchorBool {n : Nat} : AnchorVertex n → Bool
  | .anchor => true
  | .base _ => false
  | .pairFst _ _ => false
  | .pairSnd _ _ => false
  | .pair _ _ => false
  | .comp _ => false

/-- Exact characterization of `fAnchor` on `AnchorVertex n` with zero axioms. -/
theorem anchorGraph_fAnchor_iff {n : Nat} : ∀ u : AnchorVertex n,
    RelFormula.eval anchorEdge (fun _ => u) fAnchor ↔ u = .anchor
  | .anchor => ⟨fun _ => rfl, fun _ => rfl⟩
  | .base _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (congrArg isAnchorBool h)⟩
  | .pairFst _ _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (congrArg isAnchorBool h)⟩
  | .pairSnd _ _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (congrArg isAnchorBool h)⟩
  | .pair _ _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (congrArg isAnchorBool h)⟩
  | .comp _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (congrArg isAnchorBool h)⟩

/-- Helper: two `Fin n` values are equal iff their `.val`s satisfy `natEqb _ _ = true`. -/
theorem fin_beq_iff {n : Nat} (a b : Fin n) : natEqb a.val b.val = true ↔ a = b :=
  ⟨fun h => Fin.ext ((natEqb_iff a.val b.val).mp h),
   fun h => (natEqb_iff a.val b.val).mpr (congrArg Fin.val h)⟩

/-- Helper: `(b₁ && b₂) = true` iff `b₁ = true ∧ b₂ = true`. -/
theorem bool_and_eq_true_iff : ∀ b₁ b₂ : Bool, (b₁ && b₂) = true ↔ b₁ = true ∧ b₂ = true
  | true, true => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.2⟩
  | false, true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩
  | false, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩

/-- Projection helper for `AnchorVertex.base` injectivity (all 6 constructors explicit). -/
def baseProj {n : Nat} (d : Fin n) : AnchorVertex n → Fin n
  | .anchor => d
  | .base i => i
  | .pairFst _ _ => d
  | .pairSnd _ _ => d
  | .pair _ _ => d
  | .comp _ => d

/-- Helper: injectivity of `AnchorVertex.base`. -/
theorem anchorVertex_base_inj {n : Nat} {a b : Fin n}
    (h : AnchorVertex.base a = AnchorVertex.base b) : a = b :=
  congrArg (baseProj a) h

/-- Exact characterization of `fPairFst` on `pair a b` and `base x`. -/
theorem anchorGraph_fPairFst_iff {n : Nat} (a b x : Fin n) :
    RelFormula.eval anchorEdge (pairEnv (.pair a b) (.base x) .anchor) fPairFst ↔ x = a :=
  ⟨fun ⟨w, hpw, hwLoop, hwAnc, hwx, _⟩ =>
     match w, hpw, hwLoop, hwAnc, hwx with
     | .pairFst a' _, hpw', _, _, hwx' =>
       have hPair := (bool_and_eq_true_iff _ _).mp hpw'
       have ha : a = a' := (fin_beq_iff a a').mp hPair.1
       have hxa : a' = x := (fin_beq_iff a' x).mp hwx'
       (ha.trans hxa).symm
     | .pairSnd _ _, _, _, hwAnc', _ => Bool.noConfusion hwAnc'
     | .anchor, _, hwLoop', _, _ => False.elim (hwLoop' rfl)
     | .base _, hpw', _, _, _ => Bool.noConfusion hpw'
     | .pair _ _, hpw', _, _, _ => Bool.noConfusion hpw'
     | .comp _, hpw', _, _, _ => Bool.noConfusion hpw',
   fun hx =>
     ⟨.pairFst a b,
      (bool_and_eq_true_iff _ _).mpr ⟨natEqb_refl a.val, natEqb_refl b.val⟩,
      fun h => Bool.noConfusion h,
      rfl,
      (fin_beq_iff a x).mpr hx.symm,
      ⟨⟨.anchor, rfl, rfl⟩, fun h => Bool.noConfusion h⟩⟩⟩

/-- Exact characterization of `fPairSnd` on `pair a b` and `base y`. -/
theorem anchorGraph_fPairSnd_iff {n : Nat} (a b y : Fin n) :
    RelFormula.eval anchorEdge (pairEnv (.pair a b) (.base y) .anchor) fPairSnd ↔ y = b :=
  ⟨fun ⟨w, hpw, hwLoop, hwNotAnc, hwy, _⟩ =>
     match w, hpw, hwLoop, hwNotAnc, hwy with
     | .pairSnd _ b', hpw', _, _, hwy' =>
       have hPair := (bool_and_eq_true_iff _ _).mp hpw'
       have hb : b = b' := (fin_beq_iff b b').mp hPair.2
       have hyb : b' = y := (fin_beq_iff b' y).mp hwy'
       (hb.trans hyb).symm
     | .pairFst _ _, _, _, hwNotAnc', _ => False.elim (hwNotAnc' rfl)
     | .anchor, _, hwLoop', _, _ => False.elim (hwLoop' rfl)
     | .base _, hpw', _, _, _ => Bool.noConfusion hpw'
     | .pair _ _, hpw', _, _, _ => Bool.noConfusion hpw'
     | .comp _, hpw', _, _, _ => Bool.noConfusion hpw',
   fun hy =>
     ⟨.pairSnd a b,
      (bool_and_eq_true_iff _ _).mpr ⟨natEqb_refl a.val, natEqb_refl b.val⟩,
      fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h,
      (fin_beq_iff b y).mpr hy.symm,
      ⟨⟨.anchor, rfl, rfl⟩, fun h => Bool.noConfusion h⟩⟩⟩

/-- Exact characterization of `fCompMem` on comprehension vertex `comp m` and `base i`. -/
theorem anchorGraph_fCompMem_iff {n : Nat} (m : Fin (pow2 n)) (i : Fin n) :
    RelFormula.eval anchorEdge (pairEnv (.comp m) (.base i) .anchor) fCompMem ↔
      bitAt m.val i.val = true :=
  ⟨fun ⟨_, _, hMem, _⟩ => hMem,
   fun hBit =>
     ⟨fun h => Bool.noConfusion h,
      fun ⟨p, hp⟩ => match p, hp with
        | .anchor, h => Bool.noConfusion h
        | .base _, h => Bool.noConfusion h
        | .pairFst _ _, h => Bool.noConfusion h
        | .pairSnd _ _, h => Bool.noConfusion h
        | .pair _ _, h => Bool.noConfusion h
        | .comp _, h => Bool.noConfusion h,
      hBit,
      ⟨⟨.anchor, rfl, rfl⟩, fun h => Bool.noConfusion h⟩⟩⟩

/-- Constructive specification bundle for a finite relational graph `(G, Base)` interpreting an
asymmetric rigid anchor, ordered pairing, and bounded comprehension via `RelFormula`. -/
structure AnchoredFragmentSpec (G : FiniteRelGraph) (Base : Type) where
  anchor : G.V
  anchor_formula : RelFormula
  anchor_unique : ∀ u, RelFormula.eval G.R (fun _ => u) anchor_formula ↔ u = anchor
  embedBase : Base → G.V
  embedBase_inj : ∀ a b, embedBase a = embedBase b → a = b
  pair : Base → Base → G.V
  fstFormula : RelFormula
  sndFormula : RelFormula
  pair_fst_exact :
    ∀ a b x, RelFormula.eval G.R (pairEnv (pair a b) (embedBase x) anchor) fstFormula ↔ x = a
  pair_snd_exact :
    ∀ a b y, RelFormula.eval G.R (pairEnv (pair a b) (embedBase y) anchor) sndFormula ↔ y = b
  comprehend : (Base → Bool) → G.V
  memFormula : RelFormula
  comprehend_exact :
    ∀ (p : Base → Bool) (x : Base),
      RelFormula.eval G.R (pairEnv (comprehend p) (embedBase x) anchor) memFormula ↔ p x = true

/-- Every `anchorGraph n` satisfies `AnchoredFragmentSpec (anchorGraph n) (Fin n)` with `[]`
axioms. -/
def anchorGraph_satisfies_spec (n : Nat) :
    AnchoredFragmentSpec (anchorGraph n) (Fin n) where
  anchor := .anchor
  anchor_formula := fAnchor
  anchor_unique := anchorGraph_fAnchor_iff
  embedBase := AnchorVertex.base
  embedBase_inj _ _ h := anchorVertex_base_inj h
  pair := AnchorVertex.pair
  fstFormula := fPairFst
  sndFormula := fPairSnd
  pair_fst_exact := anchorGraph_fPairFst_iff
  pair_snd_exact := anchorGraph_fPairSnd_iff
  comprehend p := AnchorVertex.comp ⟨maskOf p, maskOf_lt_pow2 p⟩
  memFormula := fCompMem
  comprehend_exact p i :=
    have h1 := anchorGraph_fCompMem_iff ⟨maskOf p, maskOf_lt_pow2 p⟩ i
    have h2 := bitAt_maskOf p i
    ⟨fun h => h2.symm.trans (h1.mp h), fun h => h1.mpr (h2.trans h)⟩

/-- Consequences derived from any `AnchoredFragmentSpec G Base`: anchor rigidity under all
automorphisms, injective ordered pairing separating `(a, b)` from `(b, a)`, and comprehension
separation. -/
structure AnchoredFragmentConsequences (G : FiniteRelGraph) (Base : Type)
    (spec : AnchoredFragmentSpec G Base) : Prop where
  anchor_rigid : ∀ σ : RelAuto G.R, σ.toFun spec.anchor = spec.anchor
  pair_injective : ∀ a b c d, spec.pair a b = spec.pair c d → a = c ∧ b = d
  pair_separates_swap : ∀ a b, a ≠ b →
    RelFormula.eval G.R (pairEnv (spec.pair a b) (spec.embedBase a) spec.anchor) spec.fstFormula ∧
    ¬ RelFormula.eval G.R (pairEnv (spec.pair b a) (spec.embedBase a) spec.anchor) spec.fstFormula
  comprehend_separates : ∀ (p q : Base → Bool) (x : Base),
    p x ≠ q x → spec.comprehend p ≠ spec.comprehend q

/-- Soundness consequences of any `AnchoredFragmentSpec G Base`. -/
theorem anchored_spec_consequences {G : FiniteRelGraph} {Base : Type}
    (spec : AnchoredFragmentSpec G Base) :
    AnchoredFragmentConsequences G Base spec where
  anchor_rigid σ :=
    have hInv := relFormula_auto_invariant σ spec.anchor_formula
      (env₁ := fun _ => spec.anchor) (env₂ := fun _ => σ.toFun spec.anchor) (fun _ => rfl)
    (spec.anchor_unique (σ.toFun spec.anchor)).mp
      (hInv.mpr ((spec.anchor_unique spec.anchor).mpr rfl))
  pair_injective a b c d hEq :=
    have hFst : RelFormula.eval G.R
        (pairEnv (spec.pair c d) (spec.embedBase a) spec.anchor) spec.fstFormula :=
      Eq.subst (motive := fun p =>
        RelFormula.eval G.R (pairEnv p (spec.embedBase a) spec.anchor) spec.fstFormula)
        hEq ((spec.pair_fst_exact a b a).mpr rfl)
    have hSnd : RelFormula.eval G.R
        (pairEnv (spec.pair c d) (spec.embedBase b) spec.anchor) spec.sndFormula :=
      Eq.subst (motive := fun p =>
        RelFormula.eval G.R (pairEnv p (spec.embedBase b) spec.anchor) spec.sndFormula)
        hEq ((spec.pair_snd_exact a b b).mpr rfl)
    ⟨(spec.pair_fst_exact c d a).mp hFst, (spec.pair_snd_exact c d b).mp hSnd⟩
  pair_separates_swap a b hNe :=
    ⟨(spec.pair_fst_exact a b a).mpr rfl,
     fun h => hNe ((spec.pair_fst_exact b a a).mp h)⟩
  comprehend_separates p q x hNe hEq :=
    have hx : p x = true ↔ q x = true :=
      have h1 := spec.comprehend_exact p x
      have h2 := spec.comprehend_exact q x
      ⟨fun hp => h2.mp (Eq.subst (motive := fun c =>
         RelFormula.eval G.R (pairEnv c (spec.embedBase x) spec.anchor) spec.memFormula)
         hEq (h1.mpr hp)),
       fun hq => h1.mp (Eq.subst (motive := fun c =>
         RelFormula.eval G.R (pairEnv c (spec.embedBase x) spec.anchor) spec.memFormula)
         hEq.symm (h2.mpr hq))⟩
    match p x, q x, hNe, hx with
    | false, false, h, _ => False.elim (h rfl)
    | false, true, _, h => False.elim ((fun e : false = true => nomatch e) (h.mpr rfl))
    | true, false, _, h => False.elim ((fun e : false = true => nomatch e) (h.mp rfl))
    | true, true, h, _ => False.elim (h rfl)

/-- Full constructive characterization structure for finite relational fragments interpreting
ordered pairing and bounded comprehension via an explicit asymmetric anchor. -/
structure FiniteRelFragmentCharacterization : Prop where
  anchored_models_realize_all_finite_scales :
    ∀ n : Nat, Nonempty (AnchoredFragmentSpec (anchorGraph n) (Fin n)) ∧
      AnchoredFragmentConsequences (anchorGraph n) (Fin n) (anchorGraph_satisfies_spec n)
  every_anchored_spec_is_rigid_and_faithful :
    ∀ (G : FiniteRelGraph) (Base : Type) (spec : AnchoredFragmentSpec G Base),
      AnchoredFragmentConsequences G Base spec
  unanchored_swap_blocks_2var_pairing :
    ∀ {α : Type} {R : α → α → Prop} {a b d : α} (σ : RelAuto R),
      σ.toFun a = b → σ.toFun b = a →
      ∀ φ : RelFormula, RelFormula.freeVarsLt 2 φ →
        (RelFormula.eval R (pairEnv a b d) φ ↔ RelFormula.eval R (pairEnv b a d) φ)

/-- **Finite Relational Fragment Pairing & Bounded Comprehension
(`finite_rel_fragment_pairing_and_bounded_comprehension`):**
Constructively characterizes finite relational graphs with an explicit asymmetric anchor:
1. For every finite base size `n : Nat`, `anchorGraph n` is inhabited, finite, has a rigid
   asymmetric anchor, faithfully interprets ordered pairing separating `(a, b)` from `(b, a)`, and
   faithfully interprets bounded comprehension for every `p : Fin n → Bool`.
2. Every `FiniteRelGraph` carrying an `AnchoredFragmentSpec` enforces anchor rigidity, injective
   ordered pairing, swap separation, and comprehension separation.
3. Conversely, whenever an automorphism swaps two elements `a` and `b`, no 2-variable `RelFormula`
   can separate `(a, b)` from `(b, a)`. -/
theorem finite_rel_fragment_pairing_and_bounded_comprehension :
    FiniteRelFragmentCharacterization where
  anchored_models_realize_all_finite_scales n :=
    ⟨⟨anchorGraph_satisfies_spec n⟩, anchored_spec_consequences (anchorGraph_satisfies_spec n)⟩
  every_anchored_spec_is_rigid_and_faithful _ _ spec :=
    anchored_spec_consequences spec
  unanchored_swap_blocks_2var_pairing σ hab hba _ hVars :=
    swap_automorphism_forbids_pair_formula_separation σ hab hba hVars

end MetamathematicalMinimalBasis.RelationalExpressibilityLimits
