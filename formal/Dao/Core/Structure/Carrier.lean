/-!
# Carriers, strata and strict quotation

Structural proofs need a change of labels or a comparison of levels.
They can use these types without pulling in the syntax, evaluator, or wire
format of a situation operator. The original namespace keeps both clients
on the same definitions.

**Main definition.** `CarrierBijection`: explicit two-sided bijection between two state carriers with identity, composition, and inverse.
-/

set_option genInjectivity false

namespace Dao.Core.WenSemantics.SituationOperator

universe u v w

/-- Four-Wall epistemic stratum aligned 1:1 with `wenli_sitop_v1.json::$defs/Stratum`. -/
inductive Stratum where
  | s1
  | s2
  | s3
  | uStratum
  deriving BEq, DecidableEq

/-- Wall-4 strict quote stratification seam (`quoteDepth < maxQuoteDepth`). -/
structure QuoteSeam where
  quoteDepth : Nat
  maxQuoteDepth : Nat
  quotedSpan : Option Nat
  deriving BEq

private def decEqOptionNat : (a b : Option Nat) → Decidable (a = b)
  | none, none => isTrue rfl
  | none, some _ => isFalse (fun h => by cases h)
  | some _, none => isFalse (fun h => by cases h)
  | some m, some n =>
    match Nat.decEq m n with
    | isTrue h => isTrue (congrArg some h)
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)

/-- Constructive `0`-axiom `DecidableEq QuoteSeam` without `Option.some.injEq` (`propext`). -/
instance : DecidableEq QuoteSeam := fun a b =>
  match a, b with
  | ⟨qd1, mq1, qs1⟩, ⟨qd2, mq2, qs2⟩ =>
    match Nat.decEq qd1 qd2 with
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
    | isTrue hq =>
      match Nat.decEq mq1 mq2 with
      | isFalse h => isFalse (fun e => by cases e; exact h rfl)
      | isTrue hm =>
        match decEqOptionNat qs1 qs2 with
        | isFalse h => isFalse (fun e => by cases e; exact h rfl)
        | isTrue hs => by subst hq; subst hm; subst hs; exact isTrue rfl

/-- Wall-4 `StrictQuote` stratification predicate (`quoteDepth < maxQuoteDepth`). -/
def QuoteSeam.wellStratified (q : QuoteSeam) : Prop :=
  q.quoteDepth < q.maxQuoteDepth

theorem quoteSeamWellStratifiedIrrefl (n : Nat) (span : Option Nat) :
    ¬ QuoteSeam.wellStratified { quoteDepth := n, maxQuoteDepth := n, quotedSpan := span } :=
  Nat.lt_irrefl n

theorem quoteSeamWellStratifiedBlocksUpward {q : QuoteSeam}
    (hle : q.maxQuoteDepth ≤ q.quoteDepth) : ¬ q.wellStratified :=
  Nat.not_lt_of_ge hle

/-- Explicit constructive bijection between state carriers `SA` and `SB`. -/
structure CarrierBijection (SA : Type u) (SB : Type v) where
  toFun : SA → SB
  invFun : SB → SA
  leftInv : ∀ a, invFun (toFun a) = a
  rightInv : ∀ b, toFun (invFun b) = b

def CarrierBijection.id (S : Type u) : CarrierBijection S S where
  toFun s := s
  invFun s := s
  leftInv _ := rfl
  rightInv _ := rfl

def CarrierBijection.comp {SA : Type u} {SB : Type v} {SC : Type w}
    (π₁ : CarrierBijection SA SB) (π₂ : CarrierBijection SB SC) :
    CarrierBijection SA SC where
  toFun a := π₂.toFun (π₁.toFun a)
  invFun c := π₁.invFun (π₂.invFun c)
  leftInv a := (congrArg π₁.invFun (π₂.leftInv (π₁.toFun a))).trans (π₁.leftInv a)
  rightInv c := (congrArg π₂.toFun (π₁.rightInv (π₂.invFun c))).trans (π₂.rightInv c)

def CarrierBijection.symm {SA : Type u} {SB : Type v}
    (π : CarrierBijection SA SB) : CarrierBijection SB SA where
  toFun := π.invFun
  invFun := π.toFun
  leftInv := π.rightInv
  rightInv := π.leftInv

end Dao.Core.WenSemantics.SituationOperator
