import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Boundaries

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Algebraic Differential Ring and Dual Numbers

**Main theorem.** `symDerivEqDualEval`: evaluating a symbolic ring expression on first-order dual numbers computes the exact pair `(eval e, eval (symDeriv e))` and commutes with substitution via the chain rule.

**Main theorem.** `diffDomainGuardBlocksZeroLn`: when zero does not satisfy `isPos`, `ln` applied to an expression evaluating to zero fails `DiffDomainValid`.

Constructive (`Init`-only) formalization of the `导` (algebraic derivation) operator:

1. **Constructive Commutative Ring & Derivation (`CommRingData`, `DiffRing`, `derivZero`, `derivNeg`):**
   Purely equational commutative-ring and Leibniz derivation axioms.
2. **First-Order Dual Numbers (`DualNumber`, `dualAdd`, `dualNeg`, `dualMul`, `dualChainRule`):**
   Exact first-order tangent algebra `R[ε]/(ε² = 0)` and compositional chain rule.
3. **Symbolic Expressions vs. Dual Evaluation (`RingExpr`, `symDerivRing`, `evalDualRing`,
   `symDerivEqDualEval`, `symDerivChainRule`):**
   Proves (`@[pillar P2 construction]`) that dual-number execution computes the
   exact pair `(eval e, eval (symDeriv e))` and commutes with substitution via the chain rule.
4. **Domain-Guarded Calculus (`GuardedDiffExpr`, `DiffDomainValid`, `diffDomainGuardBlocksZeroLn`):**
   Expressions with `inv` and `ln`, and a validity judgment that asks for a nonzero or positive
   argument. If zero does not count as positive, `ln` of an argument with value zero is not valid.
   No derivative is defined on these expressions.
-/

namespace Dao.Core.WenSemantics.DifferentialRing

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Boundaries

universe u

/-! ## 1. Constructive Commutative Ring & Leibniz Derivation -/

/-- Explicit `Init`-only commutative ring record over a carrier `R : Type u`. -/
structure CommRingData (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  addAssoc : ∀ a b c, add (add a b) c = add a (add b c)
  addComm : ∀ a b, add a b = add b a
  zeroAdd : ∀ a, add zero a = a
  addLeftNeg : ∀ a, add (neg a) a = zero
  mulAssoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mulComm : ∀ a b, mul a b = mul b a
  oneMul : ∀ a, mul one a = a
  leftDistrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Zero-axiom two-argument congruence helper. -/
private theorem congr2 {α : Type _} {β : Type _} {γ : Type _}
    (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ :=
  match ha, hb with
  | rfl, rfl => rfl

/-- Derived subtraction in `CommRingData`. -/
def CommRingData.sub {R : Type u} (rc : CommRingData R) (a b : R) : R :=
  rc.add a (rc.neg b)

theorem CommRingData.addZero {R : Type u} (rc : CommRingData R) (a : R) :
    rc.add a rc.zero = a :=
  (rc.addComm a rc.zero).trans (rc.zeroAdd a)

theorem CommRingData.addRightNeg {R : Type u} (rc : CommRingData R) (a : R) :
    rc.add a (rc.neg a) = rc.zero :=
  (rc.addComm a (rc.neg a)).trans (rc.addLeftNeg a)

theorem CommRingData.mulOne {R : Type u} (rc : CommRingData R) (a : R) :
    rc.mul a rc.one = a :=
  (rc.mulComm a rc.one).trans (rc.oneMul a)

theorem CommRingData.rightDistrib {R : Type u} (rc : CommRingData R) (a b c : R) :
    rc.mul (rc.add a b) c = rc.add (rc.mul a c) (rc.mul b c) :=
  (rc.mulComm (rc.add a b) c).trans
    ((rc.leftDistrib c a b).trans
      (congr2 rc.add (rc.mulComm c a) (rc.mulComm c b)))

theorem CommRingData.addLeftCancel {R : Type u} (rc : CommRingData R) {a b c : R}
    (h : rc.add a b = rc.add a c) : b = c :=
  have step1 : rc.add (rc.neg a) (rc.add a b) = rc.add (rc.neg a) (rc.add a c) :=
    congrArg (rc.add (rc.neg a)) h
  have lhsEq : rc.add (rc.neg a) (rc.add a b) = b :=
    (rc.addAssoc (rc.neg a) a b).symm.trans
      ((congrArg (fun z => rc.add z b) (rc.addLeftNeg a)).trans (rc.zeroAdd b))
  have rhsEq : rc.add (rc.neg a) (rc.add a c) = c :=
    (rc.addAssoc (rc.neg a) a c).symm.trans
      ((congrArg (fun z => rc.add z c) (rc.addLeftNeg a)).trans (rc.zeroAdd c))
  lhsEq.symm.trans (step1.trans rhsEq)

theorem CommRingData.zeroMul {R : Type u} (rc : CommRingData R) (a : R) :
    rc.mul rc.zero a = rc.zero :=
  have h1 : rc.add (rc.mul rc.zero a) (rc.mul rc.zero a) =
      rc.add (rc.mul rc.zero a) rc.zero :=
    (rc.rightDistrib rc.zero rc.zero a).symm.trans
      ((congrArg (fun z => rc.mul z a) (rc.zeroAdd rc.zero)).trans
        (rc.addZero (rc.mul rc.zero a)).symm)
  rc.addLeftCancel h1

theorem CommRingData.mulZero {R : Type u} (rc : CommRingData R) (a : R) :
    rc.mul a rc.zero = rc.zero :=
  (rc.mulComm a rc.zero).trans (rc.zeroMul a)

theorem CommRingData.negMul {R : Type u} (rc : CommRingData R) (a b : R) :
    rc.mul (rc.neg a) b = rc.neg (rc.mul a b) :=
  have hSum : rc.add (rc.mul a b) (rc.mul (rc.neg a) b) =
      rc.add (rc.mul a b) (rc.neg (rc.mul a b)) :=
    (rc.rightDistrib a (rc.neg a) b).symm.trans
      ((congrArg (fun z => rc.mul z b) (rc.addRightNeg a)).trans
        ((rc.zeroMul b).trans (rc.addRightNeg (rc.mul a b)).symm))
  rc.addLeftCancel hSum

/-- Constructive differential ring: a `CommRingData R` equipped with an additive Leibniz derivation. -/
structure DiffRing (R : Type u) where
  ring : CommRingData R
  deriv : R → R
  derivAdd : ∀ a b, deriv (ring.add a b) = ring.add (deriv a) (deriv b)
  derivLeibniz : ∀ a b, deriv (ring.mul a b) =
    ring.add (ring.mul (deriv a) b) (ring.mul a (deriv b))
  derivOne : deriv ring.one = ring.zero

/-- In any differential ring, `deriv 0 = 0` (`0` axioms). -/
theorem derivZero {R : Type u} (dr : DiffRing R) :
    dr.deriv dr.ring.zero = dr.ring.zero :=
  have h0 : dr.deriv dr.ring.zero = dr.ring.add (dr.deriv dr.ring.zero) (dr.deriv dr.ring.zero) :=
    (congrArg dr.deriv (dr.ring.zeroAdd dr.ring.zero).symm).trans
      (dr.derivAdd dr.ring.zero dr.ring.zero)
  have h1 : dr.ring.add (dr.deriv dr.ring.zero) dr.ring.zero =
      dr.ring.add (dr.deriv dr.ring.zero) (dr.deriv dr.ring.zero) :=
    (dr.ring.addZero (dr.deriv dr.ring.zero)).trans h0
  (dr.ring.addLeftCancel h1).symm

/-- In any differential ring, `deriv (-a) = -(deriv a)` (`0` axioms). -/
theorem derivNeg {R : Type u} (dr : DiffRing R) (a : R) :
    dr.deriv (dr.ring.neg a) = dr.ring.neg (dr.deriv a) :=
  have h0 : dr.ring.add (dr.deriv a) (dr.deriv (dr.ring.neg a)) =
      dr.ring.add (dr.deriv a) (dr.ring.neg (dr.deriv a)) :=
    (dr.derivAdd a (dr.ring.neg a)).symm.trans
      ((congrArg dr.deriv (dr.ring.addRightNeg a)).trans
        ((derivZero dr).trans (dr.ring.addRightNeg (dr.deriv a)).symm))
  dr.ring.addLeftCancel h0

/-! ## 2. First-Order Dual Numbers `DualNumber R` & Dual Chain Rule -/

/-- First-order dual number `(val, eps)` representing `val + eps * ε` with `ε² = 0`. -/
structure DualNumber (R : Type u) where
  val : R
  eps : R

def DualNumber.ext {R : Type u} {d₁ d₂ : DualNumber R}
    (hv : d₁.val = d₂.val) (he : d₁.eps = d₂.eps) : d₁ = d₂ :=
  match d₁, d₂ with
  | ⟨_, _⟩, ⟨_, _⟩ => congr2 DualNumber.mk hv he

def dualConst {R : Type u} (rc : CommRingData R) (c : R) : DualNumber R :=
  ⟨c, rc.zero⟩

def dualVar {R : Type u} (rc : CommRingData R) (x : R) : DualNumber R :=
  ⟨x, rc.one⟩

def dualAdd {R : Type u} (rc : CommRingData R) (a b : DualNumber R) : DualNumber R :=
  ⟨rc.add a.val b.val, rc.add a.eps b.eps⟩

def dualNeg {R : Type u} (rc : CommRingData R) (a : DualNumber R) : DualNumber R :=
  ⟨rc.neg a.val, rc.neg a.eps⟩

def dualMul {R : Type u} (rc : CommRingData R) (a b : DualNumber R) : DualNumber R :=
  ⟨rc.mul a.val b.val, rc.add (rc.mul a.eps b.val) (rc.mul a.val b.eps)⟩

/-- Tangent pushforward `(val, deriv)` applied to an incoming dual tangent `(x, dx)`. -/
def dualPush {R : Type u} (rc : CommRingData R) (val deriv dx : R) : DualNumber R :=
  ⟨val, rc.mul deriv dx⟩

/-- **Dual Chain Rule (`dualChainRule`, `0` axioms):**
composing two first-order dual pushforwards `(f_val, f_der) ∘ (g_val, g_der)` multiplies
their derivatives `(f_der * g_der) * dx`. -/
theorem dualChainRule {R : Type u} (rc : CommRingData R)
    (fVal fDer gVal gDer dx : R) :
    let gDual := dualPush rc gVal gDer dx
    let compDual := dualPush rc fVal fDer gDual.eps
    compDual = dualPush rc fVal (rc.mul fDer gDer) dx :=
  DualNumber.ext rfl (rc.mulAssoc fDer gDer dx).symm

/-! ## 3. Symbolic Differentiation (`RingExpr`) vs. Dual Evaluation -/

/-- Symbolic commutative-ring expression AST parameterized by variable index `Nat`. -/
inductive RingExpr (R : Type u) where
  | const : R → RingExpr R
  | var : Nat → RingExpr R
  | add : RingExpr R → RingExpr R → RingExpr R
  | neg : RingExpr R → RingExpr R
  | mul : RingExpr R → RingExpr R → RingExpr R

/-- Evaluate a `RingExpr` in a `CommRingData R` under environment `env : Nat → R`. -/
def evalRing {R : Type u} (rc : CommRingData R) (env : Nat → R) : RingExpr R → R
  | .const c => c
  | .var i => env i
  | .add a b => rc.add (evalRing rc env a) (evalRing rc env b)
  | .neg a => rc.neg (evalRing rc env a)
  | .mul a b => rc.mul (evalRing rc env a) (evalRing rc env b)

/-- Indicator of target variable `target` in `CommRingData R`. -/
def varDelta {R : Type u} (rc : CommRingData R) (target i : Nat) : R :=
  match Nat.beq i target with
  | true => rc.one
  | false => rc.zero

/-- Symbolic partial derivative operator `导_target` on `RingExpr R`. -/
def symDerivRing {R : Type u} (rc : CommRingData R) (target : Nat) : RingExpr R → RingExpr R
  | .const _ => .const rc.zero
  | .var i => .const (varDelta rc target i)
  | .add a b => .add (symDerivRing rc target a) (symDerivRing rc target b)
  | .neg a => .neg (symDerivRing rc target a)
  | .mul a b => .add (.mul (symDerivRing rc target a) b) (.mul a (symDerivRing rc target b))

/-- Forward-mode dual-number evaluation of `RingExpr R` wrt variable `target`. -/
def evalDualRing {R : Type u} (rc : CommRingData R) (target : Nat) (env : Nat → R) :
    RingExpr R → DualNumber R
  | .const c => ⟨c, rc.zero⟩
  | .var i => ⟨env i, varDelta rc target i⟩
  | .add a b => dualAdd rc (evalDualRing rc target env a) (evalDualRing rc target env b)
  | .neg a => dualNeg rc (evalDualRing rc target env a)
  | .mul a b => dualMul rc (evalDualRing rc target env a) (evalDualRing rc target env b)

/-- **Symbolic Derivation = Dual-Number Evaluation (`symDerivEqDualEval`, P2 construction, `0` axioms):**
for every `RingExpr R`, forward-mode dual evaluation produces identically `(evalRing e, evalRing (symDerivRing e))`. -/
@[pillar P2 construction]
theorem symDerivEqDualEval {R : Type u} (rc : CommRingData R) (target : Nat) (env : Nat → R) :
    ∀ e : RingExpr R,
      evalDualRing rc target env e =
        ⟨evalRing rc env e, evalRing rc env (symDerivRing rc target e)⟩
  | .const _ => rfl
  | .var _ => rfl
  | .add a b =>
    let iha := symDerivEqDualEval rc target env a
    let ihb := symDerivEqDualEval rc target env b
    congr2 (dualAdd rc) iha ihb
  | .neg a =>
    let iha := symDerivEqDualEval rc target env a
    congrArg (dualNeg rc) iha
  | .mul a b =>
    let iha := symDerivEqDualEval rc target env a
    let ihb := symDerivEqDualEval rc target env b
    congr2 (dualMul rc) iha ihb

/-- Capture-avoiding substitution of `sub` for variable `target` inside `RingExpr R`. -/
def substRing {R : Type u} (target : Nat) (sub : RingExpr R) : RingExpr R → RingExpr R
  | .const c => .const c
  | .var i =>
    match Nat.beq i target with
    | true => sub
    | false => .var i
  | .add a b => .add (substRing target sub a) (substRing target sub b)
  | .neg a => .neg (substRing target sub a)
  | .mul a b => .mul (substRing target sub a) (substRing target sub b)

/-- Updated variable environment setting `target ↦ v`. -/
def updateEnv {R : Type u} (env : Nat → R) (target : Nat) (v : R) (i : Nat) : R :=
  match Nat.beq i target with
  | true => v
  | false => env i

theorem evalSubstRing {R : Type u} (rc : CommRingData R) (target : Nat)
    (sub : RingExpr R) (env : Nat → R) :
    ∀ e : RingExpr R,
      evalRing rc env (substRing target sub e) =
        evalRing rc (updateEnv env target (evalRing rc env sub)) e
  | .const _ => rfl
  | .var i => by
    dsimp only [substRing, evalRing, updateEnv]
    cases Nat.beq i target <;> rfl
  | .add a b =>
    congr2 rc.add (evalSubstRing rc target sub env a) (evalSubstRing rc target sub env b)
  | .neg a =>
    congrArg rc.neg (evalSubstRing rc target sub env a)
  | .mul a b =>
    congr2 rc.mul (evalSubstRing rc target sub env a) (evalSubstRing rc target sub env b)

/-- **Symbolic Chain Rule (`symDerivChainRule`, `0` axioms):**
symbolic differentiation of `e[target := sub]` equals the derivative of `e` evaluated at `sub`
multiplied by the derivative of `sub`. -/
theorem symDerivChainRule {R : Type u} (rc : CommRingData R) (target : Nat)
    (sub : RingExpr R) (env : Nat → R) :
    ∀ e : RingExpr R,
      evalRing rc env (symDerivRing rc target (substRing target sub e)) =
        rc.mul
          (evalRing rc (updateEnv env target (evalRing rc env sub)) (symDerivRing rc target e))
          (evalRing rc env (symDerivRing rc target sub))
  | .const _ => (rc.zeroMul (evalRing rc env (symDerivRing rc target sub))).symm
  | .var i => by
    dsimp only [substRing, symDerivRing, evalRing, varDelta]
    cases h : Nat.beq i target with
    | true =>
      dsimp only
      exact (rc.oneMul _).symm
    | false =>
      dsimp only [symDerivRing, evalRing, varDelta]
      rw [h]
      exact (rc.zeroMul _).symm
  | .add a b =>
    let iha := symDerivChainRule rc target sub env a
    let ihb := symDerivChainRule rc target sub env b
    (congr2 rc.add iha ihb).trans
      (rc.rightDistrib
        (evalRing rc (updateEnv env target (evalRing rc env sub)) (symDerivRing rc target a))
        (evalRing rc (updateEnv env target (evalRing rc env sub)) (symDerivRing rc target b))
        (evalRing rc env (symDerivRing rc target sub))).symm
  | .neg a =>
    let iha := symDerivChainRule rc target sub env a
    (congrArg rc.neg iha).trans (rc.negMul _ _).symm
  | .mul a b =>
    let g' := evalRing rc env (symDerivRing rc target sub)
    let env' := updateEnv env target (evalRing rc env sub)
    let va := evalRing rc env' a
    let vb := evalRing rc env' b
    let da := evalRing rc env' (symDerivRing rc target a)
    let db := evalRing rc env' (symDerivRing rc target b)
    let haVal := evalSubstRing rc target sub env a
    let hbVal := evalSubstRing rc target sub env b
    let haDer := symDerivChainRule rc target sub env a
    let ihb := symDerivChainRule rc target sub env b
    have term1 :
        rc.mul (evalRing rc env (symDerivRing rc target (substRing target sub a)))
          (evalRing rc env (substRing target sub b)) =
        rc.mul (rc.mul da vb) g' :=
      have step0 : rc.mul (evalRing rc env (symDerivRing rc target (substRing target sub a)))
          (evalRing rc env (substRing target sub b)) = rc.mul (rc.mul da g') vb :=
        congr2 rc.mul haDer hbVal
      have step1 : rc.mul (rc.mul da g') vb = rc.mul da (rc.mul g' vb) := rc.mulAssoc da g' vb
      have step2 : rc.mul da (rc.mul g' vb) = rc.mul da (rc.mul vb g') :=
        congrArg (rc.mul da) (rc.mulComm g' vb)
      have step3 : rc.mul da (rc.mul vb g') = rc.mul (rc.mul da vb) g' :=
        (rc.mulAssoc da vb g').symm
      step0.trans (step1.trans (step2.trans step3))
    have term2 :
        rc.mul (evalRing rc env (substRing target sub a))
          (evalRing rc env (symDerivRing rc target (substRing target sub b))) =
        rc.mul (rc.mul va db) g' :=
      have step0 : rc.mul (evalRing rc env (substRing target sub a))
          (evalRing rc env (symDerivRing rc target (substRing target sub b))) =
          rc.mul va (rc.mul db g') :=
        congr2 rc.mul haVal ihb
      step0.trans (rc.mulAssoc va db g').symm
    (congr2 rc.add term1 term2).trans (rc.rightDistrib (rc.mul da vb) (rc.mul va db) g').symm

/-! ## 4. Domain-Guarded Extended Calculus & Zero-`ln` Obstruction -/

/-- Extended differential expression syntax carrying partial operators `inv` (`⁻¹`) and `ln`. -/
inductive GuardedDiffExpr (R : Type u) where
  | const : R → GuardedDiffExpr R
  | add : GuardedDiffExpr R → GuardedDiffExpr R → GuardedDiffExpr R
  | mul : GuardedDiffExpr R → GuardedDiffExpr R → GuardedDiffExpr R
  | inv : GuardedDiffExpr R → GuardedDiffExpr R
  | exp : GuardedDiffExpr R → GuardedDiffExpr R
  | ln : GuardedDiffExpr R → GuardedDiffExpr R

/-- Inductive domain-validity judgment parameterized by nonzero/positivity witnesses and a valuation. -/
inductive DiffDomainValid {R : Type u} (isNz isPos : R → Prop) (val : GuardedDiffExpr R → R) :
    GuardedDiffExpr R → Prop where
  | const (c : R) : DiffDomainValid isNz isPos val (.const c)
  | add {a b : GuardedDiffExpr R} :
      DiffDomainValid isNz isPos val a →
      DiffDomainValid isNz isPos val b →
      DiffDomainValid isNz isPos val (.add a b)
  | mul {a b : GuardedDiffExpr R} :
      DiffDomainValid isNz isPos val a →
      DiffDomainValid isNz isPos val b →
      DiffDomainValid isNz isPos val (.mul a b)
  | inv {a : GuardedDiffExpr R} :
      DiffDomainValid isNz isPos val a →
      isNz (val a) →
      DiffDomainValid isNz isPos val (.inv a)
  | exp {a : GuardedDiffExpr R} :
      DiffDomainValid isNz isPos val a →
      DiffDomainValid isNz isPos val (.exp a)
  | ln {a : GuardedDiffExpr R} :
      DiffDomainValid isNz isPos val a →
      isPos (val a) →
      DiffDomainValid isNz isPos val (.ln a)

/-- **Domain Guard Obstruction (`diffDomainGuardBlocksZeroLn`, P1 obstruction, `0` axioms):**
if zero does not satisfy `isPos`, then `ln arg` is not `DiffDomainValid` when `arg` has value zero.
Other non-positive values and derivatives are not treated here. -/
@[pillar P1 obstruction]
theorem diffDomainGuardBlocksZeroLn {R : Type u} (rc : CommRingData R)
    (isNz isPos : R → Prop) (val : GuardedDiffExpr R → R)
    (hNotPosZero : ¬ isPos rc.zero)
    (arg : GuardedDiffExpr R) (hArgZero : val arg = rc.zero) :
    ¬ DiffDomainValid isNz isPos val (.ln arg) := by
  intro hValid
  cases hValid with
  | ln _ hPos =>
    exact hNotPosZero (Eq.ndrec hPos hArgZero)

/-- Explicit inverse-at-zero counterpart: `inv arg` is blocked whenever `val arg = rc.zero`
and `¬ isNz rc.zero` (`0` axioms). -/
theorem diffDomainGuardBlocksZeroInv {R : Type u} (rc : CommRingData R)
    (isNz isPos : R → Prop) (val : GuardedDiffExpr R → R)
    (hNotNzZero : ¬ isNz rc.zero)
    (arg : GuardedDiffExpr R) (hArgZero : val arg = rc.zero) :
    ¬ DiffDomainValid isNz isPos val (.inv arg) := by
  intro hValid
  cases hValid with
  | inv _ hNz =>
    exact hNotNzZero (Eq.ndrec hNz hArgZero)

/-- Zero is not a positive natural number. -/
theorem natPosRejectsZero : ¬ (0 < (0 : Nat)) :=
  Nat.lt_irrefl 0

end Dao.Core.WenSemantics.DifferentialRing
