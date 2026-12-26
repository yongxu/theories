import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Heyting Coproduct Independence & Universal Property

**Main theorem.** `coproductUniversalIff`: a map out of `Sum α β` agrees pointwise with
`sumElim f g` if and only if it agrees with `f` on `.inl` and with `g` on `.inr`.

**Proved inside this model:** Five-element Heyting algebra `HeytingFive`, `IpcFormula`, `IpcProof`, non-definability of disjunction from `{⊥, ⊤, ∧, →, ¬}`, and pointwise coproduct universal property `coproductUniversalIff`.

**External assumptions & scope:** Propositional IPC fragment only; no classical LEM or full predicate logic completeness.
-/

namespace Dao.Core.Structure.HeytingCoproduct

open Dao.Core.Kernel.Arithmetic

universe u v w z u₁ v₁

/-! ## 1. Coproduct `分` Independence (`HeytingFive`) & Universal Property -/

/-- Five-element Heyting algebra of upward-closed subsets of the V-poset `w₀ < w₁, w₀ < w₂`:
`bot = ∅`, `left = {w₁}`, `right = {w₂}`, `mid = {w₁, w₂}`, `top = {w₀, w₁, w₂}`. -/
inductive HeytingFive where
  | bot
  | left
  | right
  | mid
  | top

/-- Partial order on `HeytingFive` (exhaustive, zero wildcard arms). -/
def HeytingFive.le : HeytingFive → HeytingFive → Prop
  | .bot, .bot => True
  | .bot, .left => True
  | .bot, .right => True
  | .bot, .mid => True
  | .bot, .top => True
  | .left, .bot => False
  | .left, .left => True
  | .left, .right => False
  | .left, .mid => True
  | .left, .top => True
  | .right, .bot => False
  | .right, .left => False
  | .right, .right => True
  | .right, .mid => True
  | .right, .top => True
  | .mid, .bot => False
  | .mid, .left => False
  | .mid, .right => False
  | .mid, .mid => True
  | .mid, .top => True
  | .top, .bot => False
  | .top, .left => False
  | .top, .right => False
  | .top, .mid => False
  | .top, .top => True

/-- Lattice meet (`合` / `∧`) on `HeytingFive`. -/
def HeytingFive.meet : HeytingFive → HeytingFive → HeytingFive
  | .bot, .bot => .bot
  | .bot, .left => .bot
  | .bot, .right => .bot
  | .bot, .mid => .bot
  | .bot, .top => .bot
  | .left, .bot => .bot
  | .left, .left => .left
  | .left, .right => .bot
  | .left, .mid => .left
  | .left, .top => .left
  | .right, .bot => .bot
  | .right, .left => .bot
  | .right, .right => .right
  | .right, .mid => .right
  | .right, .top => .right
  | .mid, .bot => .bot
  | .mid, .left => .left
  | .mid, .right => .right
  | .mid, .mid => .mid
  | .mid, .top => .mid
  | .top, .bot => .bot
  | .top, .left => .left
  | .top, .right => .right
  | .top, .mid => .mid
  | .top, .top => .top

/-- Lattice join (`分` / `∨`) on `HeytingFive`. -/
def HeytingFive.join : HeytingFive → HeytingFive → HeytingFive
  | .bot, .bot => .bot
  | .bot, .left => .left
  | .bot, .right => .right
  | .bot, .mid => .mid
  | .bot, .top => .top
  | .left, .bot => .left
  | .left, .left => .left
  | .left, .right => .mid
  | .left, .mid => .mid
  | .left, .top => .top
  | .right, .bot => .right
  | .right, .left => .mid
  | .right, .right => .right
  | .right, .mid => .mid
  | .right, .top => .top
  | .mid, .bot => .mid
  | .mid, .left => .mid
  | .mid, .right => .mid
  | .mid, .mid => .mid
  | .mid, .top => .top
  | .top, .bot => .top
  | .top, .left => .top
  | .top, .right => .top
  | .top, .mid => .top
  | .top, .top => .top

/-- Heyting residual implication (`→`) on `HeytingFive`. -/
def HeytingFive.imp : HeytingFive → HeytingFive → HeytingFive
  | .bot, .bot => .top
  | .bot, .left => .top
  | .bot, .right => .top
  | .bot, .mid => .top
  | .bot, .top => .top
  | .left, .bot => .right
  | .left, .left => .top
  | .left, .right => .right
  | .left, .mid => .top
  | .left, .top => .top
  | .right, .bot => .left
  | .right, .left => .left
  | .right, .right => .top
  | .right, .mid => .top
  | .right, .top => .top
  | .mid, .bot => .bot
  | .mid, .left => .left
  | .mid, .right => .right
  | .mid, .mid => .top
  | .mid, .top => .top
  | .top, .bot => .bot
  | .top, .left => .left
  | .top, .right => .right
  | .top, .mid => .mid
  | .top, .top => .top

/-- Heyting pseudo-complement (`非` / `¬x := x → ⊥`) on `HeytingFive`. -/
def HeytingFive.neg (x : HeytingFive) : HeytingFive :=
  HeytingFive.imp x .bot

theorem heytingFiveLeRefl : ∀ x : HeytingFive, HeytingFive.le x x
  | .bot => trivial
  | .left => trivial
  | .right => trivial
  | .mid => trivial
  | .top => trivial

theorem heytingFiveLeTrans (x y z : HeytingFive) :
    HeytingFive.le x y → HeytingFive.le y z → HeytingFive.le x z := by
  cases x <;> cases y <;> cases z <;> intro h1 h2 <;>
    first | exact trivial | exact False.elim h1 | exact False.elim h2

theorem heytingFiveLeAntisymm (x y : HeytingFive) :
    HeytingFive.le x y → HeytingFive.le y x → x = y := by
  cases x <;> cases y <;> intro h1 h2 <;>
    first | rfl | exact False.elim h1 | exact False.elim h2

theorem heytingFiveBotLe : ∀ x : HeytingFive, HeytingFive.le .bot x
  | .bot => trivial
  | .left => trivial
  | .right => trivial
  | .mid => trivial
  | .top => trivial

theorem heytingFiveLeTop : ∀ x : HeytingFive, HeytingFive.le x .top
  | .bot => trivial
  | .left => trivial
  | .right => trivial
  | .mid => trivial
  | .top => trivial

theorem heytingFiveMeetComm (x y : HeytingFive) :
    HeytingFive.meet x y = HeytingFive.meet y x := by
  cases x <;> cases y <;> rfl

theorem heytingFiveMeetIdem : ∀ x : HeytingFive, HeytingFive.meet x x = x
  | .bot => rfl
  | .left => rfl
  | .right => rfl
  | .mid => rfl
  | .top => rfl

theorem heytingFiveMeetTopRight : ∀ x : HeytingFive, HeytingFive.meet x .top = x
  | .bot => rfl
  | .left => rfl
  | .right => rfl
  | .mid => rfl
  | .top => rfl

theorem heytingFiveMeetLeL (x y : HeytingFive) :
    HeytingFive.le (HeytingFive.meet x y) x := by
  cases x <;> cases y <;> exact trivial

theorem heytingFiveMeetLeR (x y : HeytingFive) :
    HeytingFive.le (HeytingFive.meet x y) y := by
  cases x <;> cases y <;> exact trivial

theorem heytingFiveMeetUniv (x y z : HeytingFive) :
    HeytingFive.le z (HeytingFive.meet x y) ↔
      HeytingFive.le z x ∧ HeytingFive.le z y := by
  cases x <;> cases y <;> cases z <;>
    constructor <;> intro h <;>
    first
      | exact trivial
      | exact ⟨trivial, trivial⟩
      | exact False.elim h
      | exact False.elim h.1
      | exact False.elim h.2

theorem heytingFiveLeJoinL (x y : HeytingFive) :
    HeytingFive.le x (HeytingFive.join x y) := by
  cases x <;> cases y <;> exact trivial

theorem heytingFiveLeJoinR (x y : HeytingFive) :
    HeytingFive.le y (HeytingFive.join x y) := by
  cases x <;> cases y <;> exact trivial

theorem heytingFiveJoinUniv (x y z : HeytingFive) :
    HeytingFive.le (HeytingFive.join x y) z ↔
      HeytingFive.le x z ∧ HeytingFive.le y z := by
  cases x <;> cases y <;> cases z <;>
    constructor <;> intro h <;>
    first
      | exact trivial
      | exact ⟨trivial, trivial⟩
      | exact False.elim h
      | exact False.elim h.1
      | exact False.elim h.2

/-- **Heyting Residual Adjunction (`heytingFiveAdjunction`, `0` axioms):**
`z ∧ x ≤ y ↔ z ≤ (x → y)` across all `125` triples of `HeytingFive`. -/
theorem heytingFiveAdjunction (x y z : HeytingFive) :
    HeytingFive.le (HeytingFive.meet z x) y ↔
      HeytingFive.le z (HeytingFive.imp x y) := by
  cases x <;> cases y <;> cases z <;>
    exact ⟨fun h => h, fun h => h⟩

private theorem heytingFiveOrElim {g a b c : HeytingFive}
    (hOr : HeytingFive.le g (HeytingFive.join a b))
    (hL : HeytingFive.le (HeytingFive.meet a g) c)
    (hR : HeytingFive.le (HeytingFive.meet b g) c) :
    HeytingFive.le g c :=
  have hA : HeytingFive.le a (HeytingFive.imp g c) :=
    (heytingFiveAdjunction g c a).mp hL
  have hB : HeytingFive.le b (HeytingFive.imp g c) :=
    (heytingFiveAdjunction g c b).mp hR
  have hAB : HeytingFive.le (HeytingFive.join a b) (HeytingFive.imp g c) :=
    (heytingFiveJoinUniv a b (HeytingFive.imp g c)).mpr ⟨hA, hB⟩
  have hGImp : HeytingFive.le g (HeytingFive.imp g c) :=
    heytingFiveLeTrans g (HeytingFive.join a b) (HeytingFive.imp g c) hOr hAB
  have hMeetGG : HeytingFive.le (HeytingFive.meet g g) c :=
    (heytingFiveAdjunction g c g).mpr hGImp
  (heytingFiveMeetIdem g) ▸ hMeetGG

/-- Full Intuitionistic Propositional Calculus (`IPC`) formula syntax. -/
inductive IpcFormula where
  | var (idx : Nat)
  | bot
  | top
  | and (lhs rhs : IpcFormula)
  | or (lhs rhs : IpcFormula)
  | imp (lhs rhs : IpcFormula)
  | neg (body : IpcFormula)

/-- Semantic evaluation of `IpcFormula` in `HeytingFive`. -/
def evalIpc (env : Nat → HeytingFive) : IpcFormula → HeytingFive
  | .var idx => env idx
  | .bot => .bot
  | .top => .top
  | .and lhs rhs => HeytingFive.meet (evalIpc env lhs) (evalIpc env rhs)
  | .or lhs rhs => HeytingFive.join (evalIpc env lhs) (evalIpc env rhs)
  | .imp lhs rhs => HeytingFive.imp (evalIpc env lhs) (evalIpc env rhs)
  | .neg body => HeytingFive.neg (evalIpc env body)

/-- Context conjunction valuation in `HeytingFive`. -/
def evalIpcCtx (env : Nat → HeytingFive) : List IpcFormula → HeytingFive
  | [] => .top
  | φ :: rest => HeytingFive.meet (evalIpc env φ) (evalIpcCtx env rest)

/-- Gentzen natural deduction derivation system for Intuitionistic Propositional Calculus (`IPC`). -/
inductive IpcProof : List IpcFormula → IpcFormula → Prop where
  | axHead {φ : IpcFormula} {Γ : List IpcFormula} :
      IpcProof (φ :: Γ) φ
  | axTail {φ ψ : IpcFormula} {Γ : List IpcFormula} :
      IpcProof Γ φ → IpcProof (ψ :: Γ) φ
  | topIntro {Γ : List IpcFormula} :
      IpcProof Γ .top
  | botElim {Γ : List IpcFormula} {φ : IpcFormula} :
      IpcProof Γ .bot → IpcProof Γ φ
  | andIntro {Γ : List IpcFormula} {φ ψ : IpcFormula} :
      IpcProof Γ φ → IpcProof Γ ψ → IpcProof Γ (.and φ ψ)
  | andElimL {Γ : List IpcFormula} {φ ψ : IpcFormula} :
      IpcProof Γ (.and φ ψ) → IpcProof Γ φ
  | andElimR {Γ : List IpcFormula} {φ ψ : IpcFormula} :
      IpcProof Γ (.and φ ψ) → IpcProof Γ ψ
  | orIntroL {Γ : List IpcFormula} {φ ψ : IpcFormula} :
      IpcProof Γ φ → IpcProof Γ (.or φ ψ)
  | orIntroR {Γ : List IpcFormula} {φ ψ : IpcFormula} :
      IpcProof Γ ψ → IpcProof Γ (.or φ ψ)
  | orElim {Γ : List IpcFormula} {φ ψ χ : IpcFormula} :
      IpcProof Γ (.or φ ψ) → IpcProof (φ :: Γ) χ → IpcProof (ψ :: Γ) χ → IpcProof Γ χ
  | impIntro {Γ : List IpcFormula} {φ ψ : IpcFormula} :
      IpcProof (φ :: Γ) ψ → IpcProof Γ (.imp φ ψ)
  | impElim {Γ : List IpcFormula} {φ ψ : IpcFormula} :
      IpcProof Γ (.imp φ ψ) → IpcProof Γ φ → IpcProof Γ ψ
  | negIntro {Γ : List IpcFormula} {φ : IpcFormula} :
      IpcProof (φ :: Γ) .bot → IpcProof Γ (.neg φ)
  | negElim {Γ : List IpcFormula} {φ : IpcFormula} :
      IpcProof Γ (.neg φ) → IpcProof Γ φ → IpcProof Γ .bot

/-- **Intuitionistic Natural Deduction Soundness (`intuitionisticDeductionSound`, `0` axioms):**
Every `IPC` derivation `Γ ⊢ φ` holds under every valuation into `HeytingFive`. -/
theorem intuitionisticDeductionSound {Γ : List IpcFormula} {φ : IpcFormula}
    (hProof : IpcProof Γ φ) (env : Nat → HeytingFive) :
    HeytingFive.le (evalIpcCtx env Γ) (evalIpc env φ) :=
  IpcProof.rec
    (motive := fun Γ φ _ => HeytingFive.le (evalIpcCtx env Γ) (evalIpc env φ))
    (fun {φ Γ} =>
      heytingFiveMeetLeL (evalIpc env φ) (evalIpcCtx env Γ))
    (fun {φ ψ Γ} _ ih =>
      heytingFiveLeTrans
        (HeytingFive.meet (evalIpc env ψ) (evalIpcCtx env Γ))
        (evalIpcCtx env Γ)
        (evalIpc env φ)
        (heytingFiveMeetLeR (evalIpc env ψ) (evalIpcCtx env Γ))
        ih)
    (fun {Γ} =>
      heytingFiveLeTop (evalIpcCtx env Γ))
    (fun {Γ φ} _ ih =>
      heytingFiveLeTrans (evalIpcCtx env Γ) .bot (evalIpc env φ) ih (heytingFiveBotLe (evalIpc env φ)))
    (fun {Γ φ ψ} _ _ ihL ihR =>
      (heytingFiveMeetUniv (evalIpc env φ) (evalIpc env ψ) (evalIpcCtx env Γ)).mpr ⟨ihL, ihR⟩)
    (fun {Γ φ ψ} _ ih =>
      ((heytingFiveMeetUniv (evalIpc env φ) (evalIpc env ψ) (evalIpcCtx env Γ)).mp ih).1)
    (fun {Γ φ ψ} _ ih =>
      ((heytingFiveMeetUniv (evalIpc env φ) (evalIpc env ψ) (evalIpcCtx env Γ)).mp ih).2)
    (fun {Γ φ ψ} _ ih =>
      heytingFiveLeTrans
        (evalIpcCtx env Γ) (evalIpc env φ) (HeytingFive.join (evalIpc env φ) (evalIpc env ψ))
        ih (heytingFiveLeJoinL (evalIpc env φ) (evalIpc env ψ)))
    (fun {Γ φ ψ} _ ih =>
      heytingFiveLeTrans
        (evalIpcCtx env Γ) (evalIpc env ψ) (HeytingFive.join (evalIpc env φ) (evalIpc env ψ))
        ih (heytingFiveLeJoinR (evalIpc env φ) (evalIpc env ψ)))
    (fun {_Γ _φ _ψ _χ} _ _ _ ihOr ihL ihR =>
      heytingFiveOrElim ihOr ihL ihR)
    (fun {Γ φ ψ} _ ih =>
      have ihUnf : HeytingFive.le (HeytingFive.meet (evalIpc env φ) (evalIpcCtx env Γ)) (evalIpc env ψ) := ih
      have hComm : HeytingFive.le (HeytingFive.meet (evalIpcCtx env Γ) (evalIpc env φ)) (evalIpc env ψ) :=
        (heytingFiveMeetComm (evalIpc env φ) (evalIpcCtx env Γ)) ▸ ihUnf
      (heytingFiveAdjunction (evalIpc env φ) (evalIpc env ψ) (evalIpcCtx env Γ)).mp hComm)
    (fun {Γ φ ψ} _ _ ihImp ihArg =>
      have hMeet : HeytingFive.le (HeytingFive.meet (evalIpcCtx env Γ) (evalIpc env φ)) (evalIpc env ψ) :=
        (heytingFiveAdjunction (evalIpc env φ) (evalIpc env ψ) (evalIpcCtx env Γ)).mpr ihImp
      have hPair : HeytingFive.le (evalIpcCtx env Γ) (HeytingFive.meet (evalIpcCtx env Γ) (evalIpc env φ)) :=
        (heytingFiveMeetUniv (evalIpcCtx env Γ) (evalIpc env φ) (evalIpcCtx env Γ)).mpr
          ⟨heytingFiveLeRefl (evalIpcCtx env Γ), ihArg⟩
      heytingFiveLeTrans
        (evalIpcCtx env Γ) (HeytingFive.meet (evalIpcCtx env Γ) (evalIpc env φ)) (evalIpc env ψ)
        hPair hMeet)
    (fun {Γ φ} _ ih =>
      have ihUnf : HeytingFive.le (HeytingFive.meet (evalIpc env φ) (evalIpcCtx env Γ)) .bot := ih
      have hComm : HeytingFive.le (HeytingFive.meet (evalIpcCtx env Γ) (evalIpc env φ)) .bot :=
        (heytingFiveMeetComm (evalIpc env φ) (evalIpcCtx env Γ)) ▸ ihUnf
      (heytingFiveAdjunction (evalIpc env φ) .bot (evalIpcCtx env Γ)).mp hComm)
    (fun {Γ φ} _ _ ihNeg ihArg =>
      have hMeet : HeytingFive.le (HeytingFive.meet (evalIpcCtx env Γ) (evalIpc env φ)) .bot :=
        (heytingFiveAdjunction (evalIpc env φ) .bot (evalIpcCtx env Γ)).mpr ihNeg
      have hPair : HeytingFive.le (evalIpcCtx env Γ) (HeytingFive.meet (evalIpcCtx env Γ) (evalIpc env φ)) :=
        (heytingFiveMeetUniv (evalIpcCtx env Γ) (evalIpc env φ) (evalIpcCtx env Γ)).mpr
          ⟨heytingFiveLeRefl (evalIpcCtx env Γ), ihArg⟩
      heytingFiveLeTrans
        (evalIpcCtx env Γ) (HeytingFive.meet (evalIpcCtx env Γ) (evalIpc env φ)) .bot
        hPair hMeet)
    hProof

/-- The 4-element regular subalgebra `S = {bot, left, right, top} = HeytingFive \ {mid}`. -/
def HeytingFive.inRegularFour : HeytingFive → Prop
  | .bot => True
  | .left => True
  | .right => True
  | .mid => False
  | .top => True

/-- Predicate characterizing formulas built strictly from `{var, ⊥, ⊤, ∧, →, ¬}` (zero `∨`/`分`). -/
def IpcFormula.disjunctionFree : IpcFormula → Prop
  | .var _idx => True
  | .bot => True
  | .top => True
  | .and lhs rhs => lhs.disjunctionFree ∧ rhs.disjunctionFree
  | .or _lhs _rhs => False
  | .imp lhs rhs => lhs.disjunctionFree ∧ rhs.disjunctionFree
  | .neg body => body.disjunctionFree

theorem regularFourClosedMeet (x y : HeytingFive) :
    x.inRegularFour → y.inRegularFour → (HeytingFive.meet x y).inRegularFour := by
  cases x <;> cases y <;> intro hx hy <;>
    first | exact trivial | exact False.elim hx | exact False.elim hy

theorem regularFourClosedImp (x y : HeytingFive) :
    x.inRegularFour → y.inRegularFour → (HeytingFive.imp x y).inRegularFour := by
  cases x <;> cases y <;> intro hx hy <;>
    first | exact trivial | exact False.elim hx | exact False.elim hy

theorem regularFourClosedNeg (x : HeytingFive) (hx : x.inRegularFour) :
    (HeytingFive.neg x).inRegularFour :=
  regularFourClosedImp x .bot hx trivial

theorem disjunctionFreeStaysInRegularFour (env : Nat → HeytingFive)
    (hEnv : ∀ n : Nat, (env n).inRegularFour) :
    ∀ φ : IpcFormula, φ.disjunctionFree → (evalIpc env φ).inRegularFour
  | .var idx, _ => hEnv idx
  | .bot, _ => trivial
  | .top, _ => trivial
  | .and lhs rhs, ⟨hL, hR⟩ =>
    regularFourClosedMeet _ _
      (disjunctionFreeStaysInRegularFour env hEnv lhs hL)
      (disjunctionFreeStaysInRegularFour env hEnv rhs hR)
  | .or _lhs _rhs, hFalse => False.elim hFalse
  | .imp lhs rhs, ⟨hL, hR⟩ =>
    regularFourClosedImp _ _
      (disjunctionFreeStaysInRegularFour env hEnv lhs hL)
      (disjunctionFreeStaysInRegularFour env hEnv rhs hR)
  | .neg body, hBody =>
    regularFourClosedNeg _ (disjunctionFreeStaysInRegularFour env hEnv body hBody)

/-- Separating valuation assigning variable `0 ↦ left` and every other variable `↦ right`. -/
def envLeftRight : Nat → HeytingFive
  | 0 => .left
  | Nat.succ _n => .right

private theorem envLeftRightInRegularFour : ∀ n : Nat, (envLeftRight n).inRegularFour
  | 0 => trivial
  | Nat.succ _n => trivial

/-- **Coproduct `分` Independence Theorem (`coproductNotDefinableFromNegAndProd`, `0` axioms):**
No formula built from `{⊥, ⊤, ∧, →, ¬}` (in particular no combination of `非` and `合`) can
define constructive disjunction / coproduct `分` across Heyting algebras. -/
theorem coproductNotDefinableFromNegAndProd :
    ¬ ∃ φ : IpcFormula,
      φ.disjunctionFree ∧
      ∀ env : Nat → HeytingFive,
        evalIpc env φ = evalIpc env (.or (.var 0) (.var 1)) := by
  intro ⟨φ, hFree, hEq⟩
  have hIn : (evalIpc envLeftRight φ).inRegularFour :=
    disjunctionFreeStaysInRegularFour envLeftRight envLeftRightInRegularFour φ hFree
  have hMid : evalIpc envLeftRight φ = .mid := hEq envLeftRight
  have hFalse : HeytingFive.mid.inRegularFour := hMid ▸ hIn
  exact hFalse

/-- **Syntactic IPC Non-Derivability Corollary (`coproductNotDerivableInIpcFromNegAndProd`, `0` axioms):**
No disjunction-free `IPC` formula is provably inter-derivable with `var 0 ∨ var 1` in Gentzen
intuitionistic natural deduction. -/
theorem coproductNotDerivableInIpcFromNegAndProd :
    ¬ ∃ φ : IpcFormula,
      φ.disjunctionFree ∧
      IpcProof [φ] (.or (.var 0) (.var 1)) ∧
      IpcProof [.or (.var 0) (.var 1)] φ := by
  intro ⟨φ, hFree, hFwd, hBwd⟩
  have h1 : HeytingFive.le (HeytingFive.meet (evalIpc envLeftRight φ) .top) .mid :=
    intuitionisticDeductionSound hFwd envLeftRight
  have h2 : HeytingFive.le .mid (evalIpc envLeftRight φ) :=
    intuitionisticDeductionSound hBwd envLeftRight
  have h1' : HeytingFive.le (evalIpc envLeftRight φ) .mid :=
    (heytingFiveMeetTopRight (evalIpc envLeftRight φ)) ▸ h1
  have hMid : evalIpc envLeftRight φ = .mid :=
    heytingFiveLeAntisymm _ _ h1' h2
  have hIn : (evalIpc envLeftRight φ).inRegularFour :=
    disjunctionFreeStaysInRegularFour envLeftRight envLeftRightInRegularFour φ hFree
  have hFalse : HeytingFive.mid.inRegularFour := hMid ▸ hIn
  exact hFalse

/-- Constructive coproduct case-split eliminator `[f, g] : Sum α β → γ`. -/
def sumElim {α : Type u} {β : Type v} {γ : Type w}
    (f : α → γ) (g : β → γ) : Sum α β → γ
  | .inl a => f a
  | .inr b => g b

theorem sumInlInjective {α : Type u} {β : Type v} {a₁ a₂ : α}
    (h : (Sum.inl a₁ : Sum α β) = Sum.inl a₂) : a₁ = a₂ := by
  cases h
  rfl

theorem sumInrInjective {α : Type u} {β : Type v} {b₁ b₂ : β}
    (h : (Sum.inr b₁ : Sum α β) = Sum.inr b₂) : b₁ = b₂ := by
  cases h
  rfl

theorem sumInlNeInr {α : Type u} {β : Type v} (a : α) (b : β) :
    (Sum.inl a : Sum α β) ≠ Sum.inr b :=
  fun h => nomatch h

/-- **Categorical Coproduct Universal Property (`coproductUniversalIff`, `0` axioms, zero `funext`):**
A morphism `h : Sum α β → γ` coincides pointwise with `[f, g]` iff it restricts to `f` on `inl`
and `g` on `inr`. -/
theorem coproductUniversalIff {α : Type u} {β : Type v} {γ : Type w}
    (f : α → γ) (g : β → γ) (h : Sum α β → γ) :
    (∀ x : Sum α β, h x = sumElim f g x) ↔
      (∀ a : α, h (.inl a) = f a) ∧ (∀ b : β, h (.inr b) = g b) :=
  ⟨fun hAll => ⟨fun a => hAll (.inl a), fun b => hAll (.inr b)⟩,
   fun ⟨hL, hR⟩ x =>
     match x with
     | .inl a => hL a
     | .inr b => hR b⟩

end Dao.Core.Structure.HeytingCoproduct
