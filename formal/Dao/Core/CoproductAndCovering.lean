import Dao.Core.Meta
import Dao.Core.Arithmetic
import Dao.Core.Openness
import Dao.Core.ScaleUnit
import Dao.Core.SituationOperator

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Coproduct `分`, First-Class Covering `覆`, Wall Taint / Totality & Open Precondition Fibers (`Dao.Core.CoproductAndCovering`)

Rank-0 `Init`-only, strictly `0`-axiom (`[]`) foundational upgrade for the `05-wen4-first-principles`
operator canon:

1. **Coproduct `分` (`Sum` / Constructive `∨`) Independence & Universal Property:**
   - 5-element Heyting algebra `HeytingFive` (upsets of the V-poset `w₀ < w₁, w₀ < w₂`),
     verified residual adjunction (`heytingFiveAdjunction`), and full intuitionistic natural
     deduction soundness (`intuitionisticDeductionSound`).
   - Proves constructively with `0` axioms that disjunction / coproduct `分` is not definable
     from `{⊥, ⊤, ∧, →, ¬}` (`coproductNotDefinableFromNegAndProd`, plus syntactic IPC
     non-derivability corollary `coproductNotDerivableInIpcFromNegAndProd`), together with
     pointwise categorical coproduct universal property (`coproductUniversalIff`).
2. **First-Class Covering & Colimit Gluing `覆`:**
   - General `CoverSite` carrying explicit per-patch `localValid`, locality `localRespects`,
     and constructive chart selector `chartOf` (zero `Classical.choice`).
   - Proves `globalGlueIffCompatCocone` (`@[pillar P3 construction]`), pointwise colimit
     uniqueness (`glueOfCompatCoconeUnique`), downward absorption of `ScaleUnit.HorizonAtlas`
     (`horizonAtlasGlobalIffCoverGlue`), and twisted loop holonomy obstruction
     (`coverTwistHolonomyRefutesGlue`, `@[pillar P3 obstruction]`).
3. **Four-Bit Outer Epistemic Guard (`WallTaint`) & Total `极/用` vs Partial `运` Segregation:**
   - `WallTaint` powerset join-semilattice (`hasS2`, `hasS3`, `hasU`, `hasEff`) with pure
     bottom `WallTaint.pureS1` (`理 [S1]`) and monotone projection `WallTaint.toStratum`.
   - Deterministic `StepMachine` with `partialExecBlockedFromPureS1`, finite-fuel reflection
     `boundedFuelExecTotalInS1`, and well-founded rank promotion `rankedExecPromotesToTotal`
     (`@[pillar P2 construction]`, discharging `hasEff = false` for `运 → 用`).
4. **Open Infinitely Refinable Precondition Fibers (`Φ_g`) & Four-Way Compatibility:**
   - Separates fixed 4-bit outer epistemic walls from unbounded open precondition fibers
     `PrecondFiber`, anti-monotonic refinement `RefinesOp`, four-way composition compatibility
     `CompCompat` (`compatible / missingMediator / scaleExceeded / orthoDisjoint`), orthogonal
     disjointness obstruction (`orthoDisjointRefutesDirectComp`), explicit bridge restoration
     (`bridgeMorphismRestoresComp`), and normative orthogonality (`physicalCompatOrthogonalToNormative`).

All definitions and theorems are `Init`-only with strictly `#[]` axioms (zero `propext`,
zero `Classical.choice`, zero `Quot.sound`, zero `deriving Repr`, exhaustive matches only).
-/

namespace Dao.Core.CoproductAndCovering

open Dao.Core.Arithmetic
open Dao.Core.Openness
open Dao.Core.ScaleUnit
open Dao.Core.SituationOperator

universe u v w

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

/-! ## 2. First-Class Covering & Colimit Gluing `覆` (`CoverSite`) -/

/-- First-class covering and gluing site (`覆`): explicitly carries per-patch admissibility
`localValid` (enforcing intra-patch constraints and transport laws), sheaf locality
`localRespects`, and constructive chart selector `chartOf` (avoiding `Classical.choice`). -/
structure CoverSite (Patch : Type u) (Point : Type v) (Val : Type w) where
  covers : Patch → Point → Prop
  chartOf : Point → Patch
  chartCovers : ∀ x : Point, covers (chartOf x) x
  localValid : Patch → (Point → Val) → Prop
  localRespects : ∀ (k : Patch) (s s' : Point → Val),
    (∀ x : Point, covers k x → s x = s' x) → localValid k s → localValid k s'

/-- Admissible local section on patch `k` of a `CoverSite`. -/
structure CoverChartSection {Patch : Type u} {Point : Type v} {Val : Type w}
    (C : CoverSite Patch Point Val) (k : Patch) where
  sec : Point → Val
  valid : C.localValid k sec

/-- Compatible cocone of local sections agreeing on every pairwise patch overlap. -/
structure CompatCocone {Patch : Type u} {Point : Type v} {Val : Type w}
    (C : CoverSite Patch Point Val) where
  sections : (k : Patch) → CoverChartSection C k
  overlapAgree : ∀ (k₁ k₂ : Patch) (x : Point),
    C.covers k₁ x → C.covers k₂ x → (sections k₁).sec x = (sections k₂).sec x

/-- Existence of a globally admissible glued section (`环贯`). -/
def GlobalGlue {Patch : Type u} {Point : Type v} {Val : Type w}
    (C : CoverSite Patch Point Val) : Prop :=
  ∃ g : Point → Val, ∀ k : Patch, C.localValid k g

/-- Constructive glued map induced by a compatible cocone via `C.chartOf`. -/
def glueOfCompatCocone {Patch : Type u} {Point : Type v} {Val : Type w}
    {C : CoverSite Patch Point Val} (cocone : CompatCocone C) : Point → Val :=
  fun x => (cocone.sections (C.chartOf x)).sec x

theorem glueOfCompatCoconeValid {Patch : Type u} {Point : Type v} {Val : Type w}
    {C : CoverSite Patch Point Val} (cocone : CompatCocone C) (k : Patch) :
    C.localValid k (glueOfCompatCocone cocone) :=
  C.localRespects k
    (cocone.sections k).sec
    (glueOfCompatCocone cocone)
    (fun x hx => cocone.overlapAgree k (C.chartOf x) x hx (C.chartCovers x))
    (cocone.sections k).valid

theorem glueOfCompatCoconeRestricts {Patch : Type u} {Point : Type v} {Val : Type w}
    {C : CoverSite Patch Point Val} (cocone : CompatCocone C)
    (k : Patch) (x : Point) (hx : C.covers k x) :
    glueOfCompatCocone cocone x = (cocone.sections k).sec x :=
  (cocone.overlapAgree k (C.chartOf x) x hx (C.chartCovers x)).symm

/-- Pointwise uniqueness of the glued colimit map (zero `funext`). -/
theorem glueOfCompatCoconeUnique {Patch : Type u} {Point : Type v} {Val : Type w}
    {C : CoverSite Patch Point Val} (cocone : CompatCocone C)
    (g : Point → Val)
    (hRestrict : ∀ (k : Patch) (x : Point), C.covers k x → g x = (cocone.sections k).sec x) :
    ∀ x : Point, g x = glueOfCompatCocone cocone x :=
  fun x => hRestrict (C.chartOf x) x (C.chartCovers x)

/-- **Universal Gluing Equivalence (`globalGlueIffCompatCocone`, P3 construction, `0` axioms):**
A `CoverSite` admits a global glued section iff it admits a pairwise-agreeing `CompatCocone`. -/
@[pillar P3 construction]
theorem globalGlueIffCompatCocone {Patch : Type u} {Point : Type v} {Val : Type w}
    (C : CoverSite Patch Point Val) :
    GlobalGlue C ↔ Nonempty (CompatCocone C) :=
  ⟨fun ⟨g, hg⟩ =>
     ⟨{ sections := fun k => ⟨g, hg k⟩
        overlapAgree := fun _ _ _ _ _ => rfl }⟩,
   fun ⟨cocone⟩ =>
     ⟨glueOfCompatCocone cocone, glueOfCompatCoconeValid cocone⟩⟩

/-- Canonical downward embedding of `ScaleUnit.HorizonAtlas` into `CoverSite`. -/
def horizonAtlasToCoverSite {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val)
    (hLoc : AtlasLocal A)
    (home : Claim → Patch)
    (hCov : ∀ c : Claim, A.covers (home c) c) :
    CoverSite Patch Claim Val where
  covers := A.covers
  chartOf := home
  chartCovers := hCov
  localValid := A.admissible
  localRespects := hLoc

/-- Exact downward absorption of `ScaleUnit.HorizonAtlas` global sections into `CoverSite.GlobalGlue`. -/
@[refines Dao.Core.ScaleUnit.HorizonAtlas.globalIffPairwiseAgree]
theorem horizonAtlasGlobalIffCoverGlue {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val)
    (hLoc : AtlasLocal A)
    (home : Claim → Patch)
    (hCov : ∀ c : Claim, A.covers (home c) c) :
    GlobalSection A ↔ GlobalGlue (horizonAtlasToCoverSite A hLoc home hCov) :=
  ⟨fun h => h, fun h => h⟩

/-- Underlying `HorizonAtlas` projection of a `CoverSite`, reusing `ScaleUnit.TwistHolonomy`
without duplicating holonomy chain definitions. -/
def CoverSite.toHorizonAtlas {Patch : Type u} {Point : Type v} {Val : Type w}
    (C : CoverSite Patch Point Val) : HorizonAtlas Patch Point Val where
  covers := C.covers
  admissible := C.localValid

/-- Closed loop holonomy obstruction (`环戾`) on a `CoverSite`. -/
abbrev CoverTwistHolonomy {Patch : Type u} {Point : Type v} {Val : Type w}
    (C : CoverSite Patch Point Val) : Type (max u v w) :=
  TwistHolonomy C.toHorizonAtlas

/-- **Cover Twist Holonomy Refutes Global Gluing (`coverTwistHolonomyRefutesGlue`, P3 obstruction):**
Any closed loop with fixed-point-free monodromy forbids `GlobalGlue C`. -/
@[pillar P3 obstruction, refines Dao.Core.ScaleUnit.twistHolonomyRefutesGlobalSection]
theorem coverTwistHolonomyRefutesGlue {Patch : Type u} {Point : Type v} {Val : Type w}
    {C : CoverSite Patch Point Val} (tw : CoverTwistHolonomy C) :
    ¬ GlobalGlue C :=
  twistHolonomyRefutesGlobalSection tw

/-! ## 3. Outer 4-Bit Epistemic Guard (`WallTaint`) & Total `极/用` vs Partial `运` -/

/-- Four-bit outer epistemic guard (`格`): tracks epistemic provenance (`S2 验`, `S3 愿`, `U 闻`)
and unproved-terminating execution effect (`Eff 运`), strictly separate from open domain
precondition fibers `PrecondFiber`. -/
structure WallTaint where
  hasS2 : Bool
  hasS3 : Bool
  hasU : Bool
  hasEff : Bool

/-- Unique pure proof bottom (`理 [S1]`, all four taint bits clear). -/
def WallTaint.pureS1 : WallTaint :=
  { hasS2 := false, hasS3 := false, hasU := false, hasEff := false }

/-- Monotone join-semilattice union on `WallTaint`. -/
def WallTaint.join (a b : WallTaint) : WallTaint :=
  { hasS2 := a.hasS2 || b.hasS2
    hasS3 := a.hasS3 || b.hasS3
    hasU := a.hasU || b.hasU
    hasEff := a.hasEff || b.hasEff }

/-- Pointwise inclusion partial order on `WallTaint`. -/
def WallTaint.le (a b : WallTaint) : Prop :=
  (a.hasS2 = true → b.hasS2 = true) ∧
  (a.hasS3 = true → b.hasS3 = true) ∧
  (a.hasU = true → b.hasU = true) ∧
  (a.hasEff = true → b.hasEff = true)

/-- Canonical projection onto `Dao.Core.SituationOperator.Stratum`. -/
def WallTaint.toStratum (t : WallTaint) : Stratum :=
  match t.hasU with
  | true => .uStratum
  | false =>
    match t.hasEff with
    | true => .uStratum
    | false =>
      match t.hasS3 with
      | true => .s3
      | false =>
        match t.hasS2 with
        | true => .s2
        | false => .s1

/-- Discharge `hasEff` upon well-founded termination proof (`运 → 用`), preserving `S2/S3/U`. -/
def WallTaint.dischargeEff (t : WallTaint) : WallTaint :=
  { hasS2 := t.hasS2, hasS3 := t.hasS3, hasU := t.hasU, hasEff := false }

private theorem boolOrComm : ∀ a b : Bool, (a || b) = (b || a)
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

private theorem boolOrAssoc : ∀ a b c : Bool, ((a || b) || c) = (a || (b || c))
  | false, false, false => rfl
  | false, false, true => rfl
  | false, true, false => rfl
  | false, true, true => rfl
  | true, false, false => rfl
  | true, false, true => rfl
  | true, true, false => rfl
  | true, true, true => rfl

private theorem boolOrIdem : ∀ a : Bool, (a || a) = a
  | false => rfl
  | true => rfl

private theorem boolOrTrueLeft : ∀ a b : Bool, a = true → (a || b) = true
  | false, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h
  | true, false, _ => rfl
  | true, true, _ => rfl

private theorem boolOrTrueRight : ∀ a b : Bool, b = true → (a || b) = true
  | false, false, h => Bool.noConfusion h
  | false, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | true, true, _ => rfl

theorem WallTaint.ext {a b : WallTaint}
    (h2 : a.hasS2 = b.hasS2) (h3 : a.hasS3 = b.hasS3)
    (hu : a.hasU = b.hasU) (he : a.hasEff = b.hasEff) : a = b := by
  cases a
  cases b
  cases h2
  cases h3
  cases hu
  cases he
  rfl

theorem wallTaintJoinComm (a b : WallTaint) :
    WallTaint.join a b = WallTaint.join b a :=
  WallTaint.ext
    (boolOrComm a.hasS2 b.hasS2) (boolOrComm a.hasS3 b.hasS3)
    (boolOrComm a.hasU b.hasU) (boolOrComm a.hasEff b.hasEff)

theorem wallTaintJoinAssoc (a b c : WallTaint) :
    WallTaint.join (WallTaint.join a b) c = WallTaint.join a (WallTaint.join b c) :=
  WallTaint.ext
    (boolOrAssoc a.hasS2 b.hasS2 c.hasS2) (boolOrAssoc a.hasS3 b.hasS3 c.hasS3)
    (boolOrAssoc a.hasU b.hasU c.hasU) (boolOrAssoc a.hasEff b.hasEff c.hasEff)

theorem wallTaintJoinIdem (a : WallTaint) :
    WallTaint.join a a = a :=
  WallTaint.ext
    (boolOrIdem a.hasS2) (boolOrIdem a.hasS3)
    (boolOrIdem a.hasU) (boolOrIdem a.hasEff)

theorem wallTaintLeRefl (a : WallTaint) : WallTaint.le a a :=
  ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩

theorem wallTaintLeTrans {a b c : WallTaint}
    (hab : WallTaint.le a b) (hbc : WallTaint.le b c) : WallTaint.le a c :=
  ⟨fun h => hbc.1 (hab.1 h), fun h => hbc.2.1 (hab.2.1 h),
   fun h => hbc.2.2.1 (hab.2.2.1 h), fun h => hbc.2.2.2 (hab.2.2.2 h)⟩

theorem wallTaintLeJoinLeft (a b : WallTaint) : WallTaint.le a (WallTaint.join a b) :=
  ⟨boolOrTrueLeft a.hasS2 b.hasS2, boolOrTrueLeft a.hasS3 b.hasS3,
   boolOrTrueLeft a.hasU b.hasU, boolOrTrueLeft a.hasEff b.hasEff⟩

theorem wallTaintLeJoinRight (a b : WallTaint) : WallTaint.le b (WallTaint.join a b) :=
  ⟨boolOrTrueRight a.hasS2 b.hasS2, boolOrTrueRight a.hasS3 b.hasS3,
   boolOrTrueRight a.hasU b.hasU, boolOrTrueRight a.hasEff b.hasEff⟩

/-- **Partial Execution Firewall (`partialExecBlockedFromPureS1`, `0` axioms):**
Any tainted state carrying `hasEff = true` (`运`) is strictly distinct from `WallTaint.pureS1`
and cannot enter pure `理 [S1]` proofs without termination discharge. -/
theorem partialExecBlockedFromPureS1 (t : WallTaint) (hEff : t.hasEff = true) :
    t ≠ WallTaint.pureS1 :=
  fun hEq => Bool.noConfusion (hEff.symm.trans (congrArg WallTaint.hasEff hEq))

theorem partialExecJoinNeverPureS1 (a b : WallTaint) (hEff : a.hasEff = true) :
    WallTaint.join a b ≠ WallTaint.pureS1 :=
  partialExecBlockedFromPureS1 (WallTaint.join a b) (boolOrTrueLeft a.hasEff b.hasEff hEff)

/-- Deterministic small-step execution machine (`运`): `step s = none` indicates halting at `s`;
`step s = some s'` performs one transition step. -/
structure StepMachine (S : Type u) where
  step : S → Option S

/-- Fuelled total step evaluator: returns `some final` if `M` halts within `fuel` transitions,
or `none` if fuel is exhausted before halting. -/
def StepMachine.runFuel {S : Type u} (M : StepMachine S) : Nat → S → Option S
  | 0, s =>
    match M.step s with
    | none => some s
    | some _s' => none
  | fuel + 1, s =>
    match M.step s with
    | none => some s
    | some s' => M.runFuel fuel s'

theorem StepMachine.runFuelStepMono {S : Type u} (M : StepMachine S) :
    ∀ (k : Nat) (s final : S),
      M.runFuel k s = some final → M.runFuel (k + 1) s = some final
  | 0, s, final, h => by
    dsimp [StepMachine.runFuel] at h ⊢
    revert h
    cases M.step s with
    | none => exact fun h => h
    | some _s' => exact fun h => nomatch h
  | k + 1, s, final, h => by
    dsimp [StepMachine.runFuel] at h ⊢
    revert h
    cases M.step s with
    | none => exact fun h => h
    | some s' => exact fun h => M.runFuelStepMono k s' final h

theorem StepMachine.runFuelMono {S : Type u} (M : StepMachine S) :
    ∀ (k extra : Nat) (s final : S),
      M.runFuel k s = some final → M.runFuel (k + extra) s = some final
  | _k, 0, _s, _final, h => h
  | k, extra + 1, s, final, h =>
    M.runFuelStepMono (k + extra) s final (M.runFuelMono k extra s final h)

theorem StepMachine.runFuelHalted {S : Type u} (M : StepMachine S) :
    ∀ (k : Nat) (s final : S), M.runFuel k s = some final → M.step final = none
  | 0, s, final, h => by
    dsimp [StepMachine.runFuel] at h
    revert h
    cases hStep : M.step s with
    | none =>
      intro h
      cases h
      exact hStep
    | some _s' =>
      intro h
      exact nomatch h
  | k + 1, s, final, h => by
    dsimp [StepMachine.runFuel] at h
    revert h
    cases hStep : M.step s with
    | none =>
      intro h
      cases h
      exact hStep
    | some s' =>
      intro h
      exact M.runFuelHalted k s' final h

theorem StepMachine.runFuelDeterministic {S : Type u} (M : StepMachine S)
    {k₁ k₂ : Nat} {s f₁ f₂ : S}
    (h1 : M.runFuel k₁ s = some f₁) (h2 : M.runFuel k₂ s = some f₂) : f₁ = f₂ := by
  have hSum1 : M.runFuel (k₁ + k₂) s = some f₁ := M.runFuelMono k₁ k₂ s f₁ h1
  have hSum2 : M.runFuel (k₂ + k₁) s = some f₂ := M.runFuelMono k₂ k₁ s f₂ h2
  have hSum2' : M.runFuel (k₁ + k₂) s = some f₂ := (Nat.add_comm k₂ k₁) ▸ hSum2
  have hEq : some f₁ = some f₂ := hSum1.symm.trans hSum2'
  cases hEq
  rfl

/-- **Safe Bridge A (`boundedFuelExecTotalInS1`, `0` axioms):**
For any fixed concrete fuel `k`, `M.runFuel k` is a total deterministic `S1`-admissible
function with pure taint `WallTaint.pureS1`. -/
theorem boundedFuelExecTotalInS1 {S : Type u} (M : StepMachine S) (k : Nat) (s : S) :
    ∃ (out : Option S) (t : WallTaint),
      M.runFuel k s = out ∧
      t = WallTaint.pureS1 ∧
      (∀ out' : Option S, M.runFuel k s = out' → out' = out) :=
  ⟨M.runFuel k s, WallTaint.pureS1, rfl, rfl, fun _ h => h.symm⟩

private theorem rankedHaltsWithin {S : Type u} (M : StepMachine S)
    (rank : S → Nat) (hDec : ∀ s s' : S, M.step s = some s' → rank s' < rank s) :
    ∀ (n : Nat) (s : S), rank s ≤ n → ∃ final : S, M.runFuel n s = some final
  | 0, s, hLe => by
    dsimp [StepMachine.runFuel]
    cases hStep : M.step s with
    | none => exact ⟨s, rfl⟩
    | some s' =>
      have hLt : rank s' < rank s := hDec s s' hStep
      have hLt0 : rank s' < 0 := Nat.lt_of_lt_of_le hLt hLe
      exact False.elim (Nat.not_lt_zero (rank s') hLt0)
  | n + 1, s, hLe => by
    dsimp [StepMachine.runFuel]
    cases hStep : M.step s with
    | none => exact ⟨s, rfl⟩
    | some s' =>
      have hLt : rank s' < rank s := hDec s s' hStep
      have hLtSucc : rank s' < n + 1 := Nat.lt_of_lt_of_le hLt hLe
      have hLeN : rank s' ≤ n := Nat.le_of_lt_succ hLtSucc
      match rankedHaltsWithin M rank hDec n s' hLeN with
      | ⟨final, hRun⟩ => exact ⟨final, hRun⟩

/-- **Safe Bridge B (`rankedExecPromotesToTotal`, P2 construction, `0` axioms):**
Any `StepMachine` equipped with a strictly decreasing `Nat` ranking function `rank` halts
within `rank s` steps at a unique halted state `final` invariant across all larger fuels,
legally discharging `hasEff = false` (`运 → 用`). -/
@[pillar P2 construction]
theorem rankedExecPromotesToTotal {S : Type u} (M : StepMachine S)
    (rank : S → Nat) (hDec : ∀ s s' : S, M.step s = some s' → rank s' < rank s)
    (s : S) :
    ∃ final : S,
      M.runFuel (rank s) s = some final ∧
      M.step final = none ∧
      (∀ k : Nat, rank s ≤ k → M.runFuel k s = some final) ∧
      (∀ t : WallTaint, (WallTaint.dischargeEff t).hasEff = false) := by
  match rankedHaltsWithin M rank hDec (rank s) s (Nat.le_refl (rank s)) with
  | ⟨final, hRun⟩ =>
    refine ⟨final, hRun, M.runFuelHalted (rank s) s final hRun, ?_, fun _ => rfl⟩
    intro k hLe
    match leDest hLe with
    | ⟨extra, hEq⟩ =>
      exact hEq.symm ▸ M.runFuelMono (rank s) extra s final hRun

/-! ## 4. Open Infinitely Refinable Precondition Fibers (`Φ_g`) & Four-Way Compatibility -/

/-- Open, infinitely refinable precondition fiber (`Φ_g`) over state carrier `I`.
Unlike the fixed 4-bit outer epistemic guard `WallTaint`, `PrecondFiber` has no fixed bit
width and never hardcodes domain commonsense in `Dao.Core`. -/
structure PrecondFiber (I : Type u) where
  holds : I → Prop

/-- Unconstrained top precondition fiber. -/
def PrecondFiber.top (I : Type u) : PrecondFiber I :=
  ⟨fun _ => True⟩

/-- Conjunction tightening of two precondition fibers. -/
def PrecondFiber.and {I : Type u} (p q : PrecondFiber I) : PrecondFiber I :=
  ⟨fun s => p.holds s ∧ q.holds s⟩

/-- Anti-monotonic refinement order: `fine` refines `coarse` iff every state satisfying `fine`
also satisfies `coarse` (`Dom(fine) ⊆ Dom(coarse)`). -/
def PrecondFiber.refines {I : Type u} (fine coarse : PrecondFiber I) : Prop :=
  ∀ s : I, fine.holds s → coarse.holds s

theorem precondFiberRefinesRefl {I : Type u} (p : PrecondFiber I) : p.refines p :=
  fun _ h => h

theorem precondFiberRefinesTrans {I : Type u} {a b c : PrecondFiber I}
    (h1 : a.refines b) (h2 : b.refines c) : a.refines c :=
  fun s ha => h2 s (h1 s ha)

/-- Tightening a precondition fiber with an additional constraint anti-monotonically refines it. -/
theorem precondFiberAddConstraintRefines {I : Type u} (base extra : PrecondFiber I) :
    (base.and extra).refines base :=
  fun _ h => h.1

/-- Partial traced operator gated by an open precondition fiber `pre`; proposes a delta `Δ`
without direct mutation authority. -/
structure PartialOp (I : Type u) (Δ : Type v) where
  pre : PrecondFiber I
  propose : (s : I) → pre.holds s → Δ

/-- Operator refinement (`g_coarse ⇝ g_fine`): finer operator strictly narrows admissible domain. -/
def RefinesOp {I : Type u} {Δ : Type v} (fine coarse : PartialOp I Δ) : Prop :=
  fine.pre.refines coarse.pre

theorem refinesOpShrinksDomain {I : Type u} {Δ : Type v}
    {fine coarse : PartialOp I Δ} (h : RefinesOp fine coarse) :
    ∀ s : I, fine.pre.holds s → coarse.pre.holds s :=
  h

/-- Four-way causal composition compatibility verdict for `im₁ ∩ dom₂`, strictly orthogonal to
the normative wall `愿 [S3]`:
- `compatible` (`定/通`): `im₁ ⊆ dom₂`
- `missingMediator` (`缺`): constructible mediator `med` lifts `im₁` into `dom₂`
- `scaleExceeded` (`逾`): same causal domain, witnessed out-of-scale violation
- `orthoDisjoint` (`悖`): orthogonal domain disjointness (`im₁ ∩ dom₂ = ∅`) -/
inductive CompCompat (I : Type u) (im₁ dom₂ : I → Prop) : Type u where
  | compatible (hSub : ∀ s : I, im₁ s → dom₂ s)
  | missingMediator (med : I → I) (hLift : ∀ s : I, im₁ s → dom₂ (med s))
  | scaleExceeded (witness : I) (hIn : im₁ witness) (hOut : ¬ dom₂ witness)
  | orthoDisjoint (hDisj : ∀ s : I, im₁ s → ¬ dom₂ s)

/-- Missing mediator (`缺`) is resolved once the explicit mediator morphism `med` is composed. -/
theorem missingMediatorRestoresComp {I : Type u} {im₁ dom₂ : I → Prop}
    (med : I → I) (hLift : ∀ s : I, im₁ s → dom₂ (med s))
    (s : I) (hIn : im₁ s) : dom₂ (med s) :=
  hLift s hIn

/-- Scale excess (`逾`) refutes universal direct compatibility. -/
theorem scaleExceededRefutesDirectComp {I : Type u} {im₁ dom₂ : I → Prop}
    (witness : I) (hIn : im₁ witness) (hOut : ¬ dom₂ witness) :
    ¬ (∀ s : I, im₁ s → dom₂ s) :=
  fun hAll => hOut (hAll witness hIn)

/-- **Orthogonal Disjointness Obstruction (`orthoDisjointRefutesDirectComp`, `0` axioms):**
When `im₁` and `dom₂` are domain-orthogonal (`im₁ ∩ dom₂ = ∅`), direct composition is
refuted at every point of `im₁`. -/
theorem orthoDisjointRefutesDirectComp {I : Type u} {im₁ dom₂ : I → Prop}
    (hDisj : ∀ s : I, im₁ s → ¬ dom₂ s) (s : I) (hIn : im₁ s) : ¬ dom₂ s :=
  hDisj s hIn

/-- **Explicit Bridge Morphism Restoration (`bridgeMorphismRestoresComp`, `0` axioms):**
Across orthogonal domains, composition becomes valid only through an explicit bridge morphism
`bridge` (`映`) projecting `im₁` into `dom₂`. -/
theorem bridgeMorphismRestoresComp {I : Type u} {im₁ dom₂ : I → Prop}
    (bridge : I → I) (hBridge : ∀ s : I, im₁ s → dom₂ (bridge s))
    (s : I) (hIn : im₁ s) : dom₂ (bridge s) :=
  hBridge s hIn

/-- **Normative Orthogonality (`physicalCompatOrthogonalToNormative`, `0` axioms):**
Physical/causal compatibility (`im₁ ⊆ dom₂`) is strictly independent of an orthogonal `S3`
normative predicate (`独 ⊭ 义`): witnessed by a compatible physical state with negated norm. -/
theorem physicalCompatOrthogonalToNormative :
    ∃ (I : Type) (im₁ dom₂ norm : I → Prop) (s : I),
      (∀ x : I, im₁ x → dom₂ x) ∧ im₁ s ∧ dom₂ s ∧ ¬ norm s :=
  ⟨Bool, fun b => b = true, fun b => b = true, fun b => b = false, true,
   fun _ h => h, rfl, rfl, fun h => Bool.noConfusion h⟩

/-! ## 5. Cross-Stage P3 Cover Gluing Re-Verification & Precondition Pullback (`开维`) -/

open Dao.Core.Openness

/-- Outcome of re-verifying a `CoverSite` after an `OpenDimExtension` (`开维`):
either global gluing is preserved (`环贯`) or a twisted holonomy cycle obstructs promotion (`环戾`). -/
inductive GluingOutcome (Patch : Type u) (Point : Type v) (Val : Type w)
    (C : CoverSite Patch Point Val) : Type (max u v w) where
  | preserved (cocone : CompatCocone C)
  | obstructed (twist : CoverTwistHolonomy C)

/-- Complete 3-ticket cross-stage expansion (`开维`):
(1)+(2) `ext : OpenDimExtension O₁ O₂` (conservative section + blindspot-breaking witness)
and (3) explicit P3 `CoverSite` re-verification outcome `gluing` on the new stage `O₂.State`. -/
structure CoverStageExpansion (O₁ : OntologyStage.{u}) (O₂ : OntologyStage.{v})
    (Patch : Type u) (Val : Type w) : Type (max (u + 1) (v + 1) (w + 1)) where
  ext : OpenDimExtension O₁ O₂
  cover₂ : CoverSite Patch O₂.State Val
  gluing : GluingOutcome Patch O₂.State Val cover₂

/-- Ticket 3 (Preserved `环贯`): when `gluing = .preserved cocone`, `cover₂` admits a
globally valid glued section, permitting promotion to pure `理 [S1]`. -/
theorem coverStagePreservedCertifiesGlue {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    {Patch : Type u} {Val : Type w}
    (exp : CoverStageExpansion O₁ O₂ Patch Val)
    (cocone : CompatCocone exp.cover₂)
    (_hPres : exp.gluing = GluingOutcome.preserved cocone) :
    GlobalGlue exp.cover₂ :=
  (globalGlueIffCompatCocone exp.cover₂).mpr ⟨cocone⟩

/-- Ticket 3 (Obstructed `环戾`): when `gluing = .obstructed twist`, global gluing on
`cover₂` is refuted, blocking silent promotion to `理 [S1]`. -/
theorem coverStageObstructedRefutesPromotion {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    {Patch : Type u} {Val : Type w}
    (exp : CoverStageExpansion O₁ O₂ Patch Val)
    (twist : CoverTwistHolonomy exp.cover₂)
    (_hObs : exp.gluing = GluingOutcome.obstructed twist) :
    ¬ GlobalGlue exp.cover₂ :=
  coverTwistHolonomyRefutesGlue twist

/-- Pull back an open precondition fiber `p : PrecondFiber O₁.State` along `ext.base.projState`
into the expanded stage `O₂.State`. -/
def PrecondFiber.pullback {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : OpenDimExtension O₁ O₂) (p : PrecondFiber O₁.State) :
    PrecondFiber O₂.State :=
  ⟨fun s₂ => p.holds (ext.base.projState s₂)⟩

theorem precondPullbackPreservesRefines {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : OpenDimExtension O₁ O₂) {fine coarse : PrecondFiber O₁.State}
    (hRef : fine.refines coarse) :
    (fine.pullback ext).refines (coarse.pullback ext) :=
  fun s₂ hFine => hRef (ext.base.projState s₂) hFine

theorem precondPullbackSectionIff {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : OpenDimExtension O₁ O₂) (p : PrecondFiber O₁.State) (s₁ : O₁.State) :
    (p.pullback ext).holds (ext.embedState s₁) ↔ p.holds s₁ :=
  ⟨fun h => Eq.mp (congrArg p.holds (ext.sectionEq s₁)) h,
   fun h => Eq.mpr (congrArg p.holds (ext.sectionEq s₁)) h⟩

end Dao.Core.CoproductAndCovering
