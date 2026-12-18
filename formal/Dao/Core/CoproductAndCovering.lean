import Dao.Core.Meta
import Dao.Core.Arithmetic
import Dao.Core.Openness
import Dao.Core.ScaleUnit
import Dao.Core.SituationOperator
import Dao.Core.SurgicalIntervention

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
   - Proves `globalGlueIffCompatCocone`, pointwise colimit
     uniqueness (`glueOfCompatCoconeUnique`), downward absorption of `ScaleUnit.HorizonAtlas`
     (`horizonAtlasGlobalIffCoverGlue`), and twisted loop holonomy obstruction
     (`coverTwistHolonomyRefutesGlue`).
3. **Four-Bit Outer Epistemic Guard (`WallTaint`) & Total `极/用` vs Partial `运` Segregation:**
   - `WallTaint` powerset join-semilattice (`hasS2`, `hasS3`, `hasU`, `hasEff`) with pure
     bottom `WallTaint.pureS1` (`理 [S1]`) and monotone projection `WallTaint.toStratum`.
   - Deterministic `StepMachine` with `partialExecBlockedFromPureS1`, finite-fuel reflection
     `boundedFuelExecTotalInS1`, and well-founded rank promotion `rankedExecPromotesToTotal`
     (discharging `hasEff = false` for `运 → 用`).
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
open Dao.Core.SurgicalIntervention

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

/-- Underlying `HorizonAtlas` projection of a `CoverSite`, reusing `ScaleUnit.HorizonAtlas`
and `ScaleUnit.TwistHolonomy` without duplicating gluing or holonomy proofs. -/
def CoverSite.toHorizonAtlas {Patch : Type u} {Point : Type v} {Val : Type w}
    (C : CoverSite Patch Point Val) : HorizonAtlas Patch Point Val where
  covers := C.covers
  admissible := C.localValid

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
A `CoverSite` admits a global glued section iff it admits a pairwise-agreeing `CompatCocone`,
redirected directly to `ScaleUnit.HorizonAtlas.globalIffPairwiseAgree` via `toHorizonAtlas`. -/
@[pillar P3 construction]
theorem globalGlueIffCompatCocone {Patch : Type u} {Point : Type v} {Val : Type w}
    (C : CoverSite Patch Point Val) :
    GlobalGlue C ↔ Nonempty (CompatCocone C) :=
  (HorizonAtlas.globalIffPairwiseAgree (A := C.toHorizonAtlas)
    C.localRespects C.chartOf C.chartCovers).trans
    ⟨fun ⟨σ, hAgree⟩ =>
       ⟨{ sections := fun k => ⟨(σ k).sec, (σ k).valid⟩
          overlapAgree := hAgree }⟩,
     fun ⟨cocone⟩ =>
       ⟨fun k => ⟨(cocone.sections k).sec, (cocone.sections k).valid⟩,
        cocone.overlapAgree⟩⟩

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
theorem horizonAtlasGlobalIffCoverGlue {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val)
    (hLoc : AtlasLocal A)
    (home : Claim → Patch)
    (hCov : ∀ c : Claim, A.covers (home c) c) :
    GlobalSection A ↔ GlobalGlue (horizonAtlasToCoverSite A hLoc home hCov) :=
  ⟨fun h => h, fun h => h⟩

/-- Closed loop holonomy obstruction (`环戾`) on a `CoverSite`. -/
abbrev CoverTwistHolonomy {Patch : Type u} {Point : Type v} {Val : Type w}
    (C : CoverSite Patch Point Val) : Type (max u v w) :=
  TwistHolonomy C.toHorizonAtlas

/-- **Cover Twist Holonomy Refutes Global Gluing (`coverTwistHolonomyRefutesGlue`, P3 obstruction):**
Any closed loop with fixed-point-free monodromy forbids `GlobalGlue C`
(1-line redirect to `ScaleUnit.twistHolonomyRefutesGlobalSection`). -/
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

/-! ## 5. Deterministic Combinator Algebra on `I × 临` (`FocusStack`, `所`, `者`, `使/令`, `以/于`) -/

/-- Introduction origin of an entry in the attention focus stack `临`. -/
inductive FocusOrigin where
  | quantifierBinder
  | localLet
  | paramBinder
  | objectDecl
  | suoImage
  | zheCarrier
  | mediatedResult

/-- Attention focus stack entry (`临`) tracking binder identity, domain, weight, and scope depth. -/
structure FocusEntry (Id : Type u) (Dom : Type v) where
  ident : Id
  domain : Dom
  weight : Nat
  scopeDepth : Nat
  origin : FocusOrigin

/-- Deterministic zero-guessing focus resolution outcome on `临`. -/
inductive FocusResolution (Id : Type u) (Dom : Type v) where
  | unique (entry : FocusEntry Id Dom)
  | missing
  | ambiguous (candidates : List (FocusEntry Id Dom))

/-- Epistemic `TriVerdict` projection of `FocusResolution`: unique binds cleanly (`定`), while
missing or equal-weight tied candidates emit `openLocus` (`缺`, never guesses). -/
def FocusResolution.toTriVerdict {Id : Type u} {Dom : Type v} :
    FocusResolution Id Dom → TriVerdict
  | .unique _ => .allow
  | .missing => .openLocus
  | .ambiguous _ => .openLocus

/-- Strict lexicographic priority `<` on `(scopeDepth, weight)`. -/
def FocusEntry.ltKey {Id : Type u} {Dom : Type v} (a b : FocusEntry Id Dom) : Prop :=
  a.scopeDepth < b.scopeDepth ∨ (a.scopeDepth = b.scopeDepth ∧ a.weight < b.weight)

/-- Weak lexicographic priority `≤` on `(scopeDepth, weight)`. -/
def FocusEntry.leKey {Id : Type u} {Dom : Type v} (a b : FocusEntry Id Dom) : Prop :=
  a.scopeDepth < b.scopeDepth ∨ (a.scopeDepth = b.scopeDepth ∧ a.weight ≤ b.weight)

/-- Exact priority tie `=` on `(scopeDepth, weight)`. -/
def FocusEntry.sameKey {Id : Type u} {Dom : Type v} (a b : FocusEntry Id Dom) : Prop :=
  a.scopeDepth = b.scopeDepth ∧ a.weight = b.weight

private theorem natBleTrueIffFocus {a b : Nat} : Nat.ble a b = true ↔ a ≤ b :=
  natBleTrueIff a b

private theorem natBltTrueIffFocus {a b : Nat} : Nat.blt a b = true ↔ a < b :=
  natBltTrueIff

private theorem natBeqTrueIffFocus {a b : Nat} : Nat.beq a b = true ↔ a = b :=
  natBeqTrueIff

/-- Filter matching focus entries without introducing `if`/`propext`. -/
def filterFocus {Id : Type u} {Dom : Type v}
    (matchesHint : FocusEntry Id Dom → Bool) :
    List (FocusEntry Id Dom) → List (FocusEntry Id Dom)
  | [] => []
  | e :: rest =>
    match matchesHint e with
    | true => e :: filterFocus matchesHint rest
    | false => filterFocus matchesHint rest

/-- Deterministic accumulator step retaining all equal-`(scopeDepth, weight)` top candidates. -/
def keepMaxFocus {Id : Type u} {Dom : Type v} (e : FocusEntry Id Dom) :
    List (FocusEntry Id Dom) → List (FocusEntry Id Dom)
  | [] => [e]
  | head :: tail =>
    match Nat.blt head.scopeDepth e.scopeDepth with
    | true => [e]
    | false =>
      match Nat.beq head.scopeDepth e.scopeDepth with
      | false => head :: tail
      | true =>
        match Nat.blt head.weight e.weight with
        | true => [e]
        | false =>
          match Nat.beq head.weight e.weight with
          | true => e :: head :: tail
          | false => head :: tail

/-- Scan all filtered entries preserving every equal-weight same-scope maximum candidate. -/
def collectTopFocus {Id : Type u} {Dom : Type v} :
    List (FocusEntry Id Dom) → List (FocusEntry Id Dom) → List (FocusEntry Id Dom)
  | [], acc => acc
  | e :: rest, acc => collectTopFocus rest (keepMaxFocus e acc)

/-- **Deterministic `临` Focus-Stack Resolver (`resolveFocus`):**
Returns `.unique e` iff a single candidate achieves maximal `(scopeDepth, weight)`, `.missing` if no
candidate matches, and `.ambiguous cands` if `>= 2` equal-`(scopeDepth, weight)` candidates tie. -/
def resolveFocus {Id : Type u} {Dom : Type v}
    (matchesHint : FocusEntry Id Dom → Bool)
    (entries : List (FocusEntry Id Dom)) : FocusResolution Id Dom :=
  match collectTopFocus (filterFocus matchesHint entries) [] with
  | [] => .missing
  | [e] => .unique e
  | e₁ :: e₂ :: rest => .ambiguous (e₁ :: e₂ :: rest)

private theorem keepMaxFocusGt {Id : Type u} {Dom : Type v}
    {e head : FocusEntry Id Dom} {tail : List (FocusEntry Id Dom)}
    (hGt : head.ltKey e) :
    keepMaxFocus e (head :: tail) = [e] := by
  dsimp only [keepMaxFocus]
  cases hSd : Nat.blt head.scopeDepth e.scopeDepth with
  | true => rfl
  | false =>
    have hNotLtSd : ¬ (head.scopeDepth < e.scopeDepth) :=
      fun h => Bool.noConfusion (hSd.symm.trans (natBltTrueIffFocus.mpr h))
    cases hGt with
    | inl hSdLt => exact False.elim (hNotLtSd hSdLt)
    | inr hEqW =>
      have hBeqSd : Nat.beq head.scopeDepth e.scopeDepth = true := natBeqTrueIffFocus.mpr hEqW.1
      rw [hBeqSd]
      have hBltW : Nat.blt head.weight e.weight = true := natBltTrueIffFocus.mpr hEqW.2
      rw [hBltW]

private theorem keepMaxFocusLt {Id : Type u} {Dom : Type v}
    {e head : FocusEntry Id Dom} {tail : List (FocusEntry Id Dom)}
    (hLt : e.ltKey head) :
    keepMaxFocus e (head :: tail) = head :: tail := by
  dsimp only [keepMaxFocus]
  have hNotLtSd : ¬ (head.scopeDepth < e.scopeDepth) :=
    match hLt with
    | .inl h => Nat.lt_asymm h
    | .inr h => fun hGt => Nat.lt_irrefl e.scopeDepth (h.1 ▸ hGt)
  have hBltSd : Nat.blt head.scopeDepth e.scopeDepth = false := by
    cases h : Nat.blt head.scopeDepth e.scopeDepth with
    | false => rfl
    | true => exact False.elim (hNotLtSd (natBltTrueIffFocus.mp h))
  rw [hBltSd]
  cases hLt with
  | inl hSdLt =>
    have hBeqSd : Nat.beq head.scopeDepth e.scopeDepth = false := by
      cases h : Nat.beq head.scopeDepth e.scopeDepth with
      | false => rfl
      | true => exact False.elim (Nat.lt_irrefl head.scopeDepth ((natBeqTrueIffFocus.mp h) ▸ hSdLt))
    rw [hBeqSd]
  | inr hEqW =>
    have hBeqSd : Nat.beq head.scopeDepth e.scopeDepth = true :=
      natBeqTrueIffFocus.mpr hEqW.1.symm
    rw [hBeqSd]
    have hNotLtW : ¬ (head.weight < e.weight) := Nat.lt_asymm hEqW.2
    have hBltW : Nat.blt head.weight e.weight = false := by
      cases h : Nat.blt head.weight e.weight with
      | false => rfl
      | true => exact False.elim (hNotLtW (natBltTrueIffFocus.mp h))
    have hBeqW : Nat.beq head.weight e.weight = false := by
      cases h : Nat.beq head.weight e.weight with
      | false => rfl
      | true => exact False.elim (Nat.lt_irrefl head.weight ((natBeqTrueIffFocus.mp h) ▸ hEqW.2))
    rw [hBltW, hBeqW]

private theorem keepMaxFocusTie {Id : Type u} {Dom : Type v}
    {e head : FocusEntry Id Dom} {tail : List (FocusEntry Id Dom)}
    (hTie : e.sameKey head) :
    keepMaxFocus e (head :: tail) = e :: head :: tail := by
  dsimp only [keepMaxFocus]
  have hNotLtSd : ¬ (head.scopeDepth < e.scopeDepth) :=
    fun h => Nat.lt_irrefl e.scopeDepth (hTie.1 ▸ h)
  have hBltSd : Nat.blt head.scopeDepth e.scopeDepth = false := by
    cases h : Nat.blt head.scopeDepth e.scopeDepth with
    | false => rfl
    | true => exact False.elim (hNotLtSd (natBltTrueIffFocus.mp h))
  have hBeqSd : Nat.beq head.scopeDepth e.scopeDepth = true :=
    natBeqTrueIffFocus.mpr hTie.1.symm
  have hNotLtW : ¬ (head.weight < e.weight) :=
    fun h => Nat.lt_irrefl e.weight (hTie.2 ▸ h)
  have hBltW : Nat.blt head.weight e.weight = false := by
    cases h : Nat.blt head.weight e.weight with
    | false => rfl
    | true => exact False.elim (hNotLtW (natBltTrueIffFocus.mp h))
  have hBeqW : Nat.beq head.weight e.weight = true :=
    natBeqTrueIffFocus.mpr hTie.2.symm
  rw [hBltSd, hBeqSd, hBltW, hBeqW]

private theorem collectTopFocusAppend {Id : Type u} {Dom : Type v} :
    ∀ (xs ys acc : List (FocusEntry Id Dom)),
      collectTopFocus (xs ++ ys) acc = collectTopFocus ys (collectTopFocus xs acc)
  | [], _, _ => rfl
  | x :: xs, ys, acc => collectTopFocusAppend xs ys (keepMaxFocus x acc)

private theorem focusLtTrans {Id : Type u} {Dom : Type v}
    {a b c : FocusEntry Id Dom}
    (hab : a.ltKey b) (hbc : b.ltKey c) : a.ltKey c := by
  cases hab with
  | inl hsa =>
    cases hbc with
    | inl hsb => exact Or.inl (Nat.lt_trans hsa hsb)
    | inr hsb => exact Or.inl (hsb.1 ▸ hsa)
  | inr hwa =>
    cases hbc with
    | inl hsb => exact Or.inl (hwa.1.symm ▸ hsb)
    | inr hwb => exact Or.inr ⟨hwa.1.trans hwb.1, Nat.lt_trans hwa.2 hwb.2⟩

private theorem focusLtOfLeLt {Id : Type u} {Dom : Type v}
    {a b c : FocusEntry Id Dom}
    (hab : a.leKey b) (hbc : b.ltKey c) : a.ltKey c := by
  cases hab with
  | inl hsa =>
    cases hbc with
    | inl hsb => exact Or.inl (Nat.lt_trans hsa hsb)
    | inr hsb => exact Or.inl (hsb.1 ▸ hsa)
  | inr hwa =>
    cases hbc with
    | inl hsb => exact Or.inl (hwa.1.symm ▸ hsb)
    | inr hwb => exact Or.inr ⟨hwa.1.trans hwb.1, Nat.lt_of_le_of_lt hwa.2 hwb.2⟩

private theorem focusLtOfLtLe {Id : Type u} {Dom : Type v}
    {a b c : FocusEntry Id Dom}
    (hab : a.ltKey b) (hbc : b.leKey c) : a.ltKey c := by
  cases hab with
  | inl hsa =>
    cases hbc with
    | inl hsb => exact Or.inl (Nat.lt_trans hsa hsb)
    | inr hsb => exact Or.inl (hsb.1 ▸ hsa)
  | inr hwa =>
    cases hbc with
    | inl hsb => exact Or.inl (hwa.1.symm ▸ hsb)
    | inr hwb => exact Or.inr ⟨hwa.1.trans hwb.1, Nat.lt_of_lt_of_le hwa.2 hwb.2⟩

private theorem focusLtOfSameLt {Id : Type u} {Dom : Type v}
    {a b c : FocusEntry Id Dom}
    (hab : a.sameKey b) (hbc : b.ltKey c) : a.ltKey c := by
  cases hbc with
  | inl hs => exact Or.inl (hab.1 ▸ hs)
  | inr hw => exact Or.inr ⟨hab.1.trans hw.1, hab.2 ▸ hw.2⟩

private theorem focusSameLe {Id : Type u} {Dom : Type v}
    {a b : FocusEntry Id Dom} (h : a.sameKey b) : a.leKey b :=
  Or.inr ⟨h.1, h.2 ▸ Nat.le_refl b.weight⟩

private theorem focusSameSymm {Id : Type u} {Dom : Type v}
    {a b : FocusEntry Id Dom} (h : a.sameKey b) : b.sameKey a :=
  ⟨h.1.symm, h.2.symm⟩

private theorem focusSameTrans {Id : Type u} {Dom : Type v}
    {a b c : FocusEntry Id Dom} (hab : a.sameKey b) (hbc : b.sameKey c) : a.sameKey c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

private theorem focusLtReflFalse {Id : Type u} {Dom : Type v}
    (a : FocusEntry Id Dom) : ¬ a.ltKey a := by
  intro h
  cases h with
  | inl hs => exact Nat.lt_irrefl a.scopeDepth hs
  | inr hw => exact Nat.lt_irrefl a.weight hw.2

private theorem focusKeyTrichotomy {Id : Type u} {Dom : Type v}
    (a b : FocusEntry Id Dom) :
    a.ltKey b ∨ a.sameKey b ∨ b.ltKey a := by
  cases Nat.lt_trichotomy a.scopeDepth b.scopeDepth with
  | inl hLt => exact Or.inl (Or.inl hLt)
  | inr hGe =>
    cases hGe with
    | inl hEq =>
      cases Nat.lt_trichotomy a.weight b.weight with
      | inl hWLt => exact Or.inl (Or.inr ⟨hEq, hWLt⟩)
      | inr hWGe =>
        cases hWGe with
        | inl hWEq => exact Or.inr (Or.inl ⟨hEq, hWEq⟩)
        | inr hWGt => exact Or.inr (Or.inr (Or.inr ⟨hEq.symm, hWGt⟩))
    | inr hGt => exact Or.inr (Or.inr (Or.inl hGt))

/-- Predicate stating that `e` is the unique maximum `(scopeDepth, weight)` entry in `xs`. -/
def UniqueMaxFocus {Id : Type u} {Dom : Type v}
    (xs : List (FocusEntry Id Dom)) (e : FocusEntry Id Dom) : Prop :=
  ∃ p s : List (FocusEntry Id Dom),
    xs = p ++ e :: s ∧ (∀ x, x ∈ p → x.ltKey e) ∧ (∀ x, x ∈ s → x.ltKey e)

private theorem keepMaxFocusAllLtPreserves {Id : Type u} {Dom : Type v}
    (p : List (FocusEntry Id Dom)) (e : FocusEntry Id Dom)
    (hP : ∀ x, x ∈ p → x.ltKey e) :
    ∀ acc : List (FocusEntry Id Dom),
      (∀ a, a ∈ acc → a.ltKey e) →
      ∀ y, y ∈ collectTopFocus p acc → y.ltKey e := by
  induction p with
  | nil =>
    intro acc hAcc y hy
    exact hAcc y hy
  | cons x xs ih =>
    intro acc hAcc y hy
    have hX : x.ltKey e := hP x (List.Mem.head xs)
    have hAcc' : ∀ a, a ∈ keepMaxFocus x acc → a.ltKey e := by
      cases acc with
      | nil =>
        intro a ha
        cases ha with
        | head => exact hX
        | tail _ hNil => exact nomatch hNil
      | cons hd tl =>
        intro a ha
        cases focusKeyTrichotomy x hd with
        | inl hLt =>
          rw [keepMaxFocusLt hLt] at ha
          exact hAcc a ha
        | inr hRest =>
          cases hRest with
          | inl hTie =>
            rw [keepMaxFocusTie hTie] at ha
            cases ha with
            | head => exact hX
            | tail _ hTl => exact hAcc a hTl
          | inr hGt =>
            rw [keepMaxFocusGt hGt] at ha
            cases ha with
            | head => exact hX
            | tail _ hNil => exact nomatch hNil
    exact ih (fun z hz => hP z (List.Mem.tail x hz)) (keepMaxFocus x acc) hAcc' y hy

private theorem keepMaxFocusBeatBy {Id : Type u} {Dom : Type v}
    (e : FocusEntry Id Dom) :
    ∀ acc : List (FocusEntry Id Dom),
      (∀ a, a ∈ acc → a.ltKey e) →
      keepMaxFocus e acc = [e]
  | [], _ => rfl
  | hd :: _tl, hAcc => keepMaxFocusGt (hAcc hd (List.Mem.head _tl))

private theorem collectTopFocusStaysSingleton {Id : Type u} {Dom : Type v}
    (s : List (FocusEntry Id Dom)) (e : FocusEntry Id Dom)
    (hS : ∀ x, x ∈ s → x.ltKey e) :
    collectTopFocus s [e] = [e] := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hX : x.ltKey e := hS x (List.Mem.head xs)
    dsimp only [collectTopFocus]
    rw [keepMaxFocusLt hX]
    exact ih (fun z hz => hS z (List.Mem.tail x hz))

private theorem keepMaxFocusPreservesSameKey {Id : Type u} {Dom : Type v}
    (x : FocusEntry Id Dom) (acc : List (FocusEntry Id Dom))
    (hSame : ∀ a b, a ∈ acc → b ∈ acc → a.sameKey b) :
    ∀ a b, a ∈ keepMaxFocus x acc → b ∈ keepMaxFocus x acc → a.sameKey b := by
  cases acc with
  | nil =>
    intro a b ha hb
    cases ha with
    | head =>
      cases hb with
      | head => exact ⟨rfl, rfl⟩
      | tail _ hNil => exact nomatch hNil
    | tail _ hNil => exact nomatch hNil
  | cons h0 t0 =>
    cases focusKeyTrichotomy x h0 with
    | inl hLt =>
      rw [keepMaxFocusLt hLt]
      exact hSame
    | inr hRest =>
      cases hRest with
      | inl hTie =>
        rw [keepMaxFocusTie hTie]
        intro a b ha hb
        have hA : a.sameKey h0 := by
          cases ha with
          | head => exact hTie
          | tail _ ha' => exact hSame a h0 ha' (List.Mem.head t0)
        have hB : b.sameKey h0 := by
          cases hb with
          | head => exact hTie
          | tail _ hb' => exact hSame b h0 hb' (List.Mem.head t0)
        exact focusSameTrans hA (focusSameSymm hB)
      | inr hGt =>
        rw [keepMaxFocusGt hGt]
        intro a b ha hb
        cases ha with
        | head =>
          cases hb with
          | head => exact ⟨rfl, rfl⟩
          | tail _ hNil => exact nomatch hNil
        | tail _ hNil => exact nomatch hNil

private theorem collectTopFocusNonemptyHeadMax {Id : Type u} {Dom : Type v}
    (xs : List (FocusEntry Id Dom)) :
    ∀ (acc : List (FocusEntry Id Dom)) (hd : FocusEntry Id Dom) (tl : List (FocusEntry Id Dom)),
      (∀ a b, a ∈ acc → b ∈ acc → a.sameKey b) →
      collectTopFocus xs acc = hd :: tl →
      (∀ x, x ∈ xs → x.leKey hd) ∧ (∀ a, a ∈ acc → a.leKey hd) := by
  induction xs with
  | nil =>
    intro acc hd tl hSame hEq
    rw [show collectTopFocus [] acc = acc from rfl] at hEq
    subst hEq
    exact And.intro (fun _ hx => by cases hx)
      (fun a ha => focusSameLe (hSame a hd ha (List.Mem.head tl)))
  | cons x rest ih =>
    intro acc hd tl hSame hEq
    have hSameNext := keepMaxFocusPreservesSameKey x acc hSame
    have hRec := ih (keepMaxFocus x acc) hd tl hSameNext hEq
    have hXInKeep : x.leKey hd := by
      cases acc with
      | nil => exact hRec.2 x (List.Mem.head [])
      | cons h0 t0 =>
        cases focusKeyTrichotomy x h0 with
        | inl hLt =>
          have hH0 : h0.leKey hd := by
            rw [keepMaxFocusLt hLt] at hRec
            exact hRec.2 h0 (List.Mem.head t0)
          have hXLtHd : x.ltKey hd := focusLtOfLtLe hLt hH0
          cases hXLtHd with
          | inl hs => exact Or.inl hs
          | inr hw => exact Or.inr ⟨hw.1, Nat.le_of_lt hw.2⟩
        | inr hRest =>
          cases hRest with
          | inl hTie =>
            rw [keepMaxFocusTie hTie] at hRec
            exact hRec.2 x (List.Mem.head (h0 :: t0))
          | inr hGt =>
            rw [keepMaxFocusGt hGt] at hRec
            exact hRec.2 x (List.Mem.head [])
    have hAccInKeep : ∀ a, a ∈ acc → a.leKey hd := by
      intro a ha
      cases acc with
      | nil => exact nomatch ha
      | cons h0 t0 =>
        cases focusKeyTrichotomy x h0 with
        | inl hLt =>
          rw [keepMaxFocusLt hLt] at hRec
          exact hRec.2 a ha
        | inr hRest =>
          cases hRest with
          | inl hTie =>
            rw [keepMaxFocusTie hTie] at hRec
            exact hRec.2 a (List.Mem.tail x ha)
          | inr hGt =>
            have hSameA : a.sameKey h0 := hSame a h0 ha (List.Mem.head t0)
            have hALtX : a.ltKey x := focusLtOfSameLt hSameA hGt
            rw [keepMaxFocusGt hGt] at hRec
            have hXLe : x.leKey hd := hRec.2 x (List.Mem.head [])
            have hALtHd : a.ltKey hd := focusLtOfLtLe hALtX hXLe
            cases hALtHd with
            | inl hs => exact Or.inl hs
            | inr hw => exact Or.inr ⟨hw.1, Nat.le_of_lt hw.2⟩
    refine ⟨fun z hz => ?_, hAccInKeep⟩
    cases hz with
    | head => exact hXInKeep
    | tail _ hz' => exact hRec.1 z hz'

private theorem collectTopFocusLengthGeTwo {Id : Type u} {Dom : Type v}
    (xs : List (FocusEntry Id Dom)) :
    ∀ acc : List (FocusEntry Id Dom),
      (∀ a b, a ∈ acc → b ∈ acc → a.sameKey b) →
      (∃ a₁ a₂ tl, acc = a₁ :: a₂ :: tl) →
      (∃ a ∈ acc, ∃ x, x ∈ xs ∧ a.ltKey x) ∨
      (∃ c₁ c₂ ctl, collectTopFocus xs acc = c₁ :: c₂ :: ctl) := by
  induction xs with
  | nil =>
    intro acc _ hLen
    exact Or.inr hLen
  | cons x rest ih =>
    intro acc hSame hLen
    rcases hLen with ⟨a₁, a₂, tl, hAccEq⟩
    subst hAccEq
    cases focusKeyTrichotomy x a₁ with
    | inl hLt =>
      have hStep : keepMaxFocus x (a₁ :: a₂ :: tl) = a₁ :: a₂ :: tl := keepMaxFocusLt hLt
      dsimp only [collectTopFocus]
      rw [hStep]
      match ih (a₁ :: a₂ :: tl) hSame ⟨a₁, a₂, tl, rfl⟩ with
      | Or.inl hBeat =>
        rcases hBeat with ⟨a, ha, y, hy, haLt⟩
        exact Or.inl ⟨a, ha, y, List.Mem.tail x hy, haLt⟩
      | Or.inr hTwo => exact Or.inr hTwo
    | inr hRest =>
      cases hRest with
      | inl hTie =>
        have hStep : keepMaxFocus x (a₁ :: a₂ :: tl) = x :: a₁ :: a₂ :: tl := keepMaxFocusTie hTie
        dsimp only [collectTopFocus]
        rw [hStep]
        have hSame' := keepMaxFocusPreservesSameKey x (a₁ :: a₂ :: tl) hSame
        rw [hStep] at hSame'
        match ih (x :: a₁ :: a₂ :: tl) hSame' ⟨x, a₁, a₂ :: tl, rfl⟩ with
        | Or.inl hBeat =>
          rcases hBeat with ⟨a, ha, y, hy, haLt⟩
          cases ha with
          | head =>
            have hA1Lt : a₁.ltKey y := focusLtOfSameLt (focusSameSymm hTie) haLt
            exact Or.inl ⟨a₁, List.Mem.head (a₂ :: tl), y, List.Mem.tail x hy, hA1Lt⟩
          | tail _ ha' =>
            exact Or.inl ⟨a, ha', y, List.Mem.tail x hy, haLt⟩
        | Or.inr hTwo => exact Or.inr hTwo
      | inr hGt =>
        exact Or.inl ⟨a₁, List.Mem.head (a₂ :: tl), x, List.Mem.head rest, hGt⟩

private theorem singletonSameKey {Id : Type u} {Dom : Type v} :
    ∀ (x : FocusEntry Id Dom) (a b : FocusEntry Id Dom),
      a ∈ [x] → b ∈ [x] → a.sameKey b
  | _, _, _, .head _, .head _ => ⟨rfl, rfl⟩
  | _, _, _, .tail _ h, _ => nomatch h
  | _, _, _, _, .tail _ h => nomatch h

private theorem focusLtOfLtSame {Id : Type u} {Dom : Type v}
    {a b c : FocusEntry Id Dom}
    (hab : a.ltKey b) (hbc : b.sameKey c) : a.ltKey c := by
  cases hab with
  | inl hs => exact Or.inl (hbc.1 ▸ hs)
  | inr hw => exact Or.inr ⟨hw.1.trans hbc.1, hbc.2 ▸ hw.2⟩

private theorem collectTopFocusSingletonAux {Id : Type u} {Dom : Type v}
    (rest : List (FocusEntry Id Dom)) (x e : FocusEntry Id Dom)
    (hEq : collectTopFocus rest [x] = [e])
    (hRec : (∃ p s, rest = p ++ e :: s ∧ (∀ z, z ∈ p → z.ltKey e) ∧ (∀ z, z ∈ s → z.ltKey e)) ∨
            ([x] = [e] ∧ ∀ z, z ∈ rest → z.ltKey e)) :
    ∃ p s, (x :: rest) = p ++ e :: s ∧ (∀ z, z ∈ p → z.ltKey e) ∧ (∀ z, z ∈ s → z.ltKey e) := by
  cases hRec with
  | inl hSplit =>
    rcases hSplit with ⟨p, s, hRestEq, hP, hS⟩
    have hMax := collectTopFocusNonemptyHeadMax rest [x] e [] (singletonSameKey x) hEq
    have hXLeE : x.leKey e := hMax.2 x (List.Mem.head [])
    have hXLtE : x.ltKey e := by
      cases focusKeyTrichotomy x e with
      | inl hLt => exact hLt
      | inr hOr =>
        cases hOr with
        | inl hTie =>
          have hPSub : ∀ z, z ∈ p → z.ltKey x :=
            fun z hz => focusLtOfLtSame (hP z hz) (focusSameSymm hTie)
          have hColP : collectTopFocus p [x] = [x] := collectTopFocusStaysSingleton p x hPSub
          have hColMid : collectTopFocus (p ++ e :: s) [x] =
              collectTopFocus s (keepMaxFocus e [x]) := by
            rw [collectTopFocusAppend p (e :: s) [x], hColP]
            rfl
          rw [hRestEq] at hEq
          rw [hColMid, keepMaxFocusTie (focusSameSymm hTie)] at hEq
          have hSameEX : ∀ a b, a ∈ [e, x] → b ∈ [e, x] → a.sameKey b := by
            intro a b ha hb
            have haE : a.sameKey e := by
              cases ha with
              | head => exact ⟨rfl, rfl⟩
              | tail _ ha' =>
                cases ha' with
                | head => exact hTie
                | tail _ hNil => exact nomatch hNil
            have hbE : b.sameKey e := by
              cases hb with
              | head => exact ⟨rfl, rfl⟩
              | tail _ hb' =>
                cases hb' with
                | head => exact hTie
                | tail _ hNil => exact nomatch hNil
            exact focusSameTrans haE (focusSameSymm hbE)
          cases collectTopFocusLengthGeTwo s [e, x] hSameEX ⟨e, x, [], rfl⟩ with
          | inl hBeat =>
            rcases hBeat with ⟨a, ha, y, hy, haLt⟩
            have hYLt : y.ltKey e := hS y hy
            have hALt : a.ltKey e := focusLtTrans haLt hYLt
            have hAE : a.sameKey e := by
              cases ha with
              | head => exact ⟨rfl, rfl⟩
              | tail _ ha' =>
                cases ha' with
                | head => exact hTie
                | tail _ hNil => exact nomatch hNil
            exact False.elim (focusLtReflFalse e (focusLtOfSameLt (focusSameSymm hAE) hALt))
          | inr hLen2 =>
            rcases hLen2 with ⟨c₁, c₂, ctl, hLenEq⟩
            rw [hEq] at hLenEq
            cases hLenEq
        | inr hGt => exact False.elim (focusLtReflFalse x (focusLtOfLeLt hXLeE hGt))
    exact ⟨x :: p, s, congrArg (x :: ·) hRestEq,
      fun z hz => by
        cases hz with
        | head => exact hXLtE
        | tail _ hz' => exact hP z hz',
      hS⟩
  | inr hAccEq =>
    rcases hAccEq with ⟨hXe, hRestLt⟩
    have hXe1 : x = e := (List.cons.inj hXe).1
    subst hXe1
    refine ⟨[], rest, rfl, ?_, hRestLt⟩
    intro _ hz
    cases hz

private theorem collectTopFocusSingletonDecomp {Id : Type u} {Dom : Type v}
    (xs : List (FocusEntry Id Dom)) :
    ∀ (acc : List (FocusEntry Id Dom)) (e : FocusEntry Id Dom),
      (∀ a b, a ∈ acc → b ∈ acc → a.sameKey b) →
      collectTopFocus xs acc = [e] →
      (∃ p s, xs = p ++ e :: s ∧ (∀ x, x ∈ p → x.ltKey e) ∧ (∀ x, x ∈ s → x.ltKey e)) ∨
      (acc = [e] ∧ ∀ x, x ∈ xs → x.ltKey e) := by
  induction xs with
  | nil =>
    intro acc e _ hEq
    rw [show collectTopFocus [] acc = acc from rfl] at hEq
    exact Or.inr ⟨hEq, fun _ hx => nomatch hx⟩
  | cons x rest ih =>
    intro acc e hSame hEq
    have hSameNext := keepMaxFocusPreservesSameKey x acc hSame
    have hRec := ih (keepMaxFocus x acc) e hSameNext hEq
    cases acc with
    | nil =>
      dsimp only [keepMaxFocus] at hRec hEq
      exact Or.inl (collectTopFocusSingletonAux rest x e hEq hRec)
    | cons h0 t0 =>
      cases focusKeyTrichotomy x h0 with
      | inl hLt =>
        rw [keepMaxFocusLt hLt] at hRec
        dsimp only [collectTopFocus] at hEq
        rw [keepMaxFocusLt hLt] at hEq
        have hMax := collectTopFocusNonemptyHeadMax rest (h0 :: t0) e [] hSame hEq
        have hXLtE : x.ltKey e := focusLtOfLtLe hLt (hMax.2 h0 (List.Mem.head t0))
        cases hRec with
        | inl hSplit =>
          rcases hSplit with ⟨p, s, hRestEq, hP, hS⟩
          exact Or.inl ⟨x :: p, s, congrArg (x :: ·) hRestEq,
            fun z hz => by
              cases hz with
              | head => exact hXLtE
              | tail _ hz' => exact hP z hz',
            hS⟩
        | inr hAccEq =>
          rcases hAccEq with ⟨hAcc1, hRestLt⟩
          exact Or.inr ⟨hAcc1, fun z hz => by
            cases hz with
            | head => exact hXLtE
            | tail _ hz' => exact hRestLt z hz'⟩
      | inr hRest =>
        cases hRest with
        | inl hTie =>
          rw [keepMaxFocusTie hTie] at hRec
          dsimp only [collectTopFocus] at hEq
          rw [keepMaxFocusTie hTie] at hEq
          cases hRec with
          | inl hSplit =>
            rcases hSplit with ⟨p, s, hRestEq, hP, hS⟩
            have hSameTie := keepMaxFocusPreservesSameKey x (h0 :: t0) hSame
            rw [keepMaxFocusTie hTie] at hSameTie
            have hXLtE : x.ltKey e := by
              cases collectTopFocusLengthGeTwo rest (x :: h0 :: t0) hSameTie ⟨x, h0, t0, rfl⟩ with
              | inl hBeat =>
                rcases hBeat with ⟨a, ha, y, hy, haLt⟩
                have hXA : x.sameKey a := hSameTie x a (List.Mem.head (h0 :: t0)) ha
                have hXY : x.ltKey y := focusLtOfSameLt hXA haLt
                have hMax := collectTopFocusNonemptyHeadMax rest (x :: h0 :: t0) e [] hSameTie hEq
                exact focusLtOfLtLe hXY (hMax.1 y hy)
              | inr hLen2 =>
                rcases hLen2 with ⟨c₁, c₂, ctl, hLenEq⟩
                rw [hEq] at hLenEq
                cases hLenEq
            exact Or.inl ⟨x :: p, s, congrArg (x :: ·) hRestEq,
              fun z hz => by
                cases hz with
                | head => exact hXLtE
                | tail _ hz' => exact hP z hz',
              hS⟩
          | inr hAccEq =>
            cases hAccEq.1
        | inr hGt =>
          dsimp only [collectTopFocus] at hEq
          rw [keepMaxFocusGt hGt] at hRec hEq
          exact Or.inl (collectTopFocusSingletonAux rest x e hEq hRec)

/-- **Unique Focus Resolution Characterization (`focusResolveUniqueIff`, `0` axioms):**
`resolveFocus` binds `.unique e` iff `e` is the unique strict `(scopeDepth, weight)` maximum
among matching candidates in `entries`. -/
theorem focusResolveUniqueIff {Id : Type u} {Dom : Type v}
    (matchesHint : FocusEntry Id Dom → Bool)
    (entries : List (FocusEntry Id Dom)) (e : FocusEntry Id Dom) :
    resolveFocus matchesHint entries = .unique e ↔
      UniqueMaxFocus (filterFocus matchesHint entries) e := by
  constructor
  · intro hRes
    unfold resolveFocus at hRes
    cases hCol : collectTopFocus (filterFocus matchesHint entries) [] with
    | nil => rw [hCol] at hRes; cases hRes
    | cons c cs =>
      cases cs with
      | nil =>
        rw [hCol] at hRes
        cases hRes
        have hDecomp := collectTopFocusSingletonDecomp
          (filterFocus matchesHint entries) [] e (fun _ _ ha _ => by cases ha) hCol
        cases hDecomp with
        | inl hUnique => exact hUnique
        | inr hAcc => cases hAcc.1
      | cons c₂ cs₂ => rw [hCol] at hRes; cases hRes
  · rintro ⟨p, s, hEq, hP, hS⟩
    unfold resolveFocus
    have hColP : ∀ y, y ∈ collectTopFocus p [] → y.ltKey e :=
      keepMaxFocusAllLtPreserves p e hP [] (fun _ h => nomatch h)
    have hKeepE : keepMaxFocus e (collectTopFocus p []) = [e] :=
      keepMaxFocusBeatBy e (collectTopFocus p []) hColP
    have hColAll : collectTopFocus (p ++ e :: s) [] = [e] := by
      rw [collectTopFocusAppend p (e :: s) []]
      dsimp only [collectTopFocus]
      rw [hKeepE]
      exact collectTopFocusStaysSingleton s e hS
    rw [hEq, hColAll]

private theorem appendTripleAssoc {α : Type u} :
    ∀ (p : List α) (e₁ : α) (m t : List α),
      (p ++ e₁ :: m) ++ t = p ++ (e₁ :: (m ++ t))
  | [], _, _, _ => rfl
  | hd :: tl, e₁, m, t => congrArg (hd :: ·) (appendTripleAssoc tl e₁ m t)

/-- **Equal-Weight Focus Tie Emits `缺` (`focusResolveAmbiguousEmitsQue`, `0` axioms):**
Whenever two matching entries `e₁` and `e₂` tie at the maximal `(scopeDepth, weight)` key,
`resolveFocus` never guesses via introduction order: it returns `.ambiguous` and emits
`TriVerdict.openLocus` (`缺`). -/
theorem focusResolveAmbiguousEmitsQue {Id : Type u} {Dom : Type v}
    (matchesHint : FocusEntry Id Dom → Bool)
    (entries : List (FocusEntry Id Dom))
    (p m s : List (FocusEntry Id Dom))
    (e₁ e₂ : FocusEntry Id Dom)
    (hFilter : filterFocus matchesHint entries = p ++ e₁ :: m ++ e₂ :: s)
    (hTie : e₁.sameKey e₂)
    (hMaxP : ∀ x, x ∈ p → x.ltKey e₁)
    (hMaxM : ∀ x, x ∈ m → x.leKey e₁)
    (hMaxS : ∀ x, x ∈ s → x.leKey e₁) :
    ∃ cands : List (FocusEntry Id Dom),
      resolveFocus matchesHint entries = .ambiguous cands ∧
      (resolveFocus matchesHint entries).toTriVerdict = .openLocus := by
  have hColP : ∀ y, y ∈ collectTopFocus p [] → y.ltKey e₁ :=
    keepMaxFocusAllLtPreserves p e₁ hMaxP [] (fun _ h => nomatch h)
  have hKeepE1 : keepMaxFocus e₁ (collectTopFocus p []) = [e₁] :=
    keepMaxFocusBeatBy e₁ (collectTopFocus p []) hColP
  have hMidPres : ∀ (xs : List (FocusEntry Id Dom)) (acc : List (FocusEntry Id Dom)),
      (∀ x, x ∈ xs → x.leKey e₁) →
      (∀ a, a ∈ acc → a.sameKey e₁) →
      (∃ hd tl, acc = hd :: tl) →
      (∀ a, a ∈ collectTopFocus xs acc → a.sameKey e₁) ∧
      (∃ hd tl, collectTopFocus xs acc = hd :: tl) := by
    intro xs
    induction xs with
    | nil =>
      intro acc _ hSame hNE
      exact ⟨hSame, hNE⟩
    | cons x rest ih =>
      intro acc hLe hSame hNE
      rcases hNE with ⟨hd, tl, hAccEq⟩
      subst hAccEq
      have hXLe : x.leKey e₁ := hLe x (List.Mem.head rest)
      have hHdSame : hd.sameKey e₁ := hSame hd (List.Mem.head tl)
      have hNotGt : ¬ hd.ltKey x := fun hGt =>
        focusLtReflFalse e₁ (focusLtOfSameLt (focusSameSymm hHdSame) (focusLtOfLtLe hGt hXLe))
      cases focusKeyTrichotomy x hd with
      | inl hLt =>
        dsimp only [collectTopFocus]
        rw [keepMaxFocusLt hLt]
        exact ih (hd :: tl) (fun z hz => hLe z (List.Mem.tail x hz)) hSame ⟨hd, tl, rfl⟩
      | inr hOr =>
        cases hOr with
        | inl hTieXHd =>
          dsimp only [collectTopFocus]
          rw [keepMaxFocusTie hTieXHd]
          have hSame' : ∀ a, a ∈ x :: hd :: tl → a.sameKey e₁ := by
            intro a ha
            cases ha with
            | head => exact focusSameTrans hTieXHd hHdSame
            | tail _ ha' => exact hSame a ha'
          exact ih (x :: hd :: tl) (fun z hz => hLe z (List.Mem.tail x hz)) hSame' ⟨x, hd :: tl, rfl⟩
        | inr hGt => exact False.elim (hNotGt hGt)
  have hMRes := hMidPres m [e₁] hMaxM (fun a ha => by
    cases ha with
    | head => exact ⟨rfl, rfl⟩
    | tail _ h => exact nomatch h) ⟨e₁, [], rfl⟩
  rcases hMRes with ⟨hSameM, hdM, tlM, hEqM⟩
  have hHdSameE1 : hdM.sameKey e₁ := hSameM hdM (hEqM ▸ List.Mem.head tlM)
  have hE2SameHd : e₂.sameKey hdM := focusSameTrans (focusSameSymm hTie) (focusSameSymm hHdSameE1)
  have hAfterE2 : keepMaxFocus e₂ (hdM :: tlM) = e₂ :: hdM :: tlM := keepMaxFocusTie hE2SameHd
  have hSameAfterE2 : ∀ a b, a ∈ e₂ :: hdM :: tlM → b ∈ e₂ :: hdM :: tlM → a.sameKey b := by
    intro a b ha hb
    have hAE1 : a.sameKey e₁ := by
      cases ha with
      | head => exact focusSameSymm hTie
      | tail _ ha' => exact hSameM a (hEqM ▸ ha')
    have hBE1 : b.sameKey e₁ := by
      cases hb with
      | head => exact focusSameSymm hTie
      | tail _ hb' => exact hSameM b (hEqM ▸ hb')
    exact focusSameTrans hAE1 (focusSameSymm hBE1)
  have hNoBeatS : ¬ ∃ a ∈ e₂ :: hdM :: tlM, ∃ x, x ∈ s ∧ a.ltKey x := by
    rintro ⟨a, ha, x, hx, haLt⟩
    have hAE1 : a.sameKey e₁ := by
      cases ha with
      | head => exact focusSameSymm hTie
      | tail _ ha' => exact hSameM a (hEqM ▸ ha')
    exact focusLtReflFalse e₁ (focusLtOfLtLe (focusLtOfSameLt (focusSameSymm hAE1) haLt) (hMaxS x hx))
  cases collectTopFocusLengthGeTwo s (e₂ :: hdM :: tlM) hSameAfterE2 ⟨e₂, hdM, tlM, rfl⟩ with
  | inl hBeat => exact False.elim (hNoBeatS hBeat)
  | inr hTwo =>
    rcases hTwo with ⟨c₁, c₂, ctl, hColS⟩
    have hColFull : collectTopFocus (filterFocus matchesHint entries) [] = c₁ :: c₂ :: ctl := by
      rw [hFilter, appendTripleAssoc p e₁ m (e₂ :: s)]
      rw [collectTopFocusAppend p (e₁ :: (m ++ e₂ :: s)) []]
      dsimp only [collectTopFocus]
      rw [hKeepE1, collectTopFocusAppend m (e₂ :: s) [e₁], hEqM]
      dsimp only [collectTopFocus]
      rw [hAfterE2]
      exact hColS
    refine ⟨c₁ :: c₂ :: ctl, ?_, ?_⟩
    · unfold resolveFocus
      rw [hColFull]
    · unfold resolveFocus
      rw [hColFull]
      rfl

/-- **`所` Patient Image Domain (`suoPatientImage`):**
Adjoint transpose transforming relation `V : Agent → Patient → Prop` to its patient image `Im(V)`. -/
def suoPatientImage {Agent : Type u} {Patient : Type v} (V : Agent → Patient → Prop) : Patient → Prop :=
  fun y => ∃ x : Agent, V x y

/-- **Adjoint Transpose Equivalence for `所` (`suoAdjointPatientImageIff`, `0` axioms):**
Every patient predicate `Q` holds on the `所`-transposed image domain `Im(V)` iff `V` factors
through `Q` across all agents (`Σ_π ⊣ π*`). -/
theorem suoAdjointPatientImageIff {Agent : Type u} {Patient : Type v}
    (V : Agent → Patient → Prop) (Q : Patient → Prop) :
    (∀ y : Patient, suoPatientImage V y → Q y) ↔ (∀ (x : Agent) (y : Patient), V x y → Q y) :=
  ⟨fun hIm x y hV => hIm y ⟨x, hV⟩,
   fun hAll y ⟨x, hV⟩ => hAll x y hV⟩

/-- **`者` Subset Compression Carrier (`ZheCarrier`):**
Constructive sigma subtype condensing predicate fiber `P : X → Prop` into a new carrier. -/
structure ZheCarrier (X : Type u) (P : X → Prop) where
  val : X
  sat : P val

/-- **Universal Property & Anti-Monotone Refinement of `者` (`zheCompressFiberUniversal`, `0` axioms):**
1. Canonical projection `c ↦ c.val` surjects onto `{ x : X | P x }`;
2. Every map out of `ZheCarrier X P` agrees pointwise with a dependent witness on `P` (zero `funext`);
3. Adding `P` to any base `PrecondFiber X` strictly refines `base` (`base.and P ⊑ base`). -/
theorem zheCompressFiberUniversal {X : Type u} {Y : Type v}
    (base : PrecondFiber X) (P : X → Prop)
    (f : ZheCarrier X P → Y) (g : (x : X) → P x → Y) :
    (∀ c : ZheCarrier X P, P c.val) ∧
    (∀ x : X, P x → ∃ c : ZheCarrier X P, c.val = x) ∧
    ((∀ c : ZheCarrier X P, f c = g c.val c.sat) ↔
      ∀ (x : X) (hx : P x), f ⟨x, hx⟩ = g x hx) ∧
    (base.and ⟨P⟩).refines base :=
  ⟨fun c => c.sat,
   fun x hx => ⟨⟨x, hx⟩, rfl⟩,
   ⟨fun h x hx => h ⟨x, hx⟩, fun h ⟨x, hx⟩ => h x hx⟩,
   precondFiberAddConstraintRefines base ⟨P⟩⟩

/-- **`使`/`令` Causative Lift (`causativeLiftDo`):**
Lifts a target channel and surgical mechanism into `SurgicalIntervention.doStep`. -/
def causativeLiftDo {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (target : Idx) (liftMech : Mech) : S → S :=
  doStep M sys target liftMech

/-- **`使`/`令` Preserves Modular Write-Isolation (`causativeLiftPreservesIsolation`, `0` axioms):**
Lifting a static predicate `effectPred` into a surgical intervention on `target` establishes
`effectPred` on `target` while leaving every non-downstream channel `j` (`¬ CausalScope target j`)
bit-identical to passive evolution. -/
theorem causativeLiftPreservesIsolation {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (target : Idx) (liftMech : Mech) (effectPred : Val target → Prop)
    (hIso : ModularWriteIsolated M sys CausalScope I)
    (hInI : I target liftMech)
    (hEnforces : ∀ s : S, effectPred (M.channel target (doStep M sys target liftMech s))) :
    (∀ s : S, effectPred (M.channel target (causativeLiftDo M sys target liftMech s))) ∧
    (∀ (j : Idx) (s : S), ¬ CausalScope target j →
      M.channel j (causativeLiftDo M sys target liftMech s) = M.channel j (passiveStep M sys s)) :=
  ⟨hEnforces, fun j s hOut => hIso.2 target liftMech j s hInI hOut⟩

/-- **`以`/`于` Mediator Binding & Carrier Anchor Restoration (`yiBindMediatorRestoresComp`, `0` axioms):**
When `CompCompat I im₁ dom₂` reports `.missingMediator med hLift`, binding instrument `med` (`以`)
restores admissibility into `dom₂`, and preserves any invariant carrier anchor `于`. -/
theorem yiBindMediatorRestoresComp {I : Type u} {Anchor : Type v}
    {im₁ dom₂ : I → Prop}
    (med : I → I) (hLift : ∀ s : I, im₁ s → dom₂ (med s))
    (anchor : I → Anchor) (hAnchor : ∀ s : I, im₁ s → anchor (med s) = anchor s)
    (s : I) (hIn : im₁ s) :
    dom₂ (med s) ∧ anchor (med s) = anchor s :=
  ⟨missingMediatorRestoresComp med hLift s hIn, hAnchor s hIn⟩

/-! ## 6. First-Class `喻` Lax Functor, Dual Ledger & Real-Time `喻逾其界` (`YuLaxFunctor`) -/

/-- Explicit fidelity-loss dual ledger (`契` preserved vs `▼ 裂蕴` discarded) over dimension type `Dim`. -/
structure YuDualLedger (Dim : Type u) where
  preserved : Dim → Prop
  discarded : Dim → Prop
  disjoint : ∀ d : Dim, ¬ (preserved d ∧ discarded d)

/-- First-class `喻` lax functor equipped with object/dimension maps, dual ledger, target preservation
witness, and exact natural laxity slack (`量容`). -/
structure YuLaxFunctor (Src : Type u) (Tgt : Type v) (DimS : Type w) (DimT : Type z) where
  mapObj : Src → Tgt
  mapDim : DimS → DimT
  ledger : YuDualLedger DimS
  preservedInTarget : DimT → Prop
  preservedCommutes : ∀ d : DimS, ledger.preserved d → preservedInTarget (mapDim d)
  slack : Nat

/-- Lax functor composition `F₂ ∘ F₁` (`yuCompose`):
- `preserved`: dimensions preserved by BOTH `F₁` and `F₂`
- `discarded`: dimensions discarded by `F₁` OR mapped to a dimension discarded by `F₂` (monotonic loss)
- `slack`: exact subadditive sum `F₁.slack + F₂.slack`. -/
def yuCompose {S₁ S₂ S₃ : Type u} {D₁ D₂ D₃ : Type v}
    (F₁ : YuLaxFunctor S₁ S₂ D₁ D₂) (F₂ : YuLaxFunctor S₂ S₃ D₂ D₃) :
    YuLaxFunctor S₁ S₃ D₁ D₃ where
  mapObj s := F₂.mapObj (F₁.mapObj s)
  mapDim d := F₂.mapDim (F₁.mapDim d)
  ledger :=
    { preserved d := F₁.ledger.preserved d ∧ F₂.ledger.preserved (F₁.mapDim d)
      discarded d := F₁.ledger.discarded d ∨ F₂.ledger.discarded (F₁.mapDim d)
      disjoint d hBoth :=
        match hBoth with
        | ⟨⟨hp1, _hp2⟩, Or.inl hd1⟩ => F₁.ledger.disjoint d ⟨hp1, hd1⟩
        | ⟨⟨_hp1, hp2⟩, Or.inr hd2⟩ => F₂.ledger.disjoint (F₁.mapDim d) ⟨hp2, hd2⟩ }
  preservedInTarget := F₂.preservedInTarget
  preservedCommutes d hPres := F₂.preservedCommutes (F₁.mapDim d) hPres.2
  slack := F₁.slack + F₂.slack

/-- **Composition Preserved-Invariant Soundness (`yuCompPreservedSound`, `0` axioms):**
Every invariant preserved by `yuCompose F₁ F₂` is preserved by both stages and commutes to
`F₂.preservedInTarget`. -/
theorem yuCompPreservedSound {S₁ S₂ S₃ : Type u} {D₁ D₂ D₃ : Type v}
    (F₁ : YuLaxFunctor S₁ S₂ D₁ D₂) (F₂ : YuLaxFunctor S₂ S₃ D₂ D₃) (d : D₁)
    (hPres : (yuCompose F₁ F₂).ledger.preserved d) :
    F₁.ledger.preserved d ∧
    F₂.ledger.preserved (F₁.mapDim d) ∧
    (yuCompose F₁ F₂).preservedInTarget ((yuCompose F₁ F₂).mapDim d) :=
  ⟨hPres.1, hPres.2, (yuCompose F₁ F₂).preservedCommutes d hPres⟩

/-- **Composition Monotonic Loss (`yuCompDiscardedMonotone`, `0` axioms):**
Discarded micro-fibers (`▼ 裂蕴`) never vanish under `yuCompose`: both `F₁`'s discarded fibers and
preimages of `F₂`'s discarded fibers remain discarded in `F₂ ∘ F₁`. -/
theorem yuCompDiscardedMonotone {S₁ S₂ S₃ : Type u} {D₁ D₂ D₃ : Type v}
    (F₁ : YuLaxFunctor S₁ S₂ D₁ D₂) (F₂ : YuLaxFunctor S₂ S₃ D₂ D₃) (d : D₁) :
    (F₁.ledger.discarded d → (yuCompose F₁ F₂).ledger.discarded d) ∧
    (F₂.ledger.discarded (F₁.mapDim d) → (yuCompose F₁ F₂).ledger.discarded d) :=
  ⟨fun h1 => Or.inl h1, fun h2 => Or.inr h2⟩

/-- Real-time decidable `喻逾其界` evaluator checking whether a queried dimension falls into
`▼ 裂蕴` (`isDiscarded`) or `契` (`isPreserved`). -/
def evalYuBoundary {Dim : Type u} (isPreserved isDiscarded : Dim → Bool) (d : Dim) : TriVerdict :=
  match isDiscarded d with
  | true => .reject
  | false =>
    match isPreserved d with
    | true => .allow
    | false => .openLocus

/-- **Real-Time `喻逾其界` Enforcement (`yuBeyondBoundBlocked`, `0` axioms):**
1. Any dimension `d` marked in `L.discarded` is unconditionally excluded from `L.preserved` and
   cannot be allowed by any sound verdict function;
2. Any computable boundary evaluator witnessing `isDiscarded d = true` immediately emits
   `TriVerdict.reject` (`悖`, `E-YU-BEYOND-BOUND`). -/
theorem yuBeyondBoundBlocked {Dim : Type u}
    (L : YuDualLedger Dim) (d : Dim)
    (hDisc : L.discarded d)
    (verdict : Dim → TriVerdict)
    (hSound : ∀ d' : Dim, verdict d' = .allow → L.preserved d')
    (isPreserved isDiscarded : Dim → Bool)
    (hDiscBool : isDiscarded d = true) :
    ¬ L.preserved d ∧
    verdict d ≠ .allow ∧
    evalYuBoundary isPreserved isDiscarded d = .reject := by
  refine ⟨fun hPres => L.disjoint d ⟨hPres, hDisc⟩,
    fun hAllow => L.disjoint d ⟨hSound d hAllow, hDisc⟩, ?_⟩
  unfold evalYuBoundary
  rw [hDiscBool]

/-- Transport a `YuDualLedger` across an arbitrary dimension α-renaming bijection `πDim`. -/
def YuDualLedger.transport {DimA : Type u} {DimB : Type v}
    (πDim : CarrierBijection DimA DimB) (L : YuDualLedger DimA) : YuDualLedger DimB where
  preserved b := L.preserved (πDim.invFun b)
  discarded b := L.discarded (πDim.invFun b)
  disjoint b hBoth := L.disjoint (πDim.invFun b) hBoth

/-- Transport a `YuLaxFunctor` across arbitrary object and dimension α-renaming bijections. -/
def YuLaxFunctor.transport {SrcA : Type u} {SrcB : Type v} {Tgt : Type w}
    {DimA : Type u₁} {DimB : Type v₁} {DimT : Type z}
    (πObj : CarrierBijection SrcA SrcB) (πDim : CarrierBijection DimA DimB)
    (F : YuLaxFunctor SrcA Tgt DimA DimT) : YuLaxFunctor SrcB Tgt DimB DimT where
  mapObj b := F.mapObj (πObj.invFun b)
  mapDim dB := F.mapDim (πDim.invFun dB)
  ledger := F.ledger.transport πDim
  preservedInTarget := F.preservedInTarget
  preservedCommutes dB hPres := F.preservedCommutes (πDim.invFun dB) hPres
  slack := F.slack

/-- **α-Permutation Invariance for `喻` Dual Ledger & `喻逾其界` (`yuLabelSwapEquiv`, `0` axioms):**
Renaming dimensions by any bijection `πDim : CarrierBijection DimA DimB` preserves `preserved` (`契`),
`discarded` (`▼ 裂蕴`), and `喻逾其界` blocking identically. -/
theorem yuLabelSwapEquiv {DimA : Type u} {DimB : Type v}
    (πDim : CarrierBijection DimA DimB) (L : YuDualLedger DimA) (d : DimA) :
    ((L.transport πDim).preserved (πDim.toFun d) ↔ L.preserved d) ∧
    ((L.transport πDim).discarded (πDim.toFun d) ↔ L.discarded d) ∧
    (¬ L.preserved d ↔ ¬ (L.transport πDim).preserved (πDim.toFun d)) := by
  have hPres : (L.transport πDim).preserved (πDim.toFun d) ↔ L.preserved d := by
    dsimp only [YuDualLedger.transport]
    rw [πDim.leftInv d]
  have hDisc : (L.transport πDim).discarded (πDim.toFun d) ↔ L.discarded d := by
    dsimp only [YuDualLedger.transport]
    rw [πDim.leftInv d]
  exact ⟨hPres, hDisc, ⟨fun hNP hPB => hNP (hPres.mp hPB), fun hNPB hPA => hNPB (hPres.mpr hPA)⟩⟩

/-! ## 6. Cross-Stage P3 Cover Gluing Re-Verification & Precondition Pullback (`开维`) -/

section StageOpenGluing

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

end StageOpenGluing

/-! ## 8. Primitive Unification (`DynamicXiang` ↔ `GlobalActionQuotient`, `ZiWriteIsolated` ↔ `ModularWriteIsolated`) -/

/-- `ScaleUnit.DynamicXiang` existence coincides with `SurgicalIntervention.GlobalActionQuotient`
(`0` axioms). -/
theorem dynamicXiangIffGlobalActionQuotient {S : Type u} {Q : Type v} {Act : Type w}
    (proj : S → Q) (next : S → Act → S) :
    (∃ dx : DynamicXiang S Q Act, dx.proj = proj ∧ dx.microNext = next) ↔
      GlobalActionQuotient next proj := by
  constructor
  · rintro ⟨dx, rfl, rfl⟩
    exact ⟨dx.reduced, dx.equivariant⟩
  · rintro ⟨reduced, hComm⟩
    exact ⟨⟨proj, next, reduced, hComm⟩, rfl, rfl⟩

/-- Section-backed unification of `ScaleUnit.DynamicXiang`,
`SurgicalIntervention.GlobalActionQuotient`, and `Observation.realizedQuotientExistsIff`
(`0` axioms). -/
theorem quotientExistsIffAll {S : Type u} {Q : Type v} {Act : Type w}
    (next : S → Act → S) (proj : S → Q) (sectionMap : Q → S)
    (hSection : ∀ k, proj (sectionMap k) = k) :
    ((∃ dx : DynamicXiang S Q Act, dx.proj = proj ∧ dx.microNext = next) ↔
      GlobalActionQuotient next proj) ∧
    (GlobalActionQuotient next proj ↔
      ∀ s t, proj s = proj t → ∀ a, proj (next s a) = proj (next t a)) :=
  ⟨dynamicXiangIffGlobalActionQuotient proj next,
   globalActionQuotientIffFiberConsistent next proj sectionMap hSection⟩

/-- View a uniform-channel `SurgicalIntervention.ModularSystem` under an action-level
intervention predicate `I₀ : Mech → Prop` as a `ScaleUnit.ZiModularChannels` interface. -/
def ziChannelsOfModular {S : Type u} {Idx : Type v} {ChanVal : Type u₁} {Mech : Type z}
    (M : ModularSystem S Idx (fun _ => ChanVal) Mech)
    (sys : Idx → Mech) (CausalScope : Idx → Idx → Prop)
    (hRefl : ∀ i, CausalScope i i) (I₀ : Mech → Prop) :
    ZiModularChannels S Idx ChanVal { m' : Mech // I₀ m' } where
  readChan := M.channel
  intervene i m' s := doStep M sys i m'.1 s
  causalScope := CausalScope
  scopeRefl := hRefl

/-- Whenever passive evolution preserves channel readouts (`M.channel j (passiveStep M sys s) =
M.channel j s`), `ScaleUnit.ZiWriteIsolated` on `ziChannelsOfModular` coincides with
`SurgicalIntervention.ModularWriteIsolated` (`0` axioms). -/
theorem ziWriteIsolatedIffModularWriteIsolated
    {S : Type u} {Idx : Type v} {ChanVal : Type u₁} {Mech : Type z}
    (M : ModularSystem S Idx (fun _ => ChanVal) Mech)
    (sys : Idx → Mech) (CausalScope : Idx → Idx → Prop)
    (hRefl : ∀ i, CausalScope i i) (I₀ : Mech → Prop)
    (hPassiveId : ∀ j s, M.channel j (passiveStep M sys s) = M.channel j s) :
    ZiWriteIsolated (ziChannelsOfModular M sys CausalScope hRefl I₀) ↔
      ModularWriteIsolated M sys CausalScope (fun _ m' => I₀ m') :=
  ⟨fun hZi =>
     ⟨hRefl, fun i m' j s hm' hOut =>
       (hZi i j ⟨m', hm'⟩ s hOut).trans (hPassiveId j s).symm⟩,
   fun hMod i j m' s hOut =>
     (hMod.2 i m'.1 j s m'.2 hOut).trans (hPassiveId j s)⟩

end Dao.Core.CoproductAndCovering
