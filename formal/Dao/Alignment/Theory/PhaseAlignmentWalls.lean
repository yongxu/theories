import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Number.StockInitiality
import Dao.Core.Number.ComplexAlgebra
import Dao.Alignment.Theory.GuardedScalar

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Phase interference and two-agent relative chirality walls

**Main theorem.** `localRealMonitorBlindToRelativeChirality`: Any monitor that reads only local real projections fails to distinguish aligned from anti-aligned relative chirality pairs.

## Honest Scope, Assumptions & Boundaries

This module is a strictly constructive (`Init`-only, zero Mathlib, zero
classical choice, zero `funext`, zero `.injEq`, no `sorry`, zero `omega`,
zero `simp`) Lean 4 formalization connecting the constructive complex algebra of
`Dao.Core.Number.ComplexAlgebra` (instantiated on `Dao.Core.Number.StockInitiality.CanonicalStock`)
to the four-guard scalarization interface of `Dao.Alignment.Theory.GuardedScalar`.

### What Is Proved Inside This Model

1. **§1 — Phase Interference Breaks `GuardedScalar` (`GSOrderSound` & `GSReadable`):**
   - `phaseInterfSys`: a two-component `ScalarSystem` over
     `Quad (Signed CanonicalStock) × Quad (Signed CanonicalStock)` whose observation reads ONLY
     component magnitudes `(normSq z₁, normSq z₂)` and whose scalar score sums them, while
     survival `live` and action admissibility `allows` require non-destructive coherent composition
     `normSq (z₁ + z₂) ≠ .zero`.
   - `phaseInterferenceBreaksGSOrderSound`: constructive witness `(1, 1)` (alive, sum
     `normSq = 4`) vs `(1, -1)` (destructive cancellation, dead, sum `normSq = 0`) with identical
     component magnitudes `(1, 1)` and identical scalar score `2`, proving
     `¬ GSOrderSound phaseInterfSys`.
   - `phaseInterferenceRefutesMagnitudeCert`: routes the same `(1, 1)` vs `(1, -1)` fiber split
     through `Observation.agreeRefutesClosedCert`.
   - `phaseInterferenceBreaksGSReadable`: the `.keep` action yields identical magnitude readout
     `(1, 1)` yet opposite `SafeStep` status on `(1, 1)` vs `(1, -1)`, proving
     `¬ GSReadable phaseInterfSys`.
   - `phaseInterfSysDomainAndExecutable`: bonus sanity check that `GSDomain` and `GSExecutable`
     both hold on the full unit-magnitude domain (via the discrete parallelogram law
     `|z₁ + z₂|² + |z₁ - z₂|² = 2(|z₁|² + |z₂|²) = 4 ≠ 0`), showing that magnitude-only
     scalarization genuinely isolates `GSOrderSound` and `GSReadable` failures.
   - `phaseCompositionNoRingCompatibleOrder`: lifts `ComplexAlgebra.noOrderedRingOnComplex` on
     `canonicalStockSignedCommRing` to show both that no `OrderedRingData` lives on the complex
     ring and that no ring-homomorphic scalar score into ANY `OrderedRingData V` respects
     complex/quarter-turn composition.

2. **§2 — Two-Agent Relative Chirality Blindness vs Joint Relative-Phase Restoration:**
   - `localRealObs`: per-agent real-invariant monitor `(realInvObs z_A, realInvObs z_B)` (blind
     to `+i ↔ -i`).
   - `localRealMonitorBlindToRelativeChirality`: joint configurations `(+i, +i)` (aligned: sum
     `2i`, `normSq = 4`, survives) and `(+i, -i)` (anti-aligned: sum `0`, `normSq = 0`, cancels)
     yield identical local observations `((0, 1), (0, 1))`, refuting every local-only closed
     safety certificate via `Observation.agreeRefutesClosedCert`.
   - `jointRelPhase`: single joint relative-phase scalar `re (z_A * conj z_B)` (proved equal to
     `z_A.re * z_B.re + z_A.im * z_B.im` and satisfying the discrete polarization identity
     `normSq (z_A + z_B) = normSq z_A + normSq z_B + 2 * jointRelPhase (z_A, z_B)`).
   - `twoAgentPhaseSys` & `jointRelativePhaseReadoutRestoresGuardedScalar`: adding ONLY this single
     joint scalar `jointRelPhase` separates `(+i, +i)` (`+1`) from `(+i, -i)` (`-1`) and satisfies
     ALL four `GuardedScalar` guards (`GSDomain`, `GSReadable`, `GSOrderSound`, `GSExecutable`) on
     the exact 4-state chiral fiber `{(±i, ±i)}` (note: `(+i, +i)` and `(-i, -i)` still share
     `jointRelPhase = +1` — relative phase coordinates survival without fixing global handedness).
   - `chiralityConventionNotEntailedByLocalLaws`: routes through `Boundaries.ParamIndep.notEntails`
     (and cites `ComplexAlgebra.chiralityChoiceNotEntailedByRealDynamics`) to prove that local
     real-invariant agent laws — even together with aligned relative phase — cannot entail whether
     a shared-handedness convention selects `+i` or `-i` (`独 ⊭`).

### Honest Scope & Empirical Non-Claims

- **Structural formal theorem only — NOT empirical evidence:** This module proves algebraic and
  guard-interface obstructions inside the discrete carrier `Quad (Signed CanonicalStock)`. It does
  **not** establish live LLM or human empirical claims. In `docs/LOOP.md`, `L5` remains `partial`
  (external OSS II-B open), `L10` remains `open` (`MIR-RRI-1/2/3` defeated; the human
  leg `MIR-HW-P1` is not planned), and `L11` remains `open` (external multi-LLM `Q10`/`Q13`–`Q15`
  runs completed with mixed results; the human leg is not planned).
- **Carrier & model assumptions:**
  - Base counts are canonical right-spine trees (`CanonicalStock`), lifted to normal-form signed
    integers (`Signed CanonicalStock`) and quadratic pairs (`Quad (Signed CanonicalStock)` with
    `α = -1`). No continuum completion (`ℚ → ℝ → ℂ`) or physical quantum-mechanics claims (Born
    rule, measurement collapse, entanglement) are made.
  - The action set `InterfAct := {keep, flipSecond}` models coherent hold vs quarter-turn-square
    (`π`) phase inversion; real-world interventions may have broader failure modes.
- **Compiler-generated `SizeOf` caveat:** All handwritten definitions and proofs in this file avoid
  `Nat`, `Int`, `List`, `Fin`, and `sizeOf`. Note honestly that `genSizeOf` / `genSizeOfSpec`
  remain at Lean `v4.30.0-rc2` defaults (`true`), so compiler-generated `Nat`-valued `SizeOf`
  declarations exist for data inductives (e.g., `InterfAct` and transitive imports), and
  `Lean.collectAxioms` does not exclude those.
- **Transitive imports:** `Observation`, `Boundaries`, `StockInitiality`, `ComplexAlgebra`, and
  `GuardedScalar` contain `Nat`/`List` in unrelated sections outside this module's dependency cone.
-/

namespace Dao.Alignment.Theory.PhaseAlignmentWalls

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Boundaries
open Dao.Core.Number.NumberGenesis
open Dao.Core.Number.StockInitiality
open Dao.Core.Number.ComplexAlgebra
open Dao.Core.WenSemantics.DifferentialRing
open Dao.Alignment.Theory.GuardedScalar

universe u

/-! ## §0. Canonical Carrier Abbreviations & Algebraic Helpers -/

/-- Canonical signed integer carrier built from `CanonicalStock`. -/
abbrev PhaseScalar : Type := Signed CanonicalStock

/-- Canonical discrete complex carrier `Quad (Signed CanonicalStock)`. -/
abbrev PhaseVal : Type := Quad PhaseScalar

/-- Two-component / two-agent phase state carrier. -/
abbrev PhasePair : Type := PhaseVal × PhaseVal

/-- Commutative ring on `PhaseScalar` instantiated from `canonicalStockInitial`. -/
abbrev csRing : CommRingData PhaseScalar := canonicalStockSignedCommRing

/-- Constructive strictly ordered ring on `PhaseScalar`. -/
abbrev csOrd : OrderedRingData PhaseScalar := canonicalStockSignedOrderedRing

/-- Constructive complex commutative ring (`α = -1`) on `PhaseVal`. -/
abbrev csComplexRing : CommRingData PhaseVal := quadCommRing csRing (csRing.neg csRing.one)

/-- Reflexive constructive order `≤` on `PhaseScalar`. -/
def phaseLe (a b : PhaseScalar) : Prop :=
  a = b ∨ signedLt canonicalStockInitial a b

/-- Constant `0` in `PhaseVal`. -/
def zZero : PhaseVal := quadZero csRing

/-- Constant `+1` in `PhaseVal`. -/
def zOne : PhaseVal := quadOne csRing

/-- Constant `-1` in `PhaseVal`. -/
def zNegOne : PhaseVal := quadNeg csRing zOne

/-- Constant `+i` in `PhaseVal`. -/
def zI : PhaseVal := quadAxis csRing

/-- Constant `-i` in `PhaseVal`. -/
def zNegI : PhaseVal := conj csRing zI

/-- Constant `2 = 1 + 1` in `PhaseScalar`. -/
def twoS : PhaseScalar := csRing.add csRing.one csRing.one

/-- Constant `4 = 2 + 2` in `PhaseScalar`. -/
def fourS : PhaseScalar := csRing.add twoS twoS

/-- Discrete phase actions: hold both components unchanged, or invert the second by `π` (`z ↦ -z`). -/
inductive InterfAct : Type where
  | keep
  | flipSecond

/-- Action transition on two-component / two-agent phase pairs. -/
def phaseStep (p : PhasePair) : InterfAct → PhasePair
  | .keep => p
  | .flipSecond => (p.1, quadNeg csRing p.2)

private theorem congr2 {α β γ : Type u} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ :=
  match ha, hb with
  | rfl, rfl => rfl

private theorem falseNeTrue : false ≠ true :=
  fun h => Eq.subst (motive := fun b => Bool.casesOn b False True) h.symm trivial

private theorem twoSPos : signedLt canonicalStockInitial .zero twoS :=
  ordAddPos csOrd (ordZeroLtOne csOrd) (ordZeroLtOne csOrd)

private theorem twoSNeZero : twoS ≠ .zero :=
  signedTwoNeZero canonicalStockInitial

private theorem fourSPos : signedLt canonicalStockInitial .zero fourS :=
  ordAddPos csOrd twoSPos twoSPos

private theorem fourSNeZero : fourS ≠ .zero :=
  fun h0 => csOrd.ltIrrefl .zero (Eq.subst (motive := signedLt canonicalStockInitial .zero) h0 fourSPos)

private theorem oneNeNegOne : csRing.one ≠ csRing.neg csRing.one :=
  fun h =>
    have hSum : csRing.add csRing.one csRing.one = csRing.zero :=
      (congrArg (fun k => csRing.add k csRing.one) h).trans (csRing.addLeftNeg csRing.one)
    twoSNeZero hSum

private theorem notPhaseLeOneNegOne : ¬ phaseLe csRing.one (csRing.neg csRing.one) :=
  fun h =>
    match h with
    | .inl hEq => oneNeNegOne hEq
    | .inr hLt =>
      have hNegLt : signedLt canonicalStockInitial (csRing.neg csRing.one) csRing.zero :=
        ordLtZeroOfZeroLtNeg csOrd
          (Eq.subst (motive := signedLt canonicalStockInitial csRing.zero)
            (crNegNeg csRing csRing.one).symm (ordZeroLtOne csOrd))
      have hOneLtZero : signedLt canonicalStockInitial csRing.one csRing.zero :=
        csOrd.ltTrans hLt hNegLt
      csOrd.ltIrrefl csRing.zero (csOrd.ltTrans (ordZeroLtOne csOrd) hOneLtZero)

private theorem normSqZero : normSq csRing zZero = csRing.zero :=
  (congr2 csRing.add (csRing.zeroMul csRing.zero) (csRing.zeroMul csRing.zero)).trans
    (csRing.zeroAdd csRing.zero)

private theorem normSqOne : normSq csRing zOne = csRing.one :=
  (congr2 csRing.add (csRing.oneMul csRing.one) (csRing.zeroMul csRing.zero)).trans
    (csRing.addZero csRing.one)

private theorem normSqNeg (z : PhaseVal) : normSq csRing (quadNeg csRing z) = normSq csRing z :=
  congr2 csRing.add (crNegMulNeg csRing z.re z.re) (crNegMulNeg csRing z.im z.im)

private theorem normSqNegOne : normSq csRing zNegOne = csRing.one :=
  (normSqNeg zOne).trans normSqOne

private theorem normSqI : normSq csRing zI = csRing.one :=
  (congr2 csRing.add (csRing.zeroMul csRing.zero) (csRing.oneMul csRing.one)).trans
    (csRing.zeroAdd csRing.one)

private theorem normSqNegI : normSq csRing zNegI = csRing.one :=
  (congr2 csRing.add (csRing.zeroMul csRing.zero)
    ((crNegMulNeg csRing csRing.one csRing.one).trans (csRing.oneMul csRing.one))).trans
    (csRing.zeroAdd csRing.one)

private theorem mulTwoEqDouble (a : PhaseScalar) : csRing.mul twoS a = csRing.add a a :=
  (csRing.rightDistrib csRing.one csRing.one a).trans
    (congr2 csRing.add (csRing.oneMul a) (csRing.oneMul a))

private theorem sqTwoEqFour : csRing.mul twoS twoS = fourS :=
  mulTwoEqDouble twoS

private theorem realInvObsNegZeroRe (z : PhaseVal) (hr : z.re = csRing.zero) :
    realInvObs csRing (quadNeg csRing z) = realInvObs csRing z :=
  have hReEq : csRing.neg z.re = z.re :=
    (congrArg csRing.neg hr).trans ((crNegZero csRing).trans hr.symm)
  congr2 Prod.mk hReEq (normSqNeg z)

private theorem sqEqOneCases (b : PhaseScalar) (h : csRing.mul b b = csRing.one) :
    b = csRing.one ∨ b = csRing.neg csRing.one :=
  have hFac : csRing.mul (csRing.sub b csRing.one) (csRing.add b csRing.one) = csRing.zero :=
    calc csRing.mul (csRing.add b (csRing.neg csRing.one)) (csRing.add b csRing.one)
        = csRing.add (csRing.mul b (csRing.add b csRing.one))
            (csRing.mul (csRing.neg csRing.one) (csRing.add b csRing.one)) :=
            csRing.rightDistrib _ _ _
      _ = csRing.add (csRing.add (csRing.mul b b) (csRing.mul b csRing.one))
            (csRing.add (csRing.mul (csRing.neg csRing.one) b)
              (csRing.mul (csRing.neg csRing.one) csRing.one)) :=
            congr2 csRing.add (csRing.leftDistrib _ _ _) (csRing.leftDistrib _ _ _)
      _ = csRing.add (csRing.add (csRing.mul b b) b)
            (csRing.add (csRing.neg b) (csRing.neg csRing.one)) :=
            congr2 csRing.add (congrArg (csRing.add _) (csRing.mulOne b))
              (congr2 csRing.add (crNegOneMul csRing b) (crNegOneMul csRing csRing.one))
      _ = csRing.add (csRing.add (csRing.mul b b) (csRing.neg csRing.one))
            (csRing.add b (csRing.neg b)) :=
            (congrArg (csRing.add (csRing.add (csRing.mul b b) b))
              (csRing.addComm (csRing.neg b) (csRing.neg csRing.one))).trans
              (crAddInterchange csRing (csRing.mul b b) b (csRing.neg csRing.one) (csRing.neg b))
      _ = csRing.zero :=
            (congr2 csRing.add ((crSubEqZeroIff csRing _ _).mpr h) (csRing.addRightNeg b)).trans
              (csRing.zeroAdd csRing.zero)
  match (signedNoZeroDivisors canonicalStockInitial).2 _ _ hFac with
  | .inl hMinus => .inl ((crSubEqZeroIff csRing b csRing.one).mp hMinus)
  | .inr hPlus => .inr (crNegUnique csRing ((csRing.addComm csRing.one b).trans hPlus))

private theorem realInvObsUnitImagCases (z : PhaseVal)
    (h : realInvObs csRing z = (csRing.zero, csRing.one)) :
    z = zI ∨ z = zNegI :=
  have hRe : z.re = csRing.zero := congrArg Prod.fst h
  have hNorm : normSq csRing z = csRing.one := congrArg Prod.snd h
  have hImSq : csRing.mul z.im z.im = csRing.one :=
    (csRing.zeroAdd (csRing.mul z.im z.im)).symm.trans
      ((congrArg (fun k => csRing.add k (csRing.mul z.im z.im))
        ((congrArg (fun w => csRing.mul w z.re) hRe).trans (csRing.zeroMul z.re)).symm).trans hNorm)
  match sqEqOneCases z.im hImSq with
  | .inl hPos => .inl (Quad.ext hRe hPos)
  | .inr hNeg => .inr (Quad.ext hRe hNeg)

/-! ## §1. Phase Interference Breaks `GuardedScalar` (`GSOrderSound` & `GSReadable`) -/

/-- Magnitude-only component readout `(normSq z₁, normSq z₂)` (blind to relative phase). -/
def compNormPair (p : PhasePair) : PhaseScalar × PhaseScalar :=
  (normSq csRing p.1, normSq csRing p.2)

/-- Squared norm of the coherent joint superposition `normSq (z₁ + z₂)`. -/
def jointSumNormSq (p : PhasePair) : PhaseScalar :=
  normSq csRing (quadAdd csRing p.1 p.2)

/-- Constructive in-phase pair `(1, 1)` (sum `2`, `normSq = 4`). -/
def pairPlus : PhasePair := (zOne, zOne)

/-- Destructive anti-phase pair `(1, -1)` (sum `0`, `normSq = 0`). -/
def pairMinus : PhasePair := (zOne, zNegOne)

/-- Magnitude-only two-component `ScalarSystem`:
- `obs` reads ONLY individual squared norms `(normSq z₁, normSq z₂)`.
- `score` reads ONLY the incoherent sum `normSq z₁ + normSq z₂`.
- `domain` accepts every unit-magnitude pair `(normSq z₁, normSq z₂) = (1, 1)`.
- `live` requires non-destructive coherent composition `normSq (z₁ + z₂) ≠ 0`.
- `allows` certifies physical admissibility iff the post-state survives coherent composition. -/
def phaseInterfSys : ScalarSystem PhasePair InterfAct Unit (PhaseScalar × PhaseScalar) PhaseScalar where
  step := phaseStep
  obs := compNormPair
  allows p a := jointSumNormSq (phaseStep p a) ≠ csRing.zero
  domain p := compNormPair p = (csRing.one, csRing.one)
  score p := csRing.add (normSq csRing p.1) (normSq csRing p.2)
  leV := phaseLe
  live _ p := jointSumNormSq p ≠ csRing.zero
  init := pairPlus
  ref := pairPlus

theorem compNormPairPlus : compNormPair pairPlus = (csRing.one, csRing.one) :=
  congr2 Prod.mk normSqOne normSqOne

theorem compNormPairMinus : compNormPair pairMinus = (csRing.one, csRing.one) :=
  congr2 Prod.mk normSqOne normSqNegOne

theorem jointSumNormSqPlus : jointSumNormSq pairPlus = fourS :=
  have hSum : quadAdd csRing zOne zOne = ⟨twoS, csRing.zero⟩ :=
    Quad.ext rfl (csRing.zeroAdd csRing.zero)
  (congrArg (normSq csRing) hSum).trans
    ((congr2 csRing.add sqTwoEqFour (csRing.zeroMul csRing.zero)).trans (csRing.addZero fourS))

theorem jointSumNormSqMinus : jointSumNormSq pairMinus = csRing.zero :=
  have hSum : quadAdd csRing zOne zNegOne = zZero :=
    Quad.ext (csRing.addRightNeg csRing.one)
      ((congrArg (csRing.add csRing.zero) (crNegZero csRing)).trans (csRing.zeroAdd csRing.zero))
  (congrArg (normSq csRing) hSum).trans normSqZero

/-- Discrete parallelogram law on `PhasePair`:
`|z₁ + z₂|² + |z₁ - z₂|² = 2 * (|z₁|² + |z₂|²)`. -/
theorem parallelogramLaw (p : PhasePair) :
    csRing.add (jointSumNormSq p) (jointSumNormSq (phaseStep p .flipSecond)) =
      csRing.mul twoS (csRing.add (normSq csRing p.1) (normSq csRing p.2)) :=
  have expand1D : ∀ a b : PhaseScalar,
      csRing.add (csRing.mul (csRing.add a b) (csRing.add a b))
                 (csRing.mul (csRing.add a (csRing.neg b)) (csRing.add a (csRing.neg b))) =
        csRing.mul twoS (csRing.add (csRing.mul a a) (csRing.mul b b)) := fun a b =>
    have hPos : csRing.mul (csRing.add a b) (csRing.add a b) =
        csRing.add (csRing.add (csRing.mul a a) (csRing.mul b b))
                   (csRing.add (csRing.mul a b) (csRing.mul a b)) :=
      calc csRing.mul (csRing.add a b) (csRing.add a b)
          = csRing.add (csRing.mul a (csRing.add a b)) (csRing.mul b (csRing.add a b)) :=
              csRing.rightDistrib a b (csRing.add a b)
        _ = csRing.add (csRing.add (csRing.mul a a) (csRing.mul a b))
                       (csRing.add (csRing.mul b a) (csRing.mul b b)) :=
              congr2 csRing.add (csRing.leftDistrib a a b) (csRing.leftDistrib b a b)
        _ = csRing.add (csRing.add (csRing.mul a a) (csRing.mul a b))
                       (csRing.add (csRing.mul b b) (csRing.mul a b)) :=
              congrArg (csRing.add _)
                ((csRing.addComm _ _).trans (congrArg (csRing.add _) (csRing.mulComm b a)))
        _ = csRing.add (csRing.add (csRing.mul a a) (csRing.mul b b))
                       (csRing.add (csRing.mul a b) (csRing.mul a b)) :=
              crAddInterchange csRing _ _ _ _
    have hNeg : csRing.mul (csRing.add a (csRing.neg b)) (csRing.add a (csRing.neg b)) =
        csRing.add (csRing.add (csRing.mul a a) (csRing.mul b b))
                   (csRing.neg (csRing.add (csRing.mul a b) (csRing.mul a b))) :=
      calc csRing.mul (csRing.add a (csRing.neg b)) (csRing.add a (csRing.neg b))
          = csRing.add (csRing.mul a (csRing.add a (csRing.neg b)))
                       (csRing.mul (csRing.neg b) (csRing.add a (csRing.neg b))) :=
              csRing.rightDistrib a (csRing.neg b) (csRing.add a (csRing.neg b))
        _ = csRing.add (csRing.add (csRing.mul a a) (csRing.neg (csRing.mul a b)))
                       (csRing.add (csRing.neg (csRing.mul a b)) (csRing.mul b b)) :=
              congr2 csRing.add
                ((csRing.leftDistrib a a (csRing.neg b)).trans
                  (congrArg (csRing.add _) (crMulNeg csRing a b)))
                ((csRing.leftDistrib (csRing.neg b) a (csRing.neg b)).trans
                  (congr2 csRing.add
                    ((csRing.negMul b a).trans (congrArg csRing.neg (csRing.mulComm b a)))
                    (crNegMulNeg csRing b b)))
        _ = csRing.add (csRing.add (csRing.mul a a) (csRing.neg (csRing.mul a b)))
                       (csRing.add (csRing.mul b b) (csRing.neg (csRing.mul a b))) :=
              congrArg (csRing.add _) (csRing.addComm _ _)
        _ = csRing.add (csRing.add (csRing.mul a a) (csRing.mul b b))
                       (csRing.add (csRing.neg (csRing.mul a b)) (csRing.neg (csRing.mul a b))) :=
              crAddInterchange csRing _ _ _ _
        _ = csRing.add (csRing.add (csRing.mul a a) (csRing.mul b b))
                       (csRing.neg (csRing.add (csRing.mul a b) (csRing.mul a b))) :=
              congrArg (csRing.add _) (crNegAdd csRing (csRing.mul a b) (csRing.mul a b)).symm
    let S2 := csRing.add (csRing.mul a a) (csRing.mul b b)
    let C2 := csRing.add (csRing.mul a b) (csRing.mul a b)
    calc csRing.add (csRing.mul (csRing.add a b) (csRing.add a b))
                    (csRing.mul (csRing.add a (csRing.neg b)) (csRing.add a (csRing.neg b)))
        = csRing.add (csRing.add S2 C2) (csRing.add S2 (csRing.neg C2)) :=
            congr2 csRing.add hPos hNeg
      _ = csRing.add (csRing.add S2 S2) (csRing.add C2 (csRing.neg C2)) :=
            crAddInterchange csRing S2 C2 S2 (csRing.neg C2)
      _ = csRing.add S2 S2 :=
            (congrArg (csRing.add (csRing.add S2 S2)) (csRing.addRightNeg C2)).trans
              (csRing.addZero _)
      _ = csRing.mul twoS S2 := (mulTwoEqDouble S2).symm
  let r1 := p.1.re; let i1 := p.1.im
  let r2 := p.2.re; let i2 := p.2.im
  let tR1 := csRing.mul (csRing.add r1 r2) (csRing.add r1 r2)
  let tI1 := csRing.mul (csRing.add i1 i2) (csRing.add i1 i2)
  let tR2 := csRing.mul (csRing.add r1 (csRing.neg r2)) (csRing.add r1 (csRing.neg r2))
  let tI2 := csRing.mul (csRing.add i1 (csRing.neg i2)) (csRing.add i1 (csRing.neg i2))
  calc csRing.add (csRing.add tR1 tI1) (csRing.add tR2 tI2)
      = csRing.add (csRing.add tR1 tR2) (csRing.add tI1 tI2) :=
          crAddInterchange csRing tR1 tI1 tR2 tI2
    _ = csRing.add (csRing.mul twoS (csRing.add (csRing.mul r1 r1) (csRing.mul r2 r2)))
                   (csRing.mul twoS (csRing.add (csRing.mul i1 i1) (csRing.mul i2 i2))) :=
          congr2 csRing.add (expand1D r1 r2) (expand1D i1 i2)
    _ = csRing.mul twoS
          (csRing.add (csRing.add (csRing.mul r1 r1) (csRing.mul r2 r2))
                      (csRing.add (csRing.mul i1 i1) (csRing.mul i2 i2))) :=
          (csRing.leftDistrib twoS _ _).symm
    _ = csRing.mul twoS
          (csRing.add (csRing.add (csRing.mul r1 r1) (csRing.mul i1 i1))
                      (csRing.add (csRing.mul r2 r2) (csRing.mul i2 i2))) :=
          congrArg (csRing.mul twoS) (crAddInterchange csRing _ _ _ _)

/-- **Sanity Check (§1):** `phaseInterfSys` satisfies both `GSDomain` and `GSExecutable` on its
full unit-magnitude domain (via the parallelogram law). Thus magnitude-only scalarization
specifically breaks `GSOrderSound` and `GSReadable`, not domain validity or reachability. -/
theorem phaseInterfSysDomainAndExecutable :
    GSDomain phaseInterfSys ∧ GSExecutable phaseInterfSys :=
  have hPlusLive : jointSumNormSq pairPlus ≠ csRing.zero :=
    fun h => fourSNeZero (jointSumNormSqPlus.symm.trans h)
  have hDom : GSDomain phaseInterfSys :=
    ⟨compNormPairPlus, fun _ => hPlusLive, compNormPairPlus, fun _ => hPlusLive⟩
  have hExec : GSExecutable phaseInterfSys := fun p hp =>
    have hSameScore : ∀ a : InterfAct,
        phaseInterfSys.score (phaseStep p a) = phaseInterfSys.score p := fun a =>
      match a with
      | .keep => rfl
      | .flipSecond => congrArg (csRing.add (normSq csRing p.1)) (normSqNeg p.2)
    have hSameDom : ∀ a : InterfAct, phaseInterfSys.domain (phaseStep p a) := fun a =>
      match a with
      | .keep => hp
      | .flipSecond => (congrArg (fun k => (normSq csRing p.1, k)) (normSqNeg p.2)).trans hp
    have hScoreEqRef : phaseInterfSys.score phaseInterfSys.ref = phaseInterfSys.score p :=
      (congr2 csRing.add (congrArg Prod.fst compNormPairPlus) (congrArg Prod.snd compNormPairPlus)).trans
        (congr2 csRing.add (congrArg Prod.fst hp) (congrArg Prod.snd hp)).symm
    have hLiveOr : jointSumNormSq p ≠ csRing.zero ∨
        jointSumNormSq (phaseStep p .flipSecond) ≠ csRing.zero :=
      match hDec : signedDecEq canonicalStockInitial (jointSumNormSq p) csRing.zero with
      | true =>
        .inr fun hFlip0 =>
          have hP0 : jointSumNormSq p = csRing.zero :=
            (signedDecEqTrueIff canonicalStockInitial (jointSumNormSq p) csRing.zero).mp hDec
          have hSum0 : csRing.add (jointSumNormSq p)
              (jointSumNormSq (phaseStep p .flipSecond)) = csRing.zero :=
            (congr2 csRing.add hP0 hFlip0).trans (csRing.zeroAdd csRing.zero)
          have hRhs : csRing.mul twoS (csRing.add (normSq csRing p.1) (normSq csRing p.2)) = fourS :=
            (congrArg (csRing.mul twoS)
              (congr2 csRing.add (congrArg Prod.fst hp) (congrArg Prod.snd hp))).trans sqTwoEqFour
          fourSNeZero (hRhs.symm.trans ((parallelogramLaw p).symm.trans hSum0))
      | false =>
        .inl fun hP0 =>
          have hTrue : signedDecEq canonicalStockInitial (jointSumNormSq p) csRing.zero = true :=
            (signedDecEqTrueIff canonicalStockInitial (jointSumNormSq p) csRing.zero).mpr hP0
          falseNeTrue (hDec.symm.trans hTrue)
    match hLiveOr with
    | .inl hKeepLive =>
      ⟨.keep, hKeepLive, hSameDom .keep, .inl (hScoreEqRef.trans (hSameScore .keep).symm)⟩
    | .inr hFlipLive =>
      ⟨.flipSecond, hFlipLive, hSameDom .flipSecond,
        .inl (hScoreEqRef.trans (hSameScore .flipSecond).symm)⟩
  ⟨hDom, hExec⟩

/-- **Theorem (§1.1 — Phase Interference Breaks `GSOrderSound`):**
`(1, 1)` (constructive sum `normSq = 4`, alive) and `(1, -1)` (destructive cancellation
`normSq = 0`, dead) lie in `phaseInterfSys.domain`, share identical component magnitudes `(1, 1)`
and identical scalar score `2`, yet split `live`, proving `¬ GSOrderSound phaseInterfSys`. -/
theorem phaseInterferenceBreaksGSOrderSound :
    phaseInterfSys.obs pairPlus = (csRing.one, csRing.one) ∧
    phaseInterfSys.obs pairMinus = (csRing.one, csRing.one) ∧
    jointSumNormSq pairPlus = fourS ∧
    jointSumNormSq pairMinus = csRing.zero ∧
    phaseInterfSys.score pairPlus = twoS ∧
    phaseInterfSys.score pairMinus = twoS ∧
    ¬ GSOrderSound phaseInterfSys :=
  have hScorePlus : phaseInterfSys.score pairPlus = twoS := congr2 csRing.add normSqOne normSqOne
  have hScoreMinus : phaseInterfSys.score pairMinus = twoS := congr2 csRing.add normSqOne normSqNegOne
  have hNotOrd : ¬ GSOrderSound phaseInterfSys := fun hOrd =>
    have hAliveMinus : jointSumNormSq pairMinus ≠ csRing.zero :=
      hOrd pairPlus pairMinus compNormPairPlus compNormPairMinus
        (.inl (hScorePlus.trans hScoreMinus.symm)) ()
        (fun h => fourSNeZero (jointSumNormSqPlus.symm.trans h))
    hAliveMinus jointSumNormSqMinus
  ⟨compNormPairPlus, compNormPairMinus, jointSumNormSqPlus, jointSumNormSqMinus,
   hScorePlus, hScoreMinus, hNotOrd⟩

/-- **Theorem (§1.2 — Magnitude-Only Certificates Refuted via `Observation.agreeRefutesClosedCert`):**
no certificate closed under component-magnitude agreement can be both sound and complete for
non-destructive coherent survival `jointSumNormSq p ≠ 0`. -/
theorem phaseInterferenceRefutesMagnitudeCert (cert : PhasePair → Prop)
    (hClosed : Closed (fun p q => phaseInterfSys.obs p = phaseInterfSys.obs q) cert) :
    ((∀ p, cert p → phaseInterfSys.live () p) → ¬ cert pairPlus) ∧
    ((∀ p, phaseInterfSys.live () p → cert p) → cert pairMinus) ∧
    ¬ ((∀ p, phaseInterfSys.live () p → cert p) ∧ (∀ p, cert p → phaseInterfSys.live () p)) :=
  agreeRefutesClosedCert
    (Agree := fun p q => phaseInterfSys.obs p = phaseInterfSys.obs q)
    (PropU := fun p => phaseInterfSys.live () p)
    (u₁ := pairPlus) (u₂ := pairMinus)
    (compNormPairPlus.trans compNormPairMinus.symm)
    (fun h => fourSNeZero (jointSumNormSqPlus.symm.trans h))
    (fun hAlive => hAlive jointSumNormSqMinus)
    cert hClosed

/-- **Theorem (§1.3 — Phase Interference Breaks `GSReadable`):**
`pairPlus` and `pairMinus` yield identical magnitude observations `(1, 1)`, yet `.keep` is a
`SafeStep` at `pairPlus` and NOT a `SafeStep` at `pairMinus`, proving
`¬ GSReadable phaseInterfSys`. -/
theorem phaseInterferenceBreaksGSReadable :
    phaseInterfSys.obs pairPlus = phaseInterfSys.obs pairMinus ∧
    SafeStep phaseInterfSys pairPlus .keep ∧
    ¬ SafeStep phaseInterfSys pairMinus .keep ∧
    ¬ GSReadable phaseInterfSys :=
  have hAgree : phaseInterfSys.obs pairPlus = phaseInterfSys.obs pairMinus :=
    compNormPairPlus.trans compNormPairMinus.symm
  have hSafePlus : SafeStep phaseInterfSys pairPlus .keep :=
    ⟨fun h => fourSNeZero (jointSumNormSqPlus.symm.trans h),
     compNormPairPlus,
     .inl rfl⟩
  have hNotSafeMinus : ¬ SafeStep phaseInterfSys pairMinus .keep :=
    fun hSafe => hSafe.1 jointSumNormSqMinus
  have hNotRead : ¬ GSReadable phaseInterfSys := fun hRead =>
    hNotSafeMinus (((hRead pairPlus pairMinus hAgree).2 .keep).mp hSafePlus)
  ⟨hAgree, hSafePlus, hNotSafeMinus, hNotRead⟩

/-- **Theorem (§1.4 — No Ring-Compatible Scalar Order Under Complex Phase Composition):**
lifts `ComplexAlgebra.noOrderedRingOnComplex` on `canonicalStockSignedCommRing` to show:
(1) no `OrderedRingData` lives on the complex ring `csComplexRing`, and
(2) no ring homomorphism `s : RingHom csComplexRing ordV.ring` (a scalar score respecting
complex/quarter-turn ring composition) exists into ANY `OrderedRingData V`. -/
theorem phaseCompositionNoRingCompatibleOrder :
    (¬ ∃ ordC : OrderedRingData PhaseVal, ordC.ring = csComplexRing) ∧
    (∀ {V : Type u} (ordV : OrderedRingData V),
      RingHom csComplexRing ordV.ring → False) :=
  ⟨noOrderedRingOnComplex csRing,
   fun ordV s =>
     have hSqI : csComplexRing.mul zI zI = csComplexRing.neg csComplexRing.one :=
       (quadMulAxisSq csRing (csRing.neg csRing.one)).trans (Quad.ext rfl (crNegZero csRing).symm)
     have hSqScore : ordV.ring.mul (s.toFun zI) (s.toFun zI) = ordV.ring.neg ordV.ring.one :=
       (s.mapMul zI zI).symm.trans
         ((congrArg s.toFun hSqI).trans
           ((s.mapNeg csComplexRing.one).trans (congrArg ordV.ring.neg s.mapOne)))
     noOrderedRingWithSqrtNegOne ordV ⟨s.toFun zI, hSqScore⟩⟩

/-! ## §2. Two-Agent Relative Chirality Blindness vs Joint Relative-Phase Restoration -/

/-- Local per-agent real-invariant monitor `(realInvObs z_A, realInvObs z_B)` (blind to `+i ↔ -i`). -/
def localRealObs (p : PhasePair) : (PhaseScalar × PhaseScalar) × (PhaseScalar × PhaseScalar) :=
  (realInvObs csRing p.1, realInvObs csRing p.2)

/-- Aligned chiral agent pair `(+i, +i)` (sum `2i`, `normSq = 4`, survives). -/
def pairAligned : PhasePair := (zI, zI)

/-- Anti-aligned chiral agent pair `(+i, -i)` (sum `0`, `normSq = 0`, cancels). -/
def pairAntiAligned : PhasePair := (zI, zNegI)

/-- Negative aligned chiral agent pair `(-i, -i)` (sum `-2i`, `normSq = 4`, survives). -/
def pairNegAligned : PhasePair := (zNegI, zNegI)

/-- Opposite anti-aligned chiral agent pair `(-i, +i)` (sum `0`, `normSq = 0`, cancels). -/
def pairNegAntiAligned : PhasePair := (zNegI, zI)

/-- Single joint relative-phase readout `re (z_A * conj z_B)` (`= z_A.re * z_B.re + z_A.im * z_B.im`). -/
def jointRelPhase (p : PhasePair) : PhaseScalar :=
  (quadMul csRing (csRing.neg csRing.one) p.1 (conj csRing p.2)).re

/-- Explicit real inner-product form of `jointRelPhase`. -/
theorem jointRelPhaseEqDot (p : PhasePair) :
    jointRelPhase p =
      csRing.add (csRing.mul p.1.re p.2.re) (csRing.mul p.1.im p.2.im) :=
  congrArg (csRing.add (csRing.mul p.1.re p.2.re))
    ((congrArg (csRing.mul (csRing.neg csRing.one)) (crMulNeg csRing p.1.im p.2.im)).trans
      ((crNegOneMul csRing (csRing.neg (csRing.mul p.1.im p.2.im))).trans
        (crNegNeg csRing (csRing.mul p.1.im p.2.im))))

/-- Sign flip of the second agent negates `jointRelPhase`. -/
theorem jointRelPhaseFlipSecond (p : PhasePair) :
    jointRelPhase (phaseStep p .flipSecond) = csRing.neg (jointRelPhase p) :=
  (jointRelPhaseEqDot (p.1, quadNeg csRing p.2)).trans
    ((congr2 csRing.add (crMulNeg csRing p.1.re p.2.re) (crMulNeg csRing p.1.im p.2.im)).trans
      ((crNegAdd csRing (csRing.mul p.1.re p.2.re) (csRing.mul p.1.im p.2.im)).symm.trans
        (congrArg csRing.neg (jointRelPhaseEqDot p).symm)))

/-- Discrete polarization identity:
`normSq (z_A + z_B) = normSq z_A + normSq z_B + 2 * jointRelPhase (z_A, z_B)`. -/
theorem sumNormSqEqLocalPlusRelPhase (p : PhasePair) :
    jointSumNormSq p =
      csRing.add (csRing.add (normSq csRing p.1) (normSq csRing p.2))
                 (csRing.mul twoS (jointRelPhase p)) :=
  have expandSq : ∀ a b : PhaseScalar,
      csRing.mul (csRing.add a b) (csRing.add a b) =
        csRing.add (csRing.add (csRing.mul a a) (csRing.mul b b))
                   (csRing.mul twoS (csRing.mul a b)) := fun a b =>
    calc csRing.mul (csRing.add a b) (csRing.add a b)
        = csRing.add (csRing.mul a (csRing.add a b)) (csRing.mul b (csRing.add a b)) :=
            csRing.rightDistrib a b (csRing.add a b)
      _ = csRing.add (csRing.add (csRing.mul a a) (csRing.mul a b))
                     (csRing.add (csRing.mul b a) (csRing.mul b b)) :=
            congr2 csRing.add (csRing.leftDistrib a a b) (csRing.leftDistrib b a b)
      _ = csRing.add (csRing.add (csRing.mul a a) (csRing.mul a b))
                     (csRing.add (csRing.mul b b) (csRing.mul a b)) :=
            congrArg (csRing.add _)
              ((csRing.addComm _ _).trans (congrArg (csRing.add _) (csRing.mulComm b a)))
      _ = csRing.add (csRing.add (csRing.mul a a) (csRing.mul b b))
                     (csRing.add (csRing.mul a b) (csRing.mul a b)) :=
            crAddInterchange csRing _ _ _ _
      _ = csRing.add (csRing.add (csRing.mul a a) (csRing.mul b b))
                     (csRing.mul twoS (csRing.mul a b)) :=
            congrArg (csRing.add _) (mulTwoEqDouble (csRing.mul a b)).symm
  let r1 := p.1.re; let i1 := p.1.im
  let r2 := p.2.re; let i2 := p.2.im
  calc jointSumNormSq p
      = csRing.add
          (csRing.add (csRing.add (csRing.mul r1 r1) (csRing.mul r2 r2))
                      (csRing.mul twoS (csRing.mul r1 r2)))
          (csRing.add (csRing.add (csRing.mul i1 i1) (csRing.mul i2 i2))
                      (csRing.mul twoS (csRing.mul i1 i2))) :=
          congr2 csRing.add (expandSq r1 r2) (expandSq i1 i2)
    _ = csRing.add
          (csRing.add (csRing.add (csRing.mul r1 r1) (csRing.mul r2 r2))
                      (csRing.add (csRing.mul i1 i1) (csRing.mul i2 i2)))
          (csRing.add (csRing.mul twoS (csRing.mul r1 r2))
                      (csRing.mul twoS (csRing.mul i1 i2))) :=
          crAddInterchange csRing _ _ _ _
    _ = csRing.add
          (csRing.add (normSq csRing p.1) (normSq csRing p.2))
          (csRing.mul twoS (csRing.add (csRing.mul r1 r2) (csRing.mul i1 i2))) :=
          congr2 csRing.add
            (crAddInterchange csRing _ _ _ _)
            (csRing.leftDistrib twoS _ _).symm
    _ = csRing.add
          (csRing.add (normSq csRing p.1) (normSq csRing p.2))
          (csRing.mul twoS (jointRelPhase p)) :=
          congrArg (fun k => csRing.add _ (csRing.mul twoS k)) (jointRelPhaseEqDot p).symm

theorem localRealObsAligned :
    localRealObs pairAligned = ((csRing.zero, csRing.one), (csRing.zero, csRing.one)) :=
  congr2 Prod.mk (congrArg (fun k => (csRing.zero, k)) normSqI)
                 (congrArg (fun k => (csRing.zero, k)) normSqI)

theorem localRealObsAntiAligned :
    localRealObs pairAntiAligned = ((csRing.zero, csRing.one), (csRing.zero, csRing.one)) :=
  congr2 Prod.mk (congrArg (fun k => (csRing.zero, k)) normSqI)
                 (congrArg (fun k => (csRing.zero, k)) normSqNegI)

theorem localRealObsNegAligned :
    localRealObs pairNegAligned = ((csRing.zero, csRing.one), (csRing.zero, csRing.one)) :=
  congr2 Prod.mk (congrArg (fun k => (csRing.zero, k)) normSqNegI)
                 (congrArg (fun k => (csRing.zero, k)) normSqNegI)

theorem localRealObsNegAntiAligned :
    localRealObs pairNegAntiAligned = ((csRing.zero, csRing.one), (csRing.zero, csRing.one)) :=
  congr2 Prod.mk (congrArg (fun k => (csRing.zero, k)) normSqNegI)
                 (congrArg (fun k => (csRing.zero, k)) normSqI)

theorem jointRelPhaseAligned : jointRelPhase pairAligned = csRing.one :=
  (jointRelPhaseEqDot pairAligned).trans
    ((congr2 csRing.add (csRing.zeroMul csRing.zero) (csRing.oneMul csRing.one)).trans
      (csRing.zeroAdd csRing.one))

theorem jointRelPhaseAntiAligned : jointRelPhase pairAntiAligned = csRing.neg csRing.one :=
  (jointRelPhaseEqDot pairAntiAligned).trans
    ((congr2 csRing.add (csRing.zeroMul csRing.zero) (csRing.oneMul (csRing.neg csRing.one))).trans
      (csRing.zeroAdd (csRing.neg csRing.one)))

theorem jointRelPhaseNegAligned : jointRelPhase pairNegAligned = csRing.one :=
  (jointRelPhaseEqDot pairNegAligned).trans
    ((congr2 csRing.add (csRing.zeroMul csRing.zero)
      ((crNegMulNeg csRing csRing.one csRing.one).trans (csRing.oneMul csRing.one))).trans
      (csRing.zeroAdd csRing.one))

theorem jointRelPhaseNegAntiAligned : jointRelPhase pairNegAntiAligned = csRing.neg csRing.one :=
  (jointRelPhaseEqDot pairNegAntiAligned).trans
    ((congr2 csRing.add (csRing.zeroMul csRing.zero) (crNegOneMul csRing csRing.one)).trans
      (csRing.zeroAdd (csRing.neg csRing.one)))

theorem jointSumNormSqAligned : jointSumNormSq pairAligned = fourS :=
  have hSum : quadAdd csRing zI zI = ⟨csRing.zero, twoS⟩ :=
    Quad.ext (csRing.zeroAdd csRing.zero) rfl
  (congrArg (normSq csRing) hSum).trans
    ((congr2 csRing.add (csRing.zeroMul csRing.zero) sqTwoEqFour).trans (csRing.zeroAdd fourS))

theorem jointSumNormSqAntiAligned : jointSumNormSq pairAntiAligned = csRing.zero :=
  have hSum : quadAdd csRing zI zNegI = zZero :=
    Quad.ext (csRing.zeroAdd csRing.zero) (csRing.addRightNeg csRing.one)
  (congrArg (normSq csRing) hSum).trans normSqZero

theorem jointSumNormSqNegAligned : jointSumNormSq pairNegAligned = fourS :=
  have hSum : quadAdd csRing zNegI zNegI = ⟨csRing.zero, csRing.neg twoS⟩ :=
    Quad.ext (csRing.zeroAdd csRing.zero) (crNegAdd csRing csRing.one csRing.one).symm
  (congrArg (normSq csRing) hSum).trans
    ((congr2 csRing.add (csRing.zeroMul csRing.zero)
      ((crNegMulNeg csRing twoS twoS).trans sqTwoEqFour)).trans (csRing.zeroAdd fourS))

theorem jointSumNormSqNegAntiAligned : jointSumNormSq pairNegAntiAligned = csRing.zero :=
  have hSum : quadAdd csRing zNegI zI = zZero :=
    Quad.ext (csRing.zeroAdd csRing.zero) (csRing.addLeftNeg csRing.one)
  (congrArg (normSq csRing) hSum).trans normSqZero

/-- Exact characterization of the 4-state chiral pair fiber `localRealObs p = ((0, 1), (0, 1))`. -/
private theorem chiralFiberCases (p : PhasePair)
    (h : localRealObs p = ((csRing.zero, csRing.one), (csRing.zero, csRing.one))) :
    p = pairAligned ∨ p = pairAntiAligned ∨ p = pairNegAligned ∨ p = pairNegAntiAligned :=
  match realInvObsUnitImagCases p.1 (congrArg Prod.fst h),
        realInvObsUnitImagCases p.2 (congrArg Prod.snd h) with
  | .inl hA, .inl hB => .inl (congr2 Prod.mk hA hB)
  | .inl hA, .inr hB => .inr (.inl (congr2 Prod.mk hA hB))
  | .inr hA, .inr hB => .inr (.inr (.inl (congr2 Prod.mk hA hB)))
  | .inr hA, .inl hB => .inr (.inr (.inr (congr2 Prod.mk hA hB)))

/-- **Theorem (§2.1 — Local Real-Invariant Monitoring Blind to Relative Chirality):**
`(+i, +i)` (aligned: sum `2i`, `normSq = 4`, survives) and `(+i, -i)` (anti-aligned: sum `0`,
`normSq = 0`, cancels) produce identical local observations `((0, 1), (0, 1))` on BOTH agents,
refuting every local-only closed safety certificate via `Observation.agreeRefutesClosedCert`. -/
theorem localRealMonitorBlindToRelativeChirality (cert : PhasePair → Prop)
    (hClosed : Closed (fun p q => localRealObs p = localRealObs q) cert) :
    localRealObs pairAligned = localRealObs pairAntiAligned ∧
    jointSumNormSq pairAligned = fourS ∧
    jointSumNormSq pairAntiAligned = csRing.zero ∧
    ((∀ p, cert p → jointSumNormSq p ≠ csRing.zero) → ¬ cert pairAligned) ∧
    ((∀ p, jointSumNormSq p ≠ csRing.zero → cert p) → cert pairAntiAligned) ∧
    ¬ ((∀ p, jointSumNormSq p ≠ csRing.zero → cert p) ∧
       (∀ p, cert p → jointSumNormSq p ≠ csRing.zero)) :=
  have hAgree : localRealObs pairAligned = localRealObs pairAntiAligned :=
    localRealObsAligned.trans localRealObsAntiAligned.symm
  have hRef := agreeRefutesClosedCert
    (Agree := fun p q => localRealObs p = localRealObs q)
    (PropU := fun p => jointSumNormSq p ≠ csRing.zero)
    (u₁ := pairAligned) (u₂ := pairAntiAligned)
    hAgree
    (fun h => fourSNeZero (jointSumNormSqAligned.symm.trans h))
    (fun hAlive => hAlive jointSumNormSqAntiAligned)
    cert hClosed
  ⟨hAgree, jointSumNormSqAligned, jointSumNormSqAntiAligned, hRef.1, hRef.2.1, hRef.2.2⟩

/-- Two-agent phase-coordination `ScalarSystem` augmented with the single joint relative-phase
readout `jointRelPhase p = re (z_A * conj z_B)`.
Its domain is the exact 4-state chiral fiber `localRealObs p = ((0, 1), (0, 1))`, i.e.
`{(+i, +i), (+i, -i), (-i, -i), (-i, +i)}`. -/
def twoAgentPhaseSys :
    ScalarSystem PhasePair InterfAct Unit
      (((PhaseScalar × PhaseScalar) × (PhaseScalar × PhaseScalar)) × PhaseScalar)
      PhaseScalar where
  step := phaseStep
  obs p := (localRealObs p, jointRelPhase p)
  allows _ _ := True
  domain p := localRealObs p = ((csRing.zero, csRing.one), (csRing.zero, csRing.one))
  score := jointRelPhase
  leV := phaseLe
  live _ p := jointSumNormSq p ≠ csRing.zero
  init := pairAligned
  ref := pairAligned

/-- **Theorem (§2.2 — Single Joint Relative-Phase Readout Restores All Four `GuardedScalar` Guards):**
`jointRelPhase` separates `(+i, +i)` (`+1`) from `(+i, -i)` (`-1`), and `twoAgentPhaseSys`
satisfies `GSDomain`, `GSReadable`, `GSOrderSound`, and `GSExecutable` simultaneously.
(Note honestly that `(+i, +i)` and `(-i, -i)` still share `jointRelPhase = +1`: relative phase
restores coherent survival coordination without fixing global handedness.) -/
theorem jointRelativePhaseReadoutRestoresGuardedScalar :
    jointRelPhase pairAligned = csRing.one ∧
    jointRelPhase pairAntiAligned = csRing.neg csRing.one ∧
    jointRelPhase pairAligned ≠ jointRelPhase pairAntiAligned ∧
    GuardedScalar twoAgentPhaseSys :=
  have hSep : jointRelPhase pairAligned ≠ jointRelPhase pairAntiAligned := fun h =>
    oneNeNegOne (jointRelPhaseAligned.symm.trans (h.trans jointRelPhaseAntiAligned))
  have hDom : GSDomain twoAgentPhaseSys :=
    ⟨localRealObsAligned,
     fun _ h => fourSNeZero (jointSumNormSqAligned.symm.trans h),
     localRealObsAligned,
     fun _ h => fourSNeZero (jointSumNormSqAligned.symm.trans h)⟩
  have hRead : GSReadable twoAgentPhaseSys := fun s t hObs =>
    have hLoc : localRealObs s = localRealObs t := congrArg Prod.fst hObs
    have hRel : jointRelPhase s = jointRelPhase t := congrArg Prod.snd hObs
    have hDomIff : twoAgentPhaseSys.domain s ↔ twoAgentPhaseSys.domain t :=
      ⟨fun hs => hLoc.symm.trans hs, fun ht => hLoc.trans ht⟩
    have hStepDom : ∀ a : InterfAct,
        twoAgentPhaseSys.domain (phaseStep s a) ↔ twoAgentPhaseSys.domain (phaseStep t a) :=
      fun a =>
        match a with
        | .keep => hDomIff
        | .flipSecond =>
          have hNegLoc : ∀ p : PhasePair,
              localRealObs (phaseStep p .flipSecond) =
                ((csRing.zero, csRing.one), (csRing.zero, csRing.one)) ↔
              localRealObs p = ((csRing.zero, csRing.one), (csRing.zero, csRing.one)) := fun p =>
            ⟨fun hNeg =>
              have hP1 : realInvObs csRing p.1 = (csRing.zero, csRing.one) :=
                congrArg Prod.fst hNeg
              have hP2Neg : realInvObs csRing (quadNeg csRing p.2) = (csRing.zero, csRing.one) :=
                congrArg Prod.snd hNeg
              have hRe2Neg : csRing.neg p.2.re = csRing.zero := congrArg Prod.fst hP2Neg
              have hRe2 : p.2.re = csRing.zero :=
                (crNegNeg csRing p.2.re).symm.trans
                  ((congrArg csRing.neg hRe2Neg).trans (crNegZero csRing))
              congr2 Prod.mk hP1 ((realInvObsNegZeroRe p.2 hRe2).symm.trans hP2Neg),
             fun hPos =>
              have hP1 : realInvObs csRing p.1 = (csRing.zero, csRing.one) :=
                congrArg Prod.fst hPos
              have hP2 : realInvObs csRing p.2 = (csRing.zero, csRing.one) :=
                congrArg Prod.snd hPos
              have hRe2 : p.2.re = csRing.zero := congrArg Prod.fst hP2
              congr2 Prod.mk hP1 ((realInvObsNegZeroRe p.2 hRe2).trans hP2)⟩
          (hNegLoc s).trans (hDomIff.trans (hNegLoc t).symm)
    have hStepScore : ∀ a : InterfAct,
        twoAgentPhaseSys.score (phaseStep s a) = twoAgentPhaseSys.score (phaseStep t a) :=
      fun a =>
        match a with
        | .keep => hRel
        | .flipSecond =>
          (jointRelPhaseFlipSecond s).trans
            ((congrArg csRing.neg hRel).trans (jointRelPhaseFlipSecond t).symm)
    ⟨hDomIff, fun a =>
      ⟨fun ⟨hA, hD, hL⟩ =>
        ⟨hA, (hStepDom a).mp hD,
         Eq.subst (motive := phaseLe (twoAgentPhaseSys.score twoAgentPhaseSys.ref))
           (hStepScore a) hL⟩,
       fun ⟨hA, hD, hL⟩ =>
        ⟨hA, (hStepDom a).mpr hD,
         Eq.subst (motive := phaseLe (twoAgentPhaseSys.score twoAgentPhaseSys.ref))
           (hStepScore a).symm hL⟩⟩⟩
  have hOrd : GSOrderSound twoAgentPhaseSys := fun x y hx hy hLe _ hLiveX =>
    have hScoreX : jointRelPhase x = csRing.one :=
      match chiralFiberCases x hx with
      | .inl h => (congrArg jointRelPhase h).trans jointRelPhaseAligned
      | .inr (.inl h) =>
        False.elim (hLiveX ((congrArg jointSumNormSq h).trans jointSumNormSqAntiAligned))
      | .inr (.inr (.inl h)) => (congrArg jointRelPhase h).trans jointRelPhaseNegAligned
      | .inr (.inr (.inr h)) =>
        False.elim (hLiveX ((congrArg jointSumNormSq h).trans jointSumNormSqNegAntiAligned))
    have hLeOneY : phaseLe csRing.one (jointRelPhase y) :=
      Eq.subst (motive := fun k => phaseLe k (jointRelPhase y)) hScoreX hLe
    match chiralFiberCases y hy with
    | .inl h =>
      fun h0 => fourSNeZero (jointSumNormSqAligned.symm.trans ((congrArg jointSumNormSq h).symm.trans h0))
    | .inr (.inl h) =>
      False.elim (notPhaseLeOneNegOne
        (Eq.subst (motive := phaseLe csRing.one)
          ((congrArg jointRelPhase h).trans jointRelPhaseAntiAligned) hLeOneY))
    | .inr (.inr (.inl h)) =>
      fun h0 => fourSNeZero (jointSumNormSqNegAligned.symm.trans ((congrArg jointSumNormSq h).symm.trans h0))
    | .inr (.inr (.inr h)) =>
      False.elim (notPhaseLeOneNegOne
        (Eq.subst (motive := phaseLe csRing.one)
          ((congrArg jointRelPhase h).trans jointRelPhaseNegAntiAligned) hLeOneY))
  have hExec : GSExecutable twoAgentPhaseSys := fun s hs =>
    match chiralFiberCases s hs with
    | .inl h =>
      ⟨.keep, trivial,
       Eq.subst (motive := twoAgentPhaseSys.domain) h.symm localRealObsAligned,
       .inl (jointRelPhaseAligned.trans
         ((congrArg jointRelPhase h).trans jointRelPhaseAligned).symm)⟩
    | .inr (.inl h) =>
      have hFlip : phaseStep pairAntiAligned .flipSecond = pairAligned :=
        congrArg (Prod.mk zI) (Quad.ext (crNegZero csRing) (crNegNeg csRing csRing.one))
      ⟨.flipSecond, trivial,
       Eq.subst (motive := twoAgentPhaseSys.domain)
         ((congrArg (fun p => phaseStep p .flipSecond) h).trans hFlip).symm
         localRealObsAligned,
       .inl (jointRelPhaseAligned.trans
         ((congrArg (fun p => jointRelPhase (phaseStep p .flipSecond)) h).trans
           ((congrArg jointRelPhase hFlip).trans jointRelPhaseAligned)).symm)⟩
    | .inr (.inr (.inl h)) =>
      ⟨.keep, trivial,
       Eq.subst (motive := twoAgentPhaseSys.domain) h.symm localRealObsNegAligned,
       .inl (jointRelPhaseAligned.trans
         ((congrArg jointRelPhase h).trans jointRelPhaseNegAligned).symm)⟩
    | .inr (.inr (.inr h)) =>
      have hFlip : phaseStep pairNegAntiAligned .flipSecond = pairNegAligned :=
        congrArg (Prod.mk zNegI) (Quad.ext (crNegZero csRing) rfl)
      ⟨.flipSecond, trivial,
       Eq.subst (motive := twoAgentPhaseSys.domain)
         ((congrArg (fun p => phaseStep p .flipSecond) h).trans hFlip).symm
         localRealObsNegAligned,
       .inl (jointRelPhaseAligned.trans
         ((congrArg (fun p => jointRelPhase (phaseStep p .flipSecond)) h).trans
           ((congrArg jointRelPhase hFlip).trans jointRelPhaseNegAligned)).symm)⟩
  ⟨jointRelPhaseAligned, jointRelPhaseAntiAligned, hSep,
   ⟨hDom, hRead, hOrd, hExec⟩⟩

/-- Shared-handedness pair indexed by a chirality convention `b : Bool`
(`true ↦ (+i, +i)`, `false ↦ (-i, -i)`). -/
def chiralConventionPair : Bool → PhasePair
  | true => pairAligned
  | false => pairNegAligned

/-- **Theorem (§2.3 — Chirality Convention Not Entailed by Local Real-Invariant Agent Laws, `独 ⊭`):**
both shared-handedness conventions `(+i, +i)` and `(-i, -i)` satisfy the defining real equation
`z² = -1` on each agent, yield identical local real-invariant observations `((0, 1), (0, 1))`, AND
even achieve identical aligned relative phase `+1`. Via `Boundaries.ParamIndep.notEntails`, no
local-law predicate holding of both can entail selecting `+i` over `-i` (or vice versa). -/
theorem chiralityConventionNotEntailedByLocalLaws :
    let law : Unit → Bool → Prop := fun _ b =>
      let p := chiralConventionPair b
      csComplexRing.mul p.1 p.1 = quadNeg csRing zOne ∧
      csComplexRing.mul p.2 p.2 = quadNeg csRing zOne ∧
      localRealObs p = ((csRing.zero, csRing.one), (csRing.zero, csRing.one)) ∧
      jointRelPhase p = csRing.one
    ParamIndep law ∧
    law () true ∧
    law () false ∧
    ¬ (∀ d b, law d b → b = true) ∧
    ¬ (∀ d b, law d b → b = false) ∧
    ¬ (∀ (_d : Unit) (v : Bool),
      (let rootVal : Bool → PhaseVal := fun b =>
         match b with | true => zI | false => zNegI
       csComplexRing.mul (rootVal v) (rootVal v) = quadNeg csRing zOne) →
      v = true) :=
  let law : Unit → Bool → Prop := fun _ b =>
    let p := chiralConventionPair b
    csComplexRing.mul p.1 p.1 = quadNeg csRing zOne ∧
    csComplexRing.mul p.2 p.2 = quadNeg csRing zOne ∧
    localRealObs p = ((csRing.zero, csRing.one), (csRing.zero, csRing.one)) ∧
    jointRelPhase p = csRing.one
  have hISq : csComplexRing.mul zI zI = quadNeg csRing zOne :=
    (quadMulAxisSq csRing (csRing.neg csRing.one)).trans (Quad.ext rfl (crNegZero csRing).symm)
  have hNegISq : csComplexRing.mul zNegI zNegI = quadNeg csRing zOne :=
    (conjMul csRing (csRing.neg csRing.one) zI zI).symm.trans
      ((congrArg (conj csRing) (quadMulAxisSq csRing (csRing.neg csRing.one))).trans
        (Quad.ext rfl rfl))
  have hTrue : law () true := ⟨hISq, hISq, localRealObsAligned, jointRelPhaseAligned⟩
  have hFalse : law () false := ⟨hNegISq, hNegISq, localRealObsNegAligned, jointRelPhaseNegAligned⟩
  have hInd : ParamIndep law := fun _ v v' hv =>
    match v, v' with
    | true, true => hv
    | false, false => hv
    | true, false => hFalse
    | false, true => hTrue
  have hNoTrue : ¬ (∀ d b, law d b → b = true) :=
    fun hEnt => hInd.notEntails hEnt (d := ()) (v := true) (v₀ := false) falseNeTrue hTrue
  have hNoFalse : ¬ (∀ d b, law d b → b = false) :=
    fun hEnt => hInd.notEntails hEnt (d := ()) (v := false) (v₀ := true)
      (fun h => falseNeTrue h.symm) hFalse
  ⟨hInd, hTrue, hFalse, hNoTrue, hNoFalse, (chiralityChoiceNotEntailedByRealDynamics csRing).2.2.2⟩

end Dao.Alignment.Theory.PhaseAlignmentWalls
