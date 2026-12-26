import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Kernel.Openness

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Gradable Predicates and Finite Threshold Drift (度/阈/移/顺)

**Main theorem.** `bandEvalPreservesOrder`: under a sound boolean order test `leB`, evaluating a threshold band preserves the three-state monotonicity order `bei ≤ que ≤ ding`.

**Main theorem.** `driftPreservesValidity`: along a coherent `ScaleDriftStep`, monotonicity/antitonicity coherence and prior `BandAbove` judgments are preserved across the scale morphism.

Constructive (`Init`-only, without `sorry`, `admit`, `native_decide`, `unsafe`, `.injEq`, or
`deriving Repr`) formalization of lossless tracking for gradable/vague
predicates and threshold drift over preordered additive scales (`OrderedScale`):

1. **Four-State Verdict (`GradableVerdict`: `定`/`悖`/`缺`/`未`):**
   `ding`, `bei`, `que`, `wei` with explicit projection `toTriVerdict` to
   `Dao.Core.Kernel.Openness.TriVerdict` (never collapsing gray zones `que` or unevaluated
   states `wei` to decided booleans) and monotonicity partial order `orderLe` (`bei ≤ que ≤ ding`,
   `wei` isolated from evaluated verdicts).
2. **Threshold Bands & Computable Evaluator (`ThresholdBand`, `BandAbove`, `BandBelow`, `BandGray`, `evalBand`):**
   `ThresholdBand V M` carries `low`, `high`, and `valid : M.le low high`. `evalBand` returns
   `.ding`, `.bei`, or `.que` using any sound boolean order test `leB` (plus `evalBandOpt` returning
   `.wei` when observation is absent), with exact soundness iff theorems and no-collapse guarantees.
3. **Coherence (`MonotoneCoherent` / `顺`, `AntitoneCoherent`):**
   Proves `bandAboveMonotoneCoherent`, `bandBelowAntitone`, `bandNeverBothAboveAndBelow`,
   `bandWeakNeverBothOfStrictSep`, and `bandEvalPreservesOrder` (order-preserving 3-state
   monotonicity: `x ≤ y` implies verdict moves only along `bei → que → ding`).
4. **Scale Morphisms & Finite Drift Traces (`ScaleHom`, `ScaleStage`, `ScaleDriftStep`, `ScaleDriftTrace` / `移`):**
   Proves `scaleHomPreservesAbove`, `driftPreservesValidity`, `driftTraceCoherentAllSteps`,
   `driftBandGraySound`, and `wideningDriftPreservesGray`.
5. **Non-Vacuous Counterexamples:**
   - `nonMonotoneThresholdSelfContradiction`: explicit witness on `natOrderedScale` violating `顺`.
   - `uncalibratedDriftInvalidatesOldClaim`: explicit witness where uncalibrated threshold drift
     turns an earlier `定` verdict into `缺` (`BandGray`) and `悖` (`BandBelow`) while state `x`
     remains unchanged. Both new bands fail `highCovariant`, so `driftPreservesValidity` does not
     apply to them.

All definitions and theorems are pure camelCase/PascalCase and `Init`-only.
-/

namespace Dao.Core.WenSemantics.GradableScaleDrift

open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Kernel.Openness

universe u v w

/-! ## 1. Four-State Gradable Verdict (`定`/`悖`/`缺`/`未`) -/

/-- Lossless 4-state verdict for gradable/vague predicates:
- `ding` (`定`): settled holds (strictly above upper threshold)
- `bei` (`悖`): settled fails (strictly below lower threshold)
- `que` (`缺`): gray-zone / indeterminate (never silently coerced to `ding` or `bei`)
- `wei` (`未`): unevaluated / unmapped yet (no observation recorded) -/
inductive GradableVerdict where
  | ding
  | bei
  | que
  | wei

/-- Explicit boolean equality on `GradableVerdict` (avoids derived `DecidableEq` / `.injEq`). -/
def GradableVerdict.beq : GradableVerdict → GradableVerdict → Bool
  | .ding, .ding => true
  | .bei, .bei => true
  | .que, .que => true
  | .wei, .wei => true
  | _, _ => false

instance : BEq GradableVerdict := ⟨GradableVerdict.beq⟩

/-- Explicit decidable equality on `GradableVerdict` with zero `propext`. -/
def GradableVerdict.decEq : (a b : GradableVerdict) → Decidable (a = b)
  | .ding, .ding => isTrue rfl
  | .bei, .bei => isTrue rfl
  | .que, .que => isTrue rfl
  | .wei, .wei => isTrue rfl
  | .ding, .bei => isFalse (fun h => GradableVerdict.noConfusion h)
  | .ding, .que => isFalse (fun h => GradableVerdict.noConfusion h)
  | .ding, .wei => isFalse (fun h => GradableVerdict.noConfusion h)
  | .bei, .ding => isFalse (fun h => GradableVerdict.noConfusion h)
  | .bei, .que => isFalse (fun h => GradableVerdict.noConfusion h)
  | .bei, .wei => isFalse (fun h => GradableVerdict.noConfusion h)
  | .que, .ding => isFalse (fun h => GradableVerdict.noConfusion h)
  | .que, .bei => isFalse (fun h => GradableVerdict.noConfusion h)
  | .que, .wei => isFalse (fun h => GradableVerdict.noConfusion h)
  | .wei, .ding => isFalse (fun h => GradableVerdict.noConfusion h)
  | .wei, .bei => isFalse (fun h => GradableVerdict.noConfusion h)
  | .wei, .que => isFalse (fun h => GradableVerdict.noConfusion h)

instance : DecidableEq GradableVerdict := GradableVerdict.decEq

/-- Projection from 4-state `GradableVerdict` into 3-state `TriVerdict`.
Both `que` (gray zone) and `wei` (unevaluated) map honestly to `.openLocus`. -/
def GradableVerdict.toTriVerdict : GradableVerdict → TriVerdict
  | .ding => .allow
  | .bei => .reject
  | .que => .openLocus
  | .wei => .openLocus

/-- True iff the verdict is settled (`ding` or `bei`); `que` and `wei` are never settled. -/
def GradableVerdict.isSettled : GradableVerdict → Bool
  | .ding => true
  | .bei => true
  | .que => false
  | .wei => false

/-- Scale-monotonicity partial order on `GradableVerdict`:
evaluated verdicts form the linear chain `bei ≤ que ≤ ding`, while unevaluated `wei`
is isolated (only `wei ≤ wei`) so missing data is never ordered against evaluated judgments. -/
def GradableVerdict.orderLe : GradableVerdict → GradableVerdict → Prop
  | .bei, .bei => True
  | .bei, .que => True
  | .bei, .ding => True
  | .que, .que => True
  | .que, .ding => True
  | .ding, .ding => True
  | .wei, .wei => True
  | _, _ => False

theorem gradableVerdictOrderLeRefl (v : GradableVerdict) : v.orderLe v := by
  cases v <;> trivial

theorem gradableVerdictOrderLeTrans {a b c : GradableVerdict}
    (h1 : a.orderLe b) (h2 : b.orderLe c) : a.orderLe c := by
  cases a <;> cases b <;> cases c <;>
    first | trivial | exact False.elim h1 | exact False.elim h2

theorem gradableVerdictOrderLeAntisymm {a b : GradableVerdict}
    (h1 : a.orderLe b) (h2 : b.orderLe a) : a = b := by
  cases a <;> cases b <;>
    first | rfl | exact False.elim h1 | exact False.elim h2

theorem gradableVerdictGrayNeverSettled :
    GradableVerdict.que.toTriVerdict = .openLocus ∧
    GradableVerdict.wei.toTriVerdict = .openLocus ∧
    GradableVerdict.que.isSettled = false ∧
    GradableVerdict.wei.isSettled = false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem gradableVerdictSettledNotOpenLocus (v : GradableVerdict)
    (h : v.isSettled = true) : v.toTriVerdict ≠ .openLocus := by
  cases v
  · exact fun heq => TriVerdict.noConfusion heq
  · exact fun heq => TriVerdict.noConfusion heq
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h

theorem gradableVerdictDecidedDistinct :
    GradableVerdict.ding ≠ GradableVerdict.bei ∧
    GradableVerdict.ding ≠ GradableVerdict.que ∧
    GradableVerdict.bei ≠ GradableVerdict.que :=
  ⟨fun h => GradableVerdict.noConfusion h,
   fun h => GradableVerdict.noConfusion h,
   fun h => GradableVerdict.noConfusion h⟩

/-! ## 2. Threshold Bands (`度`/`阈`) & Sound Computable Evaluation -/

/-- A valid threshold band `[low, high]` over an ordered scale `M : OrderedScale V`. -/
structure ThresholdBand (V : Type u) (M : OrderedScale V) where
  low : V
  high : V
  valid : M.le low high

/-- Strict separation witness (`¬ high ≤ low`) ruling out degenerate crisp bands. -/
def StrictSep {V : Type u} {M : OrderedScale V} (b : ThresholdBand V M) : Prop :=
  ¬ M.le b.high b.low

/-- Strictly above the upper threshold (`high < x` in the preorder `M`). -/
def BandAbove {V : Type u} (M : OrderedScale V) (b : ThresholdBand V M) (x : V) : Prop :=
  M.le b.high x ∧ ¬ M.le x b.high

/-- Strictly below the lower threshold (`x < low` in the preorder `M`). -/
def BandBelow {V : Type u} (M : OrderedScale V) (b : ThresholdBand V M) (x : V) : Prop :=
  M.le x b.low ∧ ¬ M.le b.low x

/-- Closed gray zone `[low, high]` (`low ≤ x ∧ x ≤ high`). -/
def BandGray {V : Type u} (M : OrderedScale V) (b : ThresholdBand V M) (x : V) : Prop :=
  M.le b.low x ∧ M.le x b.high

/-- Soundness contract connecting a computable boolean order test `leB` to `M.le`. -/
def OrderTestSound {V : Type u} (M : OrderedScale V) (leB : V → V → Bool) : Prop :=
  ∀ a b : V, leB a b = true ↔ M.le a b

/-- Constructive boolean strict comparison derived from `leB`. -/
def strictLtB {V : Type u} (leB : V → V → Bool) (a b : V) : Bool :=
  leB a b && !(leB b a)

theorem strictLtBTrueIff {V : Type u} {M : OrderedScale V} {leB : V → V → Bool}
    (hSound : OrderTestSound M leB) (a b : V) :
    strictLtB leB a b = true ↔ (M.le a b ∧ ¬ M.le b a) := by
  unfold strictLtB
  constructor
  · intro h
    cases hab : leB a b with
    | false =>
      rw [hab] at h
      exact Bool.noConfusion h
    | true =>
      cases hba : leB b a with
      | true =>
        rw [hab, hba] at h
        exact Bool.noConfusion h
      | false =>
        refine ⟨(hSound a b).mp hab, fun hle => ?_⟩
        have ht : leB b a = true := (hSound b a).mpr hle
        rw [hba] at ht
        exact Bool.noConfusion ht
  · rintro ⟨hab, hnba⟩
    have h1 : leB a b = true := (hSound a b).mpr hab
    have h2 : leB b a = false := by
      cases hba : leB b a with
      | false => rfl
      | true => exact False.elim (hnba ((hSound b a).mp hba))
    rw [h1, h2]
    rfl

theorem strictLtBFalseIff {V : Type u} {M : OrderedScale V} {leB : V → V → Bool}
    (hSound : OrderTestSound M leB) (a b : V) :
    strictLtB leB a b = false ↔ ¬ (M.le a b ∧ ¬ M.le b a) := by
  constructor
  · intro hf hpos
    have ht : strictLtB leB a b = true := (strictLtBTrueIff hSound a b).mpr hpos
    rw [hf] at ht
    exact Bool.noConfusion ht
  · intro hneg
    cases hb : strictLtB leB a b with
    | false => rfl
    | true => exact False.elim (hneg ((strictLtBTrueIff hSound a b).mp hb))

/-- Computable 3-state (in 4-state `GradableVerdict`) threshold band evaluator.
Never collapses the gray zone `[low, high]` or incomparable elements to booleans. -/
def evalBand {V : Type u} {M : OrderedScale V}
    (leB : V → V → Bool) (b : ThresholdBand V M) (x : V) : GradableVerdict :=
  match strictLtB leB b.high x with
  | true => .ding
  | false =>
    match strictLtB leB x b.low with
    | true => .bei
    | false => .que

/-- Total evaluator for possibly missing observations: `none` maps honestly to `.wei`. -/
def evalBandOpt {V : Type u} {M : OrderedScale V}
    (leB : V → V → Bool) (b : ThresholdBand V M) : Option V → GradableVerdict
  | none => .wei
  | some x => evalBand leB b x

theorem evalBandNeWei {V : Type u} {M : OrderedScale V}
    (leB : V → V → Bool) (b : ThresholdBand V M) (x : V) :
    evalBand leB b x ≠ .wei := by
  unfold evalBand
  cases strictLtB leB b.high x
  · cases strictLtB leB x b.low
    · exact fun h => GradableVerdict.noConfusion h
    · exact fun h => GradableVerdict.noConfusion h
  · exact fun h => GradableVerdict.noConfusion h

theorem evalBandOptNone {V : Type u} {M : OrderedScale V}
    (leB : V → V → Bool) (b : ThresholdBand V M) :
    evalBandOpt leB b none = .wei := rfl

/-! ## 3. Coherence (`顺`), Disjointness & Order-Preserving Evaluation -/

/-- `顺` (monotone coherence): `holds` is upward-closed under `M.le`. -/
def MonotoneCoherent {V : Type u} (M : OrderedScale V) (holds : V → Prop) : Prop :=
  ∀ x y : V, M.le x y → holds x → holds y

/-- Antitone coherence: `fails` is downward-closed under `M.le`. -/
def AntitoneCoherent {V : Type u} (M : OrderedScale V) (fails : V → Prop) : Prop :=
  ∀ x y : V, M.le x y → fails y → fails x

/-- `BandAbove` is always monotone-coherent (`顺`) on any preordered `OrderedScale`. -/
theorem bandAboveMonotoneCoherent {V : Type u} (M : OrderedScale V) (b : ThresholdBand V M) :
    MonotoneCoherent M (BandAbove M b) :=
  fun _ _ hxy ⟨hhx, hnxh⟩ =>
    ⟨M.leTrans hhx hxy, fun hyh => hnxh (M.leTrans hxy hyh)⟩

/-- `BandBelow` is always antitone-coherent on any preordered `OrderedScale`. -/
theorem bandBelowAntitone {V : Type u} (M : OrderedScale V) (b : ThresholdBand V M) :
    AntitoneCoherent M (BandBelow M b) :=
  fun _ _ hxy ⟨hyl, hnly⟩ =>
    ⟨M.leTrans hxy hyl, fun hlx => hnly (M.leTrans hlx hxy)⟩

/-- Strict `BandAbove` and `BandBelow` are unconditionally disjoint on any valid band. -/
theorem bandNeverBothAboveAndBelow {V : Type u} (M : OrderedScale V) (b : ThresholdBand V M)
    (x : V) : ¬ (BandAbove M b x ∧ BandBelow M b x) :=
  fun ⟨⟨hhx, _⟩, ⟨_, hnlx⟩⟩ => hnlx (M.leTrans b.valid hhx)

/-- Under strict separation (`¬ high ≤ low`), even inclusive bounds `high ≤ x` and `x ≤ low`
cannot hold simultaneously. -/
theorem bandWeakNeverBothOfStrictSep {V : Type u} (M : OrderedScale V) (b : ThresholdBand V M)
    (hSep : StrictSep b) (x : V) : ¬ (M.le b.high x ∧ M.le x b.low) :=
  fun ⟨hhx, hxl⟩ => hSep (M.leTrans hhx hxl)

/-- Closed gray zone excludes both `BandAbove` and `BandBelow`. -/
theorem bandGrayExcludesSettled {V : Type u} (M : OrderedScale V) (b : ThresholdBand V M)
    {x : V} (hGray : BandGray M b x) :
    ¬ BandAbove M b x ∧ ¬ BandBelow M b x :=
  ⟨fun ⟨_, hnxh⟩ => hnxh hGray.2, fun ⟨_, hnlx⟩ => hnlx hGray.1⟩

/-- Exact soundness of `evalBand leB b x = .ding`. -/
theorem evalBandDingIff {V : Type u} {M : OrderedScale V} {leB : V → V → Bool}
    (hSound : OrderTestSound M leB) (b : ThresholdBand V M) (x : V) :
    evalBand leB b x = .ding ↔ BandAbove M b x := by
  unfold evalBand BandAbove
  cases h : strictLtB leB b.high x with
  | true =>
    exact ⟨fun _ => (strictLtBTrueIff hSound b.high x).mp h, fun _ => rfl⟩
  | false =>
    constructor
    · intro hd
      change (match strictLtB leB x b.low with
        | true => GradableVerdict.bei
        | false => GradableVerdict.que) = .ding at hd
      cases hb : strictLtB leB x b.low with
      | true =>
        rw [hb] at hd
        exact GradableVerdict.noConfusion hd
      | false =>
        rw [hb] at hd
        exact GradableVerdict.noConfusion hd
    · intro hAbove
      exact False.elim (((strictLtBFalseIff hSound b.high x).mp h) hAbove)

/-- Exact soundness of `evalBand leB b x = .bei`. -/
theorem evalBandBeiIff {V : Type u} {M : OrderedScale V} {leB : V → V → Bool}
    (hSound : OrderTestSound M leB) (b : ThresholdBand V M) (x : V) :
    evalBand leB b x = .bei ↔ BandBelow M b x := by
  unfold evalBand BandBelow
  cases hA : strictLtB leB b.high x with
  | true =>
    constructor
    · intro hEq
      exact GradableVerdict.noConfusion hEq
    · intro hBelow
      exact False.elim (bandNeverBothAboveAndBelow M b x
        ⟨(strictLtBTrueIff hSound b.high x).mp hA, hBelow⟩)
  | false =>
    cases hB : strictLtB leB x b.low with
    | true =>
      exact ⟨fun _ => (strictLtBTrueIff hSound x b.low).mp hB, fun _ => rfl⟩
    | false =>
      constructor
      · intro hEq
        exact GradableVerdict.noConfusion hEq
      · intro hBelow
        exact False.elim (((strictLtBFalseIff hSound x b.low).mp hB) hBelow)

/-- Exact soundness of `evalBand leB b x = .que`. -/
theorem evalBandQueIff {V : Type u} {M : OrderedScale V} {leB : V → V → Bool}
    (hSound : OrderTestSound M leB) (b : ThresholdBand V M) (x : V) :
    evalBand leB b x = .que ↔ (¬ BandAbove M b x ∧ ¬ BandBelow M b x) := by
  unfold evalBand
  cases hA : strictLtB leB b.high x with
  | true =>
    constructor
    · intro hEq
      exact GradableVerdict.noConfusion hEq
    · rintro ⟨hnA, _⟩
      exact False.elim (hnA ((strictLtBTrueIff hSound b.high x).mp hA))
  | false =>
    cases hB : strictLtB leB x b.low with
    | true =>
      constructor
      · intro hEq
        exact GradableVerdict.noConfusion hEq
      · rintro ⟨_, hnB⟩
        exact False.elim (hnB ((strictLtBTrueIff hSound x b.low).mp hB))
    | false =>
      exact ⟨fun _ => ⟨(strictLtBFalseIff hSound b.high x).mp hA,
                       (strictLtBFalseIff hSound x b.low).mp hB⟩,
             fun _ => rfl⟩

/-- Any point inside the closed gray zone `[low, high]` evaluates strictly to `.que`. -/
theorem evalBandGraySound {V : Type u} {M : OrderedScale V} {leB : V → V → Bool}
    (hSound : OrderTestSound M leB) (b : ThresholdBand V M) {x : V}
    (hGray : BandGray M b x) :
    evalBand leB b x = .que ∧
    evalBand leB b x ≠ .ding ∧
    evalBand leB b x ≠ .bei ∧
    (evalBand leB b x).toTriVerdict = .openLocus := by
  have hQ : evalBand leB b x = .que :=
    (evalBandQueIff hSound b x).mpr (bandGrayExcludesSettled M b hGray)
  refine ⟨hQ, ?_, ?_, ?_⟩
  · rw [hQ]; exact fun h => GradableVerdict.noConfusion h
  · rw [hQ]; exact fun h => GradableVerdict.noConfusion h
  · rw [hQ]; rfl

/-- Order-preserving 3-state monotonicity: along `x ≤ y`, `evalBand` can only move forward
in the chain `bei → que → ding`, never backwards. -/
theorem bandEvalPreservesOrder {V : Type u} {M : OrderedScale V} {leB : V → V → Bool}
    (hSound : OrderTestSound M leB) (b : ThresholdBand V M) {x y : V}
    (hxy : M.le x y) :
    (evalBand leB b x).orderLe (evalBand leB b y) := by
  cases hx : evalBand leB b x with
  | wei => exact False.elim (evalBandNeWei leB b x hx)
  | bei =>
    cases hy : evalBand leB b y with
    | wei => exact False.elim (evalBandNeWei leB b y hy)
    | bei => trivial
    | que => trivial
    | ding => trivial
  | que =>
    cases hy : evalBand leB b y with
    | wei => exact False.elim (evalBandNeWei leB b y hy)
    | que => trivial
    | ding => trivial
    | bei =>
      have hBy : BandBelow M b y := (evalBandBeiIff hSound b y).mp hy
      have hBx : BandBelow M b x := bandBelowAntitone M b x y hxy hBy
      have hXbei : evalBand leB b x = .bei := (evalBandBeiIff hSound b x).mpr hBx
      rw [hx] at hXbei
      exact GradableVerdict.noConfusion hXbei
  | ding =>
    have hAx : BandAbove M b x := (evalBandDingIff hSound b x).mp hx
    have hAy : BandAbove M b y := bandAboveMonotoneCoherent M b x y hxy hAx
    have hYding : evalBand leB b y = .ding := (evalBandDingIff hSound b y).mpr hAy
    rw [hYding]
    trivial

/-! ## 4. Scale Morphisms & Finite Threshold Drift Traces (`移`) -/

/-- Order-preserving morphism between ordered scales (`a ≤₁ b → toFun a ≤₂ toFun b`). -/
structure ScaleHom {V₁ : Type u} {V₂ : Type v}
    (M₁ : OrderedScale V₁) (M₂ : OrderedScale V₂) where
  toFun : V₁ → V₂
  mapLe : ∀ {a b : V₁}, M₁.le a b → M₂.le (toFun a) (toFun b)

def ScaleHom.id {V : Type u} (M : OrderedScale V) : ScaleHom M M where
  toFun x := x
  mapLe h := h

def ScaleHom.comp {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
    {M₁ : OrderedScale V₁} {M₂ : OrderedScale V₂} {M₃ : OrderedScale V₃}
    (f : ScaleHom M₁ M₂) (g : ScaleHom M₂ M₃) : ScaleHom M₁ M₃ where
  toFun x := g.toFun (f.toFun x)
  mapLe h := g.mapLe (f.mapLe h)

/-- Cross-scale preservation of `BandAbove` (`定`) under a strict order-preserving map
with covariant upper threshold (`b₂.high ≤ f b₁.high`). -/
theorem scaleHomPreservesAbove {V₁ : Type u} {V₂ : Type v}
    {M₁ : OrderedScale V₁} {M₂ : OrderedScale V₂}
    (f : ScaleHom M₁ M₂)
    (hStrict : ∀ {a b : V₁}, M₁.le a b → ¬ M₁.le b a → ¬ M₂.le (f.toFun b) (f.toFun a))
    (b₁ : ThresholdBand V₁ M₁) (b₂ : ThresholdBand V₂ M₂)
    (hHighCov : M₂.le b₂.high (f.toFun b₁.high))
    {x : V₁} (hAbove : BandAbove M₁ b₁ x) :
    BandAbove M₂ b₂ (f.toFun x) :=
  ⟨M₂.leTrans hHighCov (f.mapLe hAbove.1),
   fun hfx => hStrict hAbove.1 hAbove.2 (M₂.leTrans hfx hHighCov)⟩

/-- A calibrated stage pairs an ordered scale on `V` with its active threshold band. -/
structure ScaleStage (V : Type u) where
  scale : OrderedScale V
  band : ThresholdBand V scale

/-- A single calibrated scale-and-threshold drift step (`src ↦ dst`):
`hom` is strictly order-preserving, and the new band tightens covariantly with respect to
the mapped old thresholds (`dst.band.high ≤ hom src.band.high` and `hom src.band.low ≤ dst.band.low`). -/
structure ScaleDriftStep {V : Type u} (src dst : ScaleStage V) where
  hom : ScaleHom src.scale dst.scale
  strictMono : ∀ {a b : V}, src.scale.le a b → ¬ src.scale.le b a →
    ¬ dst.scale.le (hom.toFun b) (hom.toFun a)
  highCovariant : dst.scale.le dst.band.high (hom.toFun src.band.high)
  lowCovariant : dst.scale.le (hom.toFun src.band.low) dst.band.low

/-- A single calibrated drift step preserves `顺` (monotone coherence of `BandAbove`),
antitonicity of `BandBelow`, and both decided outcomes `定` (`BandAbove`) and `悖` (`BandBelow`). -/
theorem driftPreservesValidity {V : Type u} {src dst : ScaleStage V}
    (step : ScaleDriftStep src dst) :
    MonotoneCoherent dst.scale (BandAbove dst.scale dst.band) ∧
    AntitoneCoherent dst.scale (BandBelow dst.scale dst.band) ∧
    (∀ x : V, BandAbove src.scale src.band x → BandAbove dst.scale dst.band (step.hom.toFun x)) ∧
    (∀ x : V, BandBelow src.scale src.band x → BandBelow dst.scale dst.band (step.hom.toFun x)) :=
  ⟨bandAboveMonotoneCoherent dst.scale dst.band,
   bandBelowAntitone dst.scale dst.band,
   fun _ hA => scaleHomPreservesAbove step.hom step.strictMono src.band dst.band step.highCovariant hA,
   fun _ hB =>
     ⟨dst.scale.leTrans (step.hom.mapLe hB.1) step.lowCovariant,
      fun hle => step.strictMono hB.1 hB.2 (dst.scale.leTrans step.lowCovariant hle)⟩⟩

/-- Finite trajectory (`移`) of calibrated scale drift steps from `s₁` to `s₂`. -/
inductive ScaleDriftTrace {V : Type u} : ScaleStage V → ScaleStage V → Type u where
  | refl (s : ScaleStage V) : ScaleDriftTrace s s
  | cons {s₁ s₂ s₃ : ScaleStage V} :
      ScaleDriftStep s₁ s₂ → ScaleDriftTrace s₂ s₃ → ScaleDriftTrace s₁ s₃

/-- Composite state transport along a finite drift trace. -/
def ScaleDriftTrace.transport {V : Type u} {s₁ s₂ : ScaleStage V} :
    ScaleDriftTrace s₁ s₂ → V → V
  | .refl _, x => x
  | .cons step rest, x => rest.transport (step.hom.toFun x)

/-- Predicate asserting that every single stage visited along a drift trace satisfies
both `MonotoneCoherent` (`顺`) for `BandAbove` and `AntitoneCoherent` for `BandBelow`. -/
def ScaleDriftTrace.allStagesCoherent {V : Type u} {s₁ s₂ : ScaleStage V} :
    ScaleDriftTrace s₁ s₂ → Prop
  | .refl s =>
    MonotoneCoherent s.scale (BandAbove s.scale s.band) ∧
    AntitoneCoherent s.scale (BandBelow s.scale s.band)
  | .cons (s₁ := s) _ rest =>
    (MonotoneCoherent s.scale (BandAbove s.scale s.band) ∧
     AntitoneCoherent s.scale (BandBelow s.scale s.band)) ∧
    rest.allStagesCoherent

/-- Induction over any finite `ScaleDriftTrace`: every visited step is coherent (`顺` & antitone),
and end-to-end transport preserves both `定` (`BandAbove`) and `悖` (`BandBelow`). -/
theorem driftTraceCoherentAllSteps {V : Type u} :
    ∀ {s₁ s₂ : ScaleStage V} (tr : ScaleDriftTrace s₁ s₂),
      tr.allStagesCoherent ∧
      (∀ x : V, BandAbove s₁.scale s₁.band x → BandAbove s₂.scale s₂.band (tr.transport x)) ∧
      (∀ x : V, BandBelow s₁.scale s₁.band x → BandBelow s₂.scale s₂.band (tr.transport x))
  | _, _, .refl s =>
    ⟨⟨bandAboveMonotoneCoherent s.scale s.band, bandBelowAntitone s.scale s.band⟩,
     fun _ hA => hA,
     fun _ hB => hB⟩
  | _, _, .cons (s₁ := s) step rest =>
    let ⟨hRestCoh, hRestA, hRestB⟩ := driftTraceCoherentAllSteps rest
    let ⟨_, _, hStepA, hStepB⟩ := driftPreservesValidity step
    ⟨⟨⟨bandAboveMonotoneCoherent s.scale s.band, bandBelowAntitone s.scale s.band⟩, hRestCoh⟩,
     fun x hA => hRestA (step.hom.toFun x) (hStepA x hA),
     fun x hB => hRestB (step.hom.toFun x) (hStepB x hB)⟩

/-- Along any drift trace, if a transported state lands in the terminal gray zone `[low, high]`,
any sound evaluator strictly outputs `.que` (`.openLocus`), never coercing it to `.ding` or `.bei`. -/
theorem driftBandGraySound {V : Type u} {s₁ s₂ : ScaleStage V}
    (tr : ScaleDriftTrace s₁ s₂) {leB : V → V → Bool}
    (hSound : OrderTestSound s₂.scale leB) {x : V}
    (hGray : BandGray s₂.scale s₂.band (tr.transport x)) :
    evalBand leB s₂.band (tr.transport x) = .que ∧
    evalBand leB s₂.band (tr.transport x) ≠ .ding ∧
    evalBand leB s₂.band (tr.transport x) ≠ .bei ∧
    (evalBand leB s₂.band (tr.transport x)).toTriVerdict = .openLocus :=
  evalBandGraySound hSound s₂.band hGray

/-- A widening threshold update (`low₂ ≤ f low₁` and `f high₁ ≤ high₂`) never shrinks the gray zone:
any state inside `[low₁, high₁]` remains in `[low₂, high₂]` and evaluates strictly to `.que`. -/
theorem wideningDriftPreservesGray {V : Type u} {src dst : ScaleStage V}
    (f : ScaleHom src.scale dst.scale)
    (hLowWiden : dst.scale.le dst.band.low (f.toFun src.band.low))
    (hHighWiden : dst.scale.le (f.toFun src.band.high) dst.band.high)
    {leB : V → V → Bool} (hSound : OrderTestSound dst.scale leB)
    {x : V} (hGray : BandGray src.scale src.band x) :
    BandGray dst.scale dst.band (f.toFun x) ∧
    evalBand leB dst.band (f.toFun x) = .que :=
  let hG : BandGray dst.scale dst.band (f.toFun x) :=
    ⟨dst.scale.leTrans hLowWiden (f.mapLe hGray.1),
     dst.scale.leTrans (f.mapLe hGray.2) hHighWiden⟩
  ⟨hG, (evalBandGraySound hSound dst.band hG).1⟩

/-! ## 5. Constructive `Nat` Order Test & Sharp Non-Vacuous Counterexamples -/

/-- Structural boolean `≤` on `Nat` (strictly zero axioms). -/
def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => natLeBool m n

private theorem natLeBoolTrueLe : ∀ {m n : Nat}, natLeBool m n = true → m ≤ n
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (natLeBoolTrueLe h)

private theorem natLeBoolOfLe : ∀ {m n : Nat}, m ≤ n → natLeBool m n = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, n + 1, h => by
    change natLeBool m n = true
    exact natLeBoolOfLe (Nat.le_of_succ_le_succ h)

theorem natLeBoolSound : OrderTestSound natOrderedScale natLeBool :=
  fun _ _ => ⟨natLeBoolTrueLe, natLeBoolOfLe⟩

private theorem notThreeLeTwo : ¬ (3 ≤ 2) :=
  fun h => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))

private theorem notSixLeFour : ¬ (6 ≤ 4) :=
  fun h =>
    Nat.not_succ_le_zero 1
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))

private theorem notEightLeFour : ¬ (8 ≤ 4) :=
  fun h =>
    Nat.not_succ_le_zero 3
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))

/-- **Counterexample 1 (`#[]` axioms):**
On `natOrderedScale`, the mis-calibrated gradable predicate `fun n => n ≤ 2` violates `顺`
(`MonotoneCoherent`): `2 ≤ 3` holds, yet `2 ≤ 2` holds while `3 ≤ 2` fails. -/
theorem nonMonotoneThresholdSelfContradiction :
    ∃ (holds : Nat → Prop) (x y : Nat),
      natOrderedScale.le x y ∧
      holds x ∧
      ¬ holds y ∧
      ¬ MonotoneCoherent natOrderedScale holds :=
  let badPred : Nat → Prop := fun n => n ≤ 2
  ⟨badPred, 2, 3,
   Nat.le_succ 2,
   Nat.le_refl 2,
   notThreeLeTwo,
   fun hMono => notThreeLeTwo (hMono 2 3 (Nat.le_succ 2) (Nat.le_refl 2))⟩

/-- **Counterexample 2 (`#[]` axioms):**
On `natOrderedScale`, keeping state `x = 5` completely unchanged while drifting the threshold band
upward without calibration turns an earlier `.ding` (`定`) verdict under `[2, 4]` into:
- `.que` (`缺`, `BandGray`) under `[4, 6]`, and
- `.bei` (`悖`, `BandBelow`) under `[6, 8]`,
and neither uncalibrated drift satisfies the `highCovariant` premise of `driftPreservesValidity`. -/
theorem uncalibratedDriftInvalidatesOldClaim :
    let oldBand : ThresholdBand Nat natOrderedScale :=
      ⟨2, 4, Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)⟩
    let driftedGrayBand : ThresholdBand Nat natOrderedScale :=
      ⟨4, 6, Nat.le_trans (Nat.le_succ 4) (Nat.le_succ 5)⟩
    let driftedFailBand : ThresholdBand Nat natOrderedScale :=
      ⟨6, 8, Nat.le_trans (Nat.le_succ 6) (Nat.le_succ 7)⟩
    let x : Nat := 5
    evalBand natLeBool oldBand x = .ding ∧
    BandAbove natOrderedScale oldBand x ∧
    evalBand natLeBool driftedGrayBand x = .que ∧
    BandGray natOrderedScale driftedGrayBand x ∧
    evalBand natLeBool driftedFailBand x = .bei ∧
    BandBelow natOrderedScale driftedFailBand x ∧
    evalBand natLeBool driftedGrayBand x ≠ .ding ∧
    evalBand natLeBool driftedFailBand x ≠ .ding ∧
    ¬ natOrderedScale.le driftedGrayBand.high oldBand.high ∧
    ¬ natOrderedScale.le driftedFailBand.high oldBand.high := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, ?_, ?_, notSixLeFour, notEightLeFour⟩
  · exact (evalBandDingIff natLeBoolSound ⟨2, 4, Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)⟩ 5).mp rfl
  · exact ⟨Nat.le_succ 4, Nat.le_succ 5⟩
  · exact (evalBandBeiIff natLeBoolSound ⟨6, 8, Nat.le_trans (Nat.le_succ 6) (Nat.le_succ 7)⟩ 5).mp rfl
  · exact fun h => GradableVerdict.noConfusion h
  · exact fun h => GradableVerdict.noConfusion h

end Dao.Core.WenSemantics.GradableScaleDrift
