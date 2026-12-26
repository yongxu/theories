import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Openness
import Dao.Core.Structure.SurgicalIntervention
import Dao.Core.Structure.ZiOperator
import Dao.Core.Structure.HorizonAtlas
import Dao.Core.Structure.Carrier

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# CoverSite, WallTaint, Precondition Fibers & Yu Maps

**Main theorem.** `globalGlueIffCompatCocone`: a `CoverSite` admits a globally admissible glued
section if and only if it admits a pairwise-agreeing `CompatCocone`.

**Proved inside this model:** Constructive `CoverSite` (explicit extension of `HorizonAtlas` carrying `chartOf`, `chartCovers`, and sheaf locality `localRespects`), `WallTaint`, `StepMachine`, `PrecondFiber`, `CompCompat`, `YuLaxFunctor`, cross-stage cover gluing, and primitive unifications.

**External assumptions & scope:** Preserves `CoverSite` constructive choice fields distinctly from `HorizonAtlas` (never collapsed).
-/

namespace Dao.Core.Structure.CoveringAndGluing

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Openness
open Dao.Core.Structure.SurgicalIntervention
open Dao.Core.Structure.ZiOperator
open Dao.Core.Structure.HorizonAtlas
open Dao.Core.WenSemantics.SituationOperator

universe u v w z u₁ v₁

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

/-- Underlying `HorizonAtlas` projection of a `CoverSite`, reusing `HorizonAtlas.HorizonAtlas`
and `HorizonAtlas.TwistHolonomy` without duplicating gluing or holonomy proofs. -/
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
redirected directly to `HorizonAtlas.globalIffPairwiseAgree` via `toHorizonAtlas`. -/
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

/-- Canonical downward embedding of `HorizonAtlas` into `CoverSite`. -/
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

/-- Exact downward absorption of `HorizonAtlas` global sections into `CoverSite.GlobalGlue`. -/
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
(1-line redirect to `HorizonAtlas.twistHolonomyRefutesGlobalSection`). -/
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

/-- Canonical projection onto `Dao.Core.WenSemantics.SituationOperator.Stratum`. -/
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

/-- Set `hasEff` to `false` and keep `S2/S3/U`. The definition asks for no termination proof; a
caller who uses it for `运 → 用` must supply one. -/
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
Any tainted state carrying `hasEff = true` (`运`) is distinct from `WallTaint.pureS1`.
The statement is this inequality. It says nothing about which proofs may use the state. -/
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

/-- **Safe Bridge A (`fuelRunHasOneValue`):**
For any fixed fuel `k`, `M.runFuel k s` has exactly one value. The taint in the statement is chosen
to be `WallTaint.pureS1`; it is not computed from `M`, so nothing is shown about the taint of a
run. -/
theorem fuelRunHasOneValue {S : Type u} (M : StepMachine S) (k : Nat) (s : S) :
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

/-- **Safe Bridge B (`rankedExecPromotesToTotal`, P2 construction):**
Given a `Nat` rank that falls at every step, `M` halts from `s` within `rank s` steps, and every
larger fuel gives the same halted state `final`. The last clause, that `dischargeEff` clears
`hasEff`, holds for every taint by definition and does not use halting. -/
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

/-- Operator refinement (`g_coarse ⇝ g_fine`): the finer domain is contained in the coarser one. -/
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

/-- **A Given Bridge Sends `im₁` into `dom₂` (`bridgeMorphismRestoresComp`, `0` axioms):**
the premise `hBridge` says that `bridge` (`映`) sends all of `im₁` into `dom₂`; this is that premise
at one point `s`. It does not say that a bridge exists or that it is the only way. -/
theorem bridgeMorphismRestoresComp {I : Type u} {im₁ dom₂ : I → Prop}
    (bridge : I → I) (hBridge : ∀ s : I, im₁ s → dom₂ (bridge s))
    (s : I) (hIn : im₁ s) : dom₂ (bridge s) :=
  hBridge s hIn

/-- **Compatibility Does Not Give a Norm (`physicalCompatOrthogonalToNormative`):**
one example on `Bool` in which `im₁ ⊆ dom₂` holds and a norm fails at a compatible state. So
compatibility does not entail every norm (`独 ⊭ 义`). The converse direction is not treated. -/
theorem physicalCompatOrthogonalToNormative :
    ∃ (I : Type) (im₁ dom₂ norm : I → Prop) (s : I),
      (∀ x : I, im₁ x → dom₂ x) ∧ im₁ s ∧ dom₂ s ∧ ¬ norm s :=
  ⟨Bool, fun b => b = true, fun b => b = true, fun b => b = false, true,
   fun _ h => h, rfl, rfl, fun h => Bool.noConfusion h⟩


/-! ## 6. `喻` as a Map with a Loss Ledger & Real-Time `喻逾其界` (`YuLaxFunctor`) -/

/-- Explicit fidelity-loss dual ledger (`契` preserved vs `▼ 裂蕴` discarded) over dimension type `Dim`. -/
structure YuDualLedger (Dim : Type u) where
  preserved : Dim → Prop
  discarded : Dim → Prop
  disjoint : ∀ d : Dim, ¬ (preserved d ∧ discarded d)

/-- A `喻` map: a map on objects, a map on dimensions, a ledger of kept and lost dimensions, a proof
that kept dimensions are kept in the target, and a free number `slack` (`量容`). Despite the name,
there are no morphisms, no functor laws and no condition that relates `slack` to the maps. -/
structure YuLaxFunctor (Src : Type u) (Tgt : Type v) (DimS : Type w) (DimT : Type z) where
  mapObj : Src → Tgt
  mapDim : DimS → DimT
  ledger : YuDualLedger DimS
  preservedInTarget : DimT → Prop
  preservedCommutes : ∀ d : DimS, ledger.preserved d → preservedInTarget (mapDim d)
  slack : Nat

/-- Composition `F₂ ∘ F₁` of `喻` maps (`yuCompose`):
- `preserved`: dimensions preserved by BOTH `F₁` and `F₂`
- `discarded`: dimensions discarded by `F₁` OR mapped to a dimension discarded by `F₂` (monotonic loss)
- `slack`: defined as the sum `F₁.slack + F₂.slack`. -/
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

open Dao.Core.Kernel.Openness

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

/-- `ZiOperator.DynamicXiang` existence coincides with `SurgicalIntervention.GlobalActionQuotient`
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

/-- Section-backed unification of `ZiOperator.DynamicXiang`,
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
intervention predicate `I₀ : Mech → Prop` as a `ZiOperator.ZiModularChannels` interface. -/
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
M.channel j s`), `ZiOperator.ZiWriteIsolated` on `ziChannelsOfModular` coincides with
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

end Dao.Core.Structure.CoveringAndGluing
