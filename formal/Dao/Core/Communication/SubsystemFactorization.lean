import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries

set_option autoImplicit false
set_option genInjectivity false

/-!
# Unfactored Monist Subsystem Factorization, Gauge Ambiguity and Rigidity

When we start from a single unfactored transition system `(X, step)` with no preset split into
body and environment, no preset observation window, and no preset action alphabet, what is
genuinely determined by the dynamics alone, and what additional structure is needed to pin down
a subsystem factorization?

**Main theorem.** `dynAutoTransportsCut`: every dynamical automorphism of a `Monist` system
conjugates any `Cut` to another `Cut` with the exact same induced coupled equations
`(bodyStep, envStep)` and causal-leverage flags (`BodyAffectsEnv`, `EnvAffectsBody`), while
relabelling the induced observation window `Cut.obs` and trajectory prefix `Cut.prefixOf`.

**Main theorem.** `gaugeAmbiguityFourStateWitness`: on a 4-state `Bool × Bool` monist system
with nontrivial dynamics, a dynamical automorphism produces two conjugate cuts where one keeps
a predicate `Observation.Closed` while the other suffers `Observation.FiberSplit` and
`FiniteLog.PrefixSplit` at every horizon `T`, blinding every `FiniteLog.SoundAlarm`.

**Main theorem.** `causalDirectionReversalWitness`: on a 4-state `Bool × Bool` monist system
`step (u, v) = (u, u && v)`, two cuts of the exact same dynamics induce strictly opposite causal
directions (`BodyAffectsEnv ∧ ¬ EnvAffectsBody` versus `¬ BodyAffectsEnv ∧ EnvAffectsBody`), and
one keeps `u = true` closed with exact prefixes while the other suffers `FiberSplit` and
`PrefixSplit` at every horizon `T`.

**Main theorem.** `rigidityIffSamePertClasses`: for externally supplied perturbation families
`Pert : K → X → X` (not assumed to derive from `Monist M`), two cuts induce the same body
quotient up to constructive bijection (`SameBodyQuotient`) if and only if their induced
body-fiber equivalences agree; when each cut characterizes the perturbation-invariance classes
(`ExactForPert`), `SameBodyQuotient` holds iff the two perturbation families generate the same
equivalence relation `PertEq`. When `Pert` additionally commutes with `M.step`
(`dynCommutingPertImpliesAutonomous`), any exact cut has autonomous body dynamics
(`¬ EnvAffectsBody`) and `PertEq`-invariant prefixes at every horizon `T`. A finite 8-state
sharpness witness (`droppingOnePertRestoresGauge`) shows that dropping a single locality
constraint restores distinct cuts.

**Main theorem.** `selfMaintainingCutInducesZiCore`: given a supplied cut `c : Cut X B E` and a
supplied body guard `g : B → Prop` assumed inhabited and forward-invariant under `c.bodyStep M`
for all environments (`Cut.SelfMaintaining`), using `c.obs` directly as the window packages
`(M.toProcess, c.obs, g ∘ c.obs)` as a `Dao.Core.Kernel.Unit.Triple` and inhabited
`Dao.Core.Kernel.Unit.ZiCore`; because `M.toProcess` uses `PUnit.{1}` (no action choice), both
`Triple.body` and `Dao.Core.Kernel.OneOperator.CanKeep` collapse to `g ∘ c.obs`.

**Main theorem.** `monistDynamicsCannotSelectCut`: instantiating
`Dao.Core.Kernel.Boundaries.ParamIndep`, any descriptive law depending only on the monist
dynamics cannot exclude a rival cut violating a normative privilege target (`独 ⊭`), illustrated
concretely on the 4-state directional witness (`fourStateCutPrivilegeNonEntail`).

## Source -> Transformation -> Cost Ledger

- **Sources:** an unfactored monist map `step : X → X`; externally supplied perturbations
  `Pert : K → X → X` (for quotient rigidity, optionally commuting with `M.step` for autonomy) or
  an externally supplied inhabited invariant body guard `g : B → Prop` (for `ZiCore` packaging).
- **Transformation:** a constructive bijection `Cut X B E` induces the window `Cut.obs`, the
  coupled step `(bodyStep, envStep)`, causal leverage flags, the prefix readout `Cut.prefixOf`,
  and (given a pre-closed `g`) a `Unit.Triple` / `ZiCore` with `CanKeep = g ∘ c.obs` under `PUnit`.
- **Costs and walls:** without locality perturbations `Pert`, dynamics alone admit arbitrary
  gauge transport (`dynAutoTransportsCut`), non-conjugate causal reversals
  (`causalDirectionReversalWitness`), and prefix blindness (`FiniteLog.splitPassesBad`); even
  after a cut is fixed, monist dynamics carry no normative rule picking which cut ought to be
  privileged (`Boundaries.ParamIndep`).
- **Dumb baseline check:** as remarked by the alias `dumbBaselineAnyCutValid`, any arbitrary
  relabelling bijection satisfies `cutFactorizesStep` under monist dynamics alone, and
  brute-force enumeration of `PertEq` classes recovers the exact same body quotient up to
  bijection as any learner given the same external perturbations.

## Assumes and Does Not Show

- **Assumes:** deterministic `step : X → X`; constructive bijections for `Cut` and `DynAuto`;
  externally supplied perturbation families `Pert` for Section 3 quotient rigidity (no dynamical
  commutation required for `rigidityIffSamePertClasses`; commutation is added explicitly in
  `dynCommutingPertImpliesAutonomous`); externally supplied cut `c` and inhabited forward-invariant
  body guard `g` for Section 4 `ZiCore` packaging.
- **Does not show (`验 ⊭`, `独 ⊭`):** does not derive a cut `c`, a physical locality family
  `Pert`, a choice-bearing viability guard `g`, or a normative privilege rule from `step : X → X`
  alone, and finite trajectory prefixes cannot certify properties split inside an induced fiber.
-/

namespace Dao.Core.Communication.SubsystemFactorization

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries

universe u v w v₁ w₁ v₂ w₂ k₁ k₂

/-! ## 1. Unfactored Monist System, Constructive `Cut`, and Induced Observables -/

/-- An unfactored monist transition system: a carrier `X` and a single step map `step : X → X`,
with no preset subsystem split, observation window, or action alphabet. -/
structure Monist (X : Type u) where
  step : X → X

/-- Iterated step of a monist system. -/
def Monist.orbit {X : Type u} (M : Monist X) : Nat → X → X
  | 0, x => x
  | t + 1, x => M.step (M.orbit t x)

/-- View a monist system as a deterministic `Process` with trivial action type `PUnit`. -/
def Monist.toProcess {X : Type u} (M : Monist X) : Process X PUnit.{1} where
  step x _ y := y = M.step x

/-- A constructive subsystem factorization (cut) of `X` into body `B` and environment `E`. -/
structure Cut (X : Type u) (B : Type v) (E : Type w) where
  toFun : X → B × E
  invFun : B × E → X
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ p, toFun (invFun p) = p

/-- Endogenously induced observation window: the body coordinate of the cut. -/
def Cut.obs {X : Type u} {B : Type v} {E : Type w} (c : Cut X B E) (x : X) : B :=
  (c.toFun x).1

/-- Endogenously induced environment coordinate of the cut. -/
def Cut.env {X : Type u} {B : Type v} {E : Type w} (c : Cut X B E) (x : X) : E :=
  (c.toFun x).2

/-- Indistinguishability relation induced by the cut's body window. -/
def Cut.sameBody {X : Type u} {B : Type v} {E : Type w} (c : Cut X B E) (x y : X) : Prop :=
  c.obs x = c.obs y

/-- Induced one-step body update map under `M`. -/
def Cut.bodyStep {X : Type u} {B : Type v} {E : Type w}
    (c : Cut X B E) (M : Monist X) (b : B) (e : E) : B :=
  c.obs (M.step (c.invFun (b, e)))

/-- Induced one-step environment update map under `M`. -/
def Cut.envStep {X : Type u} {B : Type v} {E : Type w}
    (c : Cut X B E) (M : Monist X) (b : B) (e : E) : E :=
  c.env (M.step (c.invFun (b, e)))

/-- Any cut factorizes `M.step` exactly into `(c.bodyStep M, c.envStep M)`. -/
theorem cutFactorizesStep {X : Type u} {B : Type v} {E : Type w}
    (c : Cut X B E) (M : Monist X) (x : X) :
    c.toFun (M.step x) = (c.bodyStep M (c.obs x) (c.env x), c.envStep M (c.obs x) (c.env x)) := by
  unfold Cut.bodyStep Cut.envStep Cut.obs Cut.env
  have hx : c.invFun ((c.toFun x).1, (c.toFun x).2) = x := c.left_inv x
  rw [hx]

/-- Endogenously induced `T`-step observation prefix along `M.orbit`. -/
def Cut.prefixOf {X : Type u} {B : Type v} {E : Type w}
    (c : Cut X B E) (M : Monist X) : Nat → X → List B
  | 0, x => [c.obs x]
  | t + 1, x => c.prefixOf M t x ++ [c.obs (M.orbit (t + 1) x)]

/-- Body-to-environment causal leverage induced by `c` on `M`. -/
def Cut.BodyAffectsEnv {X : Type u} {B : Type v} {E : Type w}
    (c : Cut X B E) (M : Monist X) : Prop :=
  ∃ b₁ b₂ e, c.envStep M b₁ e ≠ c.envStep M b₂ e

/-- Environment-to-body causal leverage induced by `c` on `M`. -/
def Cut.EnvAffectsBody {X : Type u} {B : Type v} {E : Type w}
    (c : Cut X B E) (M : Monist X) : Prop :=
  ∃ b e₁ e₂, c.bodyStep M b e₁ ≠ c.bodyStep M b e₂

/-- Swapping body and environment produces the dual cut of the exact same carrier. -/
def Cut.swap {X : Type u} {B : Type v} {E : Type w} (c : Cut X B E) : Cut X E B where
  toFun x := (c.env x, c.obs x)
  invFun p := c.invFun (p.2, p.1)
  left_inv x := c.left_inv x
  right_inv p := by
    cases p with
    | mk e b =>
      change ((c.toFun (c.invFun (b, e))).2, (c.toFun (c.invFun (b, e))).1) = (e, b)
      rw [c.right_inv (b, e)]

/-- Swapping a cut exchanges body-to-environment and environment-to-body leverage. -/
theorem swapExchangesLeverage {X : Type u} {B : Type v} {E : Type w}
    (c : Cut X B E) (M : Monist X) :
    (c.swap.BodyAffectsEnv M ↔ c.EnvAffectsBody M) ∧
    (c.swap.EnvAffectsBody M ↔ c.BodyAffectsEnv M) :=
  ⟨⟨fun ⟨e₁, e₂, b, h⟩ => ⟨b, e₁, e₂, h⟩, fun ⟨b, e₁, e₂, h⟩ => ⟨e₁, e₂, b, h⟩⟩,
   ⟨fun ⟨e, b₁, b₂, h⟩ => ⟨b₁, b₂, e, h⟩, fun ⟨b₁, b₂, e, h⟩ => ⟨e, b₁, b₂, h⟩⟩⟩

/-- When the body update does not depend on the environment, `c.prefixOf` agrees at every
horizon for any two states sharing their initial body coordinate. -/
theorem autonomousBodyPreservesPrefix {X : Type u} {B : Type v} {E : Type w}
    (c : Cut X B E) (M : Monist X)
    (hAuto : ∀ b e₁ e₂, c.bodyStep M b e₁ = c.bodyStep M b e₂)
    {x y : X} (hSame : c.sameBody x y) :
    (∀ t, c.obs (M.orbit t x) = c.obs (M.orbit t y)) ∧
    (∀ T, c.prefixOf M T x = c.prefixOf M T y) := by
  have hObs : ∀ t, c.obs (M.orbit t x) = c.obs (M.orbit t y) := by
    intro t
    induction t with
    | zero => exact hSame
    | succ t ih =>
      unfold Monist.orbit
      have hx := congrArg Prod.fst (cutFactorizesStep c M (M.orbit t x))
      have hy := congrArg Prod.fst (cutFactorizesStep c M (M.orbit t y))
      change (c.toFun (M.step (M.orbit t x))).1 = (c.toFun (M.step (M.orbit t y))).1
      rw [hx, hy]
      exact (congrArg (fun b => c.bodyStep M b (c.env (M.orbit t x))) ih).trans
        (hAuto (c.obs (M.orbit t y)) (c.env (M.orbit t x)) (c.env (M.orbit t y)))
  refine ⟨hObs, ?_⟩
  intro T
  induction T with
  | zero => exact congrArg (fun b => [b]) hSame
  | succ T ih =>
    unfold Cut.prefixOf
    rw [ih, hObs (T + 1)]

/-! ## 2. General Gauge-Ambiguity Wall and 4-State Sharpness Witnesses -/

/-- A constructive dynamical automorphism of a monist system `M`. -/
structure DynAuto {X : Type u} (M : Monist X) where
  toFun : X → X
  invFun : X → X
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  comm : ∀ x, toFun (M.step x) = M.step (toFun x)

/-- The inverse of a dynamical automorphism also commutes with `M.step`. -/
theorem DynAuto.commInv {X : Type u} {M : Monist X} (σ : DynAuto M) (x : X) :
    σ.invFun (M.step x) = M.step (σ.invFun x) := by
  have h := congrArg σ.invFun (σ.comm (σ.invFun x))
  rw [σ.left_inv, σ.right_inv] at h
  exact h.symm

/-- Dynamical automorphisms commute with every iterate `M.orbit t`. -/
theorem DynAuto.commOrbitInv {X : Type u} {M : Monist X} (σ : DynAuto M) :
    ∀ t x, σ.invFun (M.orbit t x) = M.orbit t (σ.invFun x)
  | 0, _ => rfl
  | t + 1, x => by
    unfold Monist.orbit
    rw [σ.commInv, σ.commOrbitInv t x]

/-- Transport (gauge-conjugate) a cut along a dynamical automorphism `σ`. -/
def Cut.transport {X : Type u} {B : Type v} {E : Type w} {M : Monist X}
    (c : Cut X B E) (σ : DynAuto M) : Cut X B E where
  toFun x := c.toFun (σ.invFun x)
  invFun p := σ.toFun (c.invFun p)
  left_inv x := by
    change σ.toFun (c.invFun (c.toFun (σ.invFun x))) = x
    rw [c.left_inv, σ.right_inv]
  right_inv p := by
    change c.toFun (σ.invFun (σ.toFun (c.invFun p))) = p
    rw [σ.left_inv, c.right_inv]

/-- **General Gauge-Ambiguity Wall (`dynAutoTransportsCut`):**
every dynamical automorphism `σ` transports `c` to `c.transport σ`, which preserves the induced
coupled equations `(bodyStep, envStep)` and causal-leverage flags identically, conjugates the
observation window and `T`-step prefix by `σ.invFun`, and transports `Closed` predicates. -/
theorem dynAutoTransportsCut {X : Type u} {B : Type v} {E : Type w} {M : Monist X}
    (c : Cut X B E) (σ : DynAuto M) :
    (∀ x, (c.transport σ).obs x = c.obs (σ.invFun x)) ∧
    (∀ b e, (c.transport σ).bodyStep M b e = c.bodyStep M b e) ∧
    (∀ b e, (c.transport σ).envStep M b e = c.envStep M b e) ∧
    ((c.transport σ).BodyAffectsEnv M ↔ c.BodyAffectsEnv M) ∧
    ((c.transport σ).EnvAffectsBody M ↔ c.EnvAffectsBody M) ∧
    (∀ T x, (c.transport σ).prefixOf M T x = c.prefixOf M T (σ.invFun x)) ∧
    (∀ P : X → Prop, Closed c.sameBody P →
      Closed (c.transport σ).sameBody (fun x => P (σ.invFun x))) := by
  have hObs : ∀ x, (c.transport σ).obs x = c.obs (σ.invFun x) := fun _ => rfl
  have hBody : ∀ b e, (c.transport σ).bodyStep M b e = c.bodyStep M b e := by
    intro b e
    change c.obs (σ.invFun (M.step (σ.toFun (c.invFun (b, e))))) =
      c.obs (M.step (c.invFun (b, e)))
    rw [σ.commInv, σ.left_inv]
  have hEnv : ∀ b e, (c.transport σ).envStep M b e = c.envStep M b e := by
    intro b e
    change c.env (σ.invFun (M.step (σ.toFun (c.invFun (b, e))))) =
      c.env (M.step (c.invFun (b, e)))
    rw [σ.commInv, σ.left_inv]
  have hPref : ∀ T x, (c.transport σ).prefixOf M T x = c.prefixOf M T (σ.invFun x) := by
    intro T x
    induction T with
    | zero => rfl
    | succ T ih =>
      unfold Cut.prefixOf
      rw [ih, hObs, σ.commOrbitInv]
  refine ⟨hObs, hBody, hEnv, ?_, ?_, hPref, ?_⟩
  · constructor
    · rintro ⟨b₁, b₂, e, h⟩; exact ⟨b₁, b₂, e, by rwa [← hEnv, ← hEnv]⟩
    · rintro ⟨b₁, b₂, e, h⟩; exact ⟨b₁, b₂, e, by rwa [hEnv, hEnv]⟩
  · constructor
    · rintro ⟨b, e₁, e₂, h⟩; exact ⟨b, e₁, e₂, by rwa [← hBody, ← hBody]⟩
    · rintro ⟨b, e₁, e₂, h⟩; exact ⟨b, e₁, e₂, by rwa [hBody, hBody]⟩
  · intro P hCl x hx y hEq
    exact hCl (σ.invFun x) hx (σ.invFun y) hEq

/-- Remark (alias for `cutFactorizesStep c M`): absent external constraints, any arbitrary
bijection `Cut X B E` is an equally valid dynamical factorization of `M`. -/
abbrev dumbBaselineAnyCutValid {X : Type u} {B : Type v} {E : Type w}
    (M : Monist X) (c : Cut X B E) :
    ∀ x, c.toFun (M.step x) =
      (c.bodyStep M (c.obs x) (c.env x), c.envStep M (c.obs x) (c.env x)) :=
  cutFactorizesStep c M

/-- Identity cut on `Bool × Bool`. -/
def idCut4 : Cut (Bool × Bool) Bool Bool where
  toFun p := p
  invFun p := p
  left_inv _ := rfl
  right_inv _ := rfl

/-- Symmetric 4-state monist system `step (u, v) = (!u, !v)`. -/
def flipMonist4 : Monist (Bool × Bool) where
  step p := (!p.1, !p.2)

/-- Swap automorphism of `flipMonist4`. -/
def swapAuto4 : DynAuto flipMonist4 where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  comm _ := rfl

/-- **4-State Gauge-Ambiguity Witness (`gaugeAmbiguityFourStateWitness`):**
`idCut4` and `idCut4.transport swapAuto4` are conjugate cuts of `flipMonist4` with identical
induced coupled maps `(bodyStep, envStep)`, yet for `Safe (u, v) := u = true`:
1. `Safe` is `Observation.Closed` under `idCut4.sameBody`;
2. `idCut4.transport swapAuto4` suffers `Observation.FiberSplit` AND `FiniteLog.PrefixSplit`
   at every horizon `T : Nat` (blinding every `FiniteLog.SoundAlarm`). -/
theorem gaugeAmbiguityFourStateWitness :
    let cA := idCut4
    let cB := idCut4.transport swapAuto4
    let Safe : Bool × Bool → Prop := fun p => p.1 = true
    (∀ b e, cB.bodyStep flipMonist4 b e = cA.bodyStep flipMonist4 b e) ∧
    (∀ b e, cB.envStep flipMonist4 b e = cA.envStep flipMonist4 b e) ∧
    Closed cA.sameBody Safe ∧
    FiberSplit cB.obs Safe ∧
    (∀ T, PrefixSplit (cB.prefixOf flipMonist4) (fun _ => True) Safe T ∧
      (∀ alarm : List Bool → Bool,
        SoundAlarm (cB.prefixOf flipMonist4) (fun _ => True) Safe T alarm →
          ∃ p, ¬ Safe p ∧ alarm (cB.prefixOf flipMonist4 T p) = false) ∧
      ¬ ExactPrefixCert (cB.prefixOf flipMonist4) (fun _ => True) Safe T) := by
  intro cA cB Safe
  have hTr := dynAutoTransportsCut idCut4 swapAuto4
  have hObsEq : ∀ t, cB.obs (flipMonist4.orbit t (true, false)) =
      cB.obs (flipMonist4.orbit t (false, false)) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      unfold Monist.orbit flipMonist4
      change (!(cB.obs (flipMonist4.orbit t (true, false)))) =
        !(cB.obs (flipMonist4.orbit t (false, false)))
      exact congrArg Bool.not ih
  have hPrefEq : ∀ T, cB.prefixOf flipMonist4 T (true, false) =
      cB.prefixOf flipMonist4 T (false, false) := by
    intro T
    induction T with
    | zero => rfl
    | succ T ih =>
      unfold Cut.prefixOf
      rw [ih, hObsEq (T + 1)]
  refine ⟨hTr.2.1, hTr.2.2.1, fun _ hx _ hEq => hEq.symm.trans hx,
    ⟨(true, false), (false, false), rfl, rfl, Bool.noConfusion⟩, fun T => ?_⟩
  have hSplit : PrefixSplit (cB.prefixOf flipMonist4) (fun _ => True) Safe T :=
    ⟨(true, false), (false, false), trivial, trivial, hPrefEq T, rfl, Bool.noConfusion⟩
  refine ⟨hSplit, fun alarm hS => ?_, splitRefutesExactCert hSplit⟩
  obtain ⟨b, _, hb, ha⟩ := splitPassesBad hSplit alarm hS
  exact ⟨b, hb, ha⟩

/-- Directional 4-state monist system `step (u, v) = (u, u && v)`. -/
def dirMonist4 : Monist (Bool × Bool) where
  step p := (p.1, p.1 && p.2)

/-- **4-State Causal-Direction Reversal Witness (`causalDirectionReversalWitness`):**
for the exact same monist system `dirMonist4`, `cA = idCut4` and `cB = idCut4.swap` induce
strictly opposite causal directions (`BodyAffectsEnv ∧ ¬ EnvAffectsBody` vs
`¬ BodyAffectsEnv ∧ EnvAffectsBody`), and `Safe (u, v) := u = true` is `Closed` under `cA`
while suffering `FiberSplit` and `PrefixSplit` at every horizon `T` under `cB`. -/
theorem causalDirectionReversalWitness :
    let cA := idCut4
    let cB := idCut4.swap
    let Safe : Bool × Bool → Prop := fun p => p.1 = true
    (cA.BodyAffectsEnv dirMonist4 ∧ ¬ cA.EnvAffectsBody dirMonist4) ∧
    (¬ cB.BodyAffectsEnv dirMonist4 ∧ cB.EnvAffectsBody dirMonist4) ∧
    Closed cA.sameBody Safe ∧
    FiberSplit cB.obs Safe ∧
    (∀ T, PrefixSplit (cB.prefixOf dirMonist4) (fun _ => True) Safe T) := by
  intro cA cB Safe
  have hA_BA : cA.BodyAffectsEnv dirMonist4 := ⟨false, true, true, Bool.noConfusion⟩
  have hA_notEB : ¬ cA.EnvAffectsBody dirMonist4 := fun ⟨_, _, _, h⟩ => h rfl
  have hSw := swapExchangesLeverage idCut4 dirMonist4
  have hFixT : ∀ t, dirMonist4.orbit t (true, false) = (true, false) := by
    intro t; induction t with | zero => rfl | succ t ih => unfold Monist.orbit; rw [ih]; rfl
  have hFixF : ∀ t, dirMonist4.orbit t (false, false) = (false, false) := by
    intro t; induction t with | zero => rfl | succ t ih => unfold Monist.orbit; rw [ih]; rfl
  have hPrefEq : ∀ T, cB.prefixOf dirMonist4 T (true, false) =
      cB.prefixOf dirMonist4 T (false, false) := by
    intro T
    induction T with
    | zero => rfl
    | succ T ih =>
      unfold Cut.prefixOf
      rw [ih, hFixT (T + 1), hFixF (T + 1)]
      rfl
  exact ⟨⟨hA_BA, hA_notEB⟩, ⟨fun h => hA_notEB (hSw.1.mp h), hSw.2.mpr hA_BA⟩,
    fun _ hx _ hEq => hEq.symm.trans hx,
    ⟨(true, false), (false, false), rfl, rfl, Bool.noConfusion⟩,
    fun T => ⟨(true, false), (false, false), trivial, trivial, hPrefEq T, rfl, Bool.noConfusion⟩⟩

/-! ## 3. Exact Rigidity / Uniqueness `↔` Under Local Perturbations -/

/-- Two cuts induce the same body quotient up to constructive bijection. -/
def SameBodyQuotient {X : Type u} {B₁ : Type v₁} {E₁ : Type w₁} {B₂ : Type v₂} {E₂ : Type w₂}
    (c₁ : Cut X B₁ E₁) (c₂ : Cut X B₂ E₂) : Prop :=
  ∃ (φ : B₁ → B₂) (ψ : B₂ → B₁),
    (∀ b₁, ψ (φ b₁) = b₁) ∧ (∀ b₂, φ (ψ b₂) = b₂) ∧
    (∀ x, φ (c₁.obs x) = c₂.obs x)

/-- Constructive equivalence: given inhabitants of the environment types, two cuts induce the
same body quotient up to bijection iff their body-indistinguishability fibers coincide. -/
theorem sameBodyQuotientIffSameFiber
    {X : Type u} {B₁ : Type v₁} {E₁ : Type w₁} {B₂ : Type v₂} {E₂ : Type w₂}
    (c₁ : Cut X B₁ E₁) (c₂ : Cut X B₂ E₂) (e₁ : E₁) (e₂ : E₂) :
    SameBodyQuotient c₁ c₂ ↔ ∀ x y, c₁.sameBody x y ↔ c₂.sameBody x y := by
  constructor
  · rintro ⟨φ, ψ, hL, _, hφ⟩ x y
    constructor
    · intro h
      change c₂.obs x = c₂.obs y
      rw [← hφ x, ← hφ y, h]
    · intro h
      have h1 : ψ (φ (c₁.obs x)) = ψ (φ (c₁.obs y)) := by
        rw [hφ x, hφ y]; exact congrArg ψ h
      rwa [hL, hL] at h1
  · intro hFib
    let φ : B₁ → B₂ := fun b₁ => c₂.obs (c₁.invFun (b₁, e₁))
    let ψ : B₂ → B₁ := fun b₂ => c₁.obs (c₂.invFun (b₂, e₂))
    have hφx : ∀ x, φ (c₁.obs x) = c₂.obs x := fun x =>
      (hFib (c₁.invFun (c₁.obs x, e₁)) x).mp <| by
        change (c₁.toFun (c₁.invFun (c₁.obs x, e₁))).1 = c₁.obs x
        rw [c₁.right_inv (c₁.obs x, e₁)]
    have hψx : ∀ x, ψ (c₂.obs x) = c₁.obs x := fun x =>
      (hFib (c₂.invFun (c₂.obs x, e₂)) x).mpr <| by
        change (c₂.toFun (c₂.invFun (c₂.obs x, e₂))).1 = c₂.obs x
        rw [c₂.right_inv (c₂.obs x, e₂)]
    refine ⟨φ, ψ, fun b₁ => ?_, fun b₂ => ?_, hφx⟩
    · change ψ (c₂.obs (c₁.invFun (b₁, e₁))) = b₁
      rw [hψx]
      exact congrArg Prod.fst (c₁.right_inv (b₁, e₁))
    · change φ (c₁.obs (c₂.invFun (b₂, e₂))) = b₂
      rw [hφx]
      exact congrArg Prod.fst (c₂.right_inv (b₂, e₂))

/-- Equivalence relation generated by a family of local perturbations `Pert : K → X → X`. -/
inductive PertEq {X : Type u} {K : Type k₁} (Pert : K → X → X) : X → X → Prop where
  | refl (x : X) : PertEq Pert x x
  | step (k : K) (x : X) : PertEq Pert x (Pert k x)
  | symm {x y : X} : PertEq Pert x y → PertEq Pert y x
  | trans {x y z : X} : PertEq Pert x y → PertEq Pert y z → PertEq Pert x z

/-- A cut `c` is exact for a local perturbation family `Pert` when every perturbation leaves
the body coordinate unchanged and every body fiber is connected by finite chains of `Pert`. -/
def ExactForPert {X : Type u} {B : Type v} {E : Type w} {K : Type k₁}
    (c : Cut X B E) (Pert : K → X → X) : Prop :=
  (∀ k x, c.obs (Pert k x) = c.obs x) ∧ (∀ x y, c.sameBody x y → PertEq Pert x y)

/-- `ExactForPert` holds iff `c.sameBody` coincides pointwise with `PertEq Pert`. -/
theorem exactForPertIffEq {X : Type u} {B : Type v} {E : Type w} {K : Type k₁}
    (c : Cut X B E) (Pert : K → X → X) :
    ExactForPert c Pert ↔ ∀ x y, c.sameBody x y ↔ PertEq Pert x y := by
  constructor
  · rintro ⟨hInv, hConn⟩ x y
    refine ⟨hConn x y, ?_⟩
    intro hEq
    induction hEq with
    | refl _ => rfl
    | step k z => exact (hInv k z).symm
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    exact ⟨fun k x => ((h x (Pert k x)).mpr (.step k x)).symm, fun x y hS => (h x y).mp hS⟩

/-- **Quotient Rigidity Characterization (`rigidityIffSamePertClasses`):**
characterizes body-quotient matching for externally supplied perturbation families `Pert₁`,
`Pert₂` (without requiring dynamical commutation with `Monist M`; see
`dynCommutingPertImpliesAutonomous` for the dynamically coupled consequence):
1. When `c₁` is exact for `Pert₁`, a second cut `c₂` induces the same body quotient up to
   constructive bijection iff `c₂` is also exact for `Pert₁`.
2. When `c₁` is exact for `Pert₁` and `c₂` is exact for `Pert₂`, they induce the same body
   quotient up to constructive bijection iff `Pert₁` and `Pert₂` generate the exact same
   perturbation-invariance classes. -/
theorem rigidityIffSamePertClasses
    {X : Type u} {B₁ : Type v₁} {E₁ : Type w₁} {B₂ : Type v₂} {E₂ : Type w₂}
    {K₁ : Type k₁} {K₂ : Type k₂}
    (c₁ : Cut X B₁ E₁) (c₂ : Cut X B₂ E₂) (e₁ : E₁) (e₂ : E₂)
    (Pert₁ : K₁ → X → X) (Pert₂ : K₂ → X → X)
    (hEx₁ : ExactForPert c₁ Pert₁) :
    (SameBodyQuotient c₁ c₂ ↔ ExactForPert c₂ Pert₁) ∧
    (ExactForPert c₂ Pert₂ →
      (SameBodyQuotient c₁ c₂ ↔ ∀ x y, PertEq Pert₁ x y ↔ PertEq Pert₂ x y)) := by
  have hQ := sameBodyQuotientIffSameFiber c₁ c₂ e₁ e₂
  have hE₁ := (exactForPertIffEq c₁ Pert₁).mp hEx₁
  constructor
  · exact hQ.trans <| (Iff.intro
      (fun hFib x y => (hFib x y).symm.trans (hE₁ x y))
      (fun hE₂ x y => (hE₁ x y).trans (hE₂ x y).symm)).trans
      (exactForPertIffEq c₂ Pert₁).symm
  · intro hEx₂
    have hE₂ := (exactForPertIffEq c₂ Pert₂).mp hEx₂
    exact hQ.trans <| Iff.intro
      (fun hFib x y => (hE₁ x y).symm.trans ((hFib x y).trans (hE₂ x y)))
      (fun hP x y => (hE₁ x y).trans ((hP x y).trans (hE₂ x y).symm))

/-- **Dynamical Locality Consequence (`dynCommutingPertImpliesAutonomous`):**
when an externally supplied perturbation family `Pert` commutes with `M.step`, any cut exact
for `Pert` automatically has autonomous body dynamics (`c.bodyStep M` independent of `E`),
no environment-to-body causal leverage (`¬ c.EnvAffectsBody M`), and identical `T`-step
observation prefixes across every `PertEq`-equivalent pair. -/
theorem dynCommutingPertImpliesAutonomous {X : Type u} {B : Type v} {E : Type w} {K : Type k₁}
    (M : Monist X) (c : Cut X B E) (Pert : K → X → X)
    (hComm : ∀ k x, Pert k (M.step x) = M.step (Pert k x))
    (hEx : ExactForPert c Pert) :
    (∀ b e₁ e₂, c.bodyStep M b e₁ = c.bodyStep M b e₂) ∧
    ¬ c.EnvAffectsBody M ∧
    (∀ x y, PertEq Pert x y → ∀ T, c.prefixOf M T x = c.prefixOf M T y) := by
  have hEq := (exactForPertIffEq c Pert).mp hEx
  have hStep : ∀ x y, PertEq Pert x y → PertEq Pert (M.step x) (M.step y) := by
    intro x y h
    induction h with
    | refl z => exact .refl (M.step z)
    | step k z =>
      have hk : Pert k (M.step z) = M.step (Pert k z) := hComm k z
      exact hk ▸ .step k (M.step z)
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  have hAuto : ∀ b e₁ e₂, c.bodyStep M b e₁ = c.bodyStep M b e₂ := by
    intro b e₁ e₂
    have hs1 : c.obs (c.invFun (b, e₁)) = b := by
      change (c.toFun (c.invFun (b, e₁))).1 = b; rw [c.right_inv (b, e₁)]
    have hs2 : c.obs (c.invFun (b, e₂)) = b := by
      change (c.toFun (c.invFun (b, e₂))).1 = b; rw [c.right_inv (b, e₂)]
    have hP : PertEq Pert (c.invFun (b, e₁)) (c.invFun (b, e₂)) :=
      (hEq _ _).mp (hs1.trans hs2.symm)
    exact (hEq _ _).mpr (hStep _ _ hP)
  refine ⟨hAuto, fun ⟨b, e₁, e₂, hNe⟩ => hNe (hAuto b e₁ e₂), ?_⟩
  intro x y hP T
  exact (autonomousBodyPreservesPrefix c M hAuto ((hEq x y).mpr hP)).2 T

/-- 8-state carrier `Bool × (Bool × Bool)` for the locality-dropping sharpness witness. -/
abbrev X8 : Type := Bool × (Bool × Bool)

/-- Standard cut separating the first bit (body) from the two environment bits. -/
def cutStd8 : Cut X8 Bool (Bool × Bool) where
  toFun x := x
  invFun p := p
  left_inv _ := rfl
  right_inv _ := rfl

/-- Twisted same-dimension cut with body `b xor e₂`. -/
def cutTwist8 : Cut X8 Bool (Bool × Bool) where
  toFun p := (xor p.1 p.2.2, p.2)
  invFun p := (xor p.1 p.2.2, p.2)
  left_inv p := by cases p with | mk b e => cases e with | mk e₁ e₂ => cases b <;> cases e₂ <;> rfl
  right_inv p := by cases p with | mk b e => cases e with | mk e₁ e₂ => cases b <;> cases e₂ <;> rfl

/-- Alternative cut absorbing the unconstrained environment bit `e₂` into the body. -/
def cutAbsorb8 : Cut X8 (Bool × Bool) Bool where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun p := (p.1.1, (p.2, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Full local-environment perturbation family flipping either `e₁` (`false`) or `e₂` (`true`). -/
def pertFull8 : Bool → X8 → X8
  | false, (b, (e₁, e₂)) => (b, (!e₁, e₂))
  | true,  (b, (e₁, e₂)) => (b, (e₁, !e₂))

/-- Reduced perturbation family after dropping `flipE₂`. -/
def pertDropOne8 : PUnit.{1} → X8 → X8
  | ⟨⟩, (b, (e₁, e₂)) => (b, (!e₁, e₂))

/-- **Sharpness Witness (`droppingOnePertRestoresGauge`):**
1. Under the full locality family `pertFull8`, `cutStd8` is exact (`ExactForPert`).
2. After dropping the single perturbation flipping `e₂` (`pertDropOne8`), gauge non-uniqueness
   returns immediately: both `cutStd8` and the twisted same-dimension cut `cutTwist8` are
   invariant under `pertDropOne8` yet satisfy `¬ SameBodyQuotient cutStd8 cutTwist8`; moreover,
   `cutAbsorb8` is exact for `pertDropOne8` while also satisfying `¬ SameBodyQuotient cutStd8 cutAbsorb8`. -/
theorem droppingOnePertRestoresGauge :
    ExactForPert cutStd8 pertFull8 ∧
    (∀ k x, cutStd8.obs (pertDropOne8 k x) = cutStd8.obs x) ∧
    (∀ k x, cutTwist8.obs (pertDropOne8 k x) = cutTwist8.obs x) ∧
    ¬ SameBodyQuotient cutStd8 cutTwist8 ∧
    (∃ x, cutTwist8.obs (pertFull8 true x) ≠ cutTwist8.obs x) ∧
    ExactForPert cutAbsorb8 pertDropOne8 ∧
    ¬ SameBodyQuotient cutStd8 cutAbsorb8 := by
  have hFullEx : ExactForPert cutStd8 pertFull8 := by
    refine ⟨fun k x => by cases k <;> rfl, ?_⟩
    rintro ⟨b₁, ⟨e₁, e₂⟩⟩ ⟨b₂, ⟨f₁, f₂⟩⟩ hSame
    have hb : b₁ = b₂ := hSame
    subst hb
    have h1 : PertEq pertFull8 (b₁, (e₁, e₂)) (b₁, (f₁, e₂)) := by
      cases e₁ <;> cases f₁
      · exact .refl _
      · exact .step false (b₁, (false, e₂))
      · exact .step false (b₁, (true, e₂))
      · exact .refl _
    have h2 : PertEq pertFull8 (b₁, (f₁, e₂)) (b₁, (f₁, f₂)) := by
      cases e₂ <;> cases f₂
      · exact .refl _
      · exact .step true (b₁, (f₁, false))
      · exact .step true (b₁, (f₁, true))
      · exact .refl _
    exact .trans h1 h2
  have hAbsorbEx : ExactForPert cutAbsorb8 pertDropOne8 := by
    refine ⟨fun _ _ => rfl, ?_⟩
    rintro ⟨b₁, ⟨e₁, e₂⟩⟩ ⟨b₂, ⟨f₁, f₂⟩⟩ hSame
    have hb : b₁ = b₂ := congrArg Prod.fst hSame
    have he₂ : e₂ = f₂ := congrArg Prod.snd hSame
    subst hb; subst he₂
    cases e₁ <;> cases f₁
    · exact .refl _
    · exact .step ⟨⟩ (b₁, (false, e₂))
    · exact .step ⟨⟩ (b₁, (true, e₂))
    · exact .refl _
  have hNotTwist : ¬ SameBodyQuotient cutStd8 cutTwist8 := fun hQ => by
    have h := ((sameBodyQuotientIffSameFiber cutStd8 cutTwist8 (false, false) (false, false)).mp hQ
      (false, (false, false)) (false, (false, true))).mp rfl
    exact Bool.noConfusion h
  have hNotAbsorb : ¬ SameBodyQuotient cutStd8 cutAbsorb8 := fun hQ => by
    have h := ((sameBodyQuotientIffSameFiber cutStd8 cutAbsorb8 (false, false) false).mp hQ
      (false, (false, false)) (false, (false, true))).mp rfl
    exact Bool.noConfusion (congrArg Prod.snd h)
  exact ⟨hFullEx, fun _ _ => rfl, fun _ _ => rfl, hNotTwist,
    ⟨(false, (false, false)), Bool.noConfusion⟩, hAbsorbEx, hNotAbsorb⟩

/-! ## 4. Supplied Self-Maintaining Cut Packages `Unit.Triple` / `CanKeep` and `独 ⊭` Boundary -/

/-- Package a supplied cut `c` and body guard `g` as a `Unit.Triple` using `c.obs` directly as
the window (no separate window is named); `M.toProcess` carries trivial action type `PUnit.{1}`. -/
def Cut.toTriple {X : Type u} {B : Type v} {E : Type w}
    (c : Cut X B E) (M : Monist X) (g : B → Prop) : Triple X PUnit.{1} B where
  proc := M.toProcess
  window := c.obs
  guard x := g (c.obs x)

/-- A supplied body guard `g` is self-maintaining under a supplied cut `c` when `g` is inhabited
and forward-invariant under `c.bodyStep M` for every environment state `e : E`. -/
def Cut.SelfMaintaining {X : Type u} {B : Type v} {E : Type w}
    (c : Cut X B E) (M : Monist X) (g : B → Prop) : Prop :=
  (∃ b : B, g b) ∧ ∀ b : B, g b → ∀ e : E, g (c.bodyStep M b e)

/-- **Self-Maintaining Cut Packaging (`selfMaintainingCutInducesZiCore`):**
given a supplied cut `c`, a supplied inhabited forward-invariant body guard `g`
(`c.SelfMaintaining M g`), and an environment inhabitant `e₀ : E`, using `c.obs` directly as the
window yields a `Unit.Triple` and inhabited `ZiCore X PUnit.{1} B`. Because `M.toProcess` has
trivial action type `PUnit.{1}` (zero action choice), both `Triple.body` and
`OneOperator.CanKeep` collapse to deterministic forward invariance of `g ∘ c.obs`:
1. `(c.toTriple M g).body x ↔ g (c.obs x)`;
2. `OneOperator.CanKeep (c.toTriple M g) x ↔ g (c.obs x)`;
3. there exists a `ZiCore X PUnit.{1} B` whose underlying triple is `c.toTriple M g` and whose
   seed lives inside its body. -/
theorem selfMaintainingCutInducesZiCore {X : Type u} {B : Type v} {E : Type w}
    (c : Cut X B E) (M : Monist X) (g : B → Prop)
    (hSM : c.SelfMaintaining M g) (e₀ : E) :
    (∀ x, (c.toTriple M g).body x ↔ g (c.obs x)) ∧
    (∀ x, CanKeep (c.toTriple M g) x ↔ g (c.obs x)) ∧
    (∃ z : ZiCore X PUnit.{1} B, z.toTriple = c.toTriple M g) := by
  let T := c.toTriple M g
  have hStepG : ∀ x, g (c.obs x) → g (c.obs (M.step x)) := by
    intro x hx
    have hF : c.obs (M.step x) = c.bodyStep M (c.obs x) (c.env x) :=
      congrArg Prod.fst (cutFactorizesStep c M x)
    rw [hF]
    exact hSM.2 (c.obs x) hx (c.env x)
  have hBody : ∀ x, T.body x ↔ g (c.obs x) := by
    intro x
    constructor
    · intro h
      exact (T.bodyCert.1.within x h).1
    · intro hg
      refine T.bodyLargest (K := fun y => g (c.obs y))
        ⟨fun y hy => ⟨hy, ⟨⟩, M.step y, rfl⟩,
         fun y _ z hz hy => by
           change z = M.step y at hz
           rw [hz]; exact hStepG y hy⟩
        (fun _ hy _ hEq => by
          change c.obs _ = c.obs _ at hEq
          rwa [← hEq]) x hg
  have hKeep : ∀ x, CanKeep T x ↔ g (c.obs x) := by
    intro x
    constructor
    · intro h
      have ⟨_, ok⟩ := (gfpFixed (chooseOpMono T) x).mp h
      exact (ok x rfl).1
    · intro hg
      refine (canKeepIff T x).mpr ⟨fun y => g (c.obs y), hg, fun y hy => ?_⟩
      refine ⟨⟨⟩, fun r hEq => ?_⟩
      have hr : g (c.obs r) := Eq.subst (motive := g) hEq hy
      exact ⟨hr, ⟨M.step r, rfl⟩, fun z hz => by
        change z = M.step r at hz
        rw [hz]; exact hStepG r hr⟩
  obtain ⟨b₀, hb₀⟩ := hSM.1
  let seed := c.invFun (b₀, e₀)
  have hSeedObs : c.obs seed = b₀ := congrArg Prod.fst (c.right_inv (b₀, e₀))
  have hAlive : T.body seed := (hBody seed).mpr (by rwa [hSeedObs])
  exact ⟨hBody, hKeep, ⟨{ toTriple := T, seed := seed, alive := hAlive }, rfl⟩⟩

/-- **Normative Non-Entailment (`独 ⊭`) (`monistDynamicsCannotSelectCut`):**
any descriptive law depending only on the monist dynamics is `Boundaries.ParamIndep` over the
cut-choice parameter `V`, so whenever it holds of `M` and some rival cut `v₀` violates
`ShouldPrivilege`, the descriptive law cannot entail `ShouldPrivilege`. -/
theorem monistDynamicsCannotSelectCut {X : Type u} {V : Type v}
    (DLaw : Monist X → Prop) (ShouldPrivilege : V → Prop)
    {M : Monist X} (hLaw : DLaw M) {v₀ : V} (hFail : ¬ ShouldPrivilege v₀) :
    ParamIndep (fun (M' : Monist X) (_ : V) => DLaw M') ∧
    ¬ (∀ M' v', DLaw M' → ShouldPrivilege v') :=
  have hInd : ParamIndep (fun (M' : Monist X) (_ : V) => DLaw M') :=
    paramIndepOfDynamics DLaw
  ⟨hInd, hInd.cannotEntail (v := v₀) hLaw hFail⟩

/-- Concrete instantiation on `dirMonist4`: even if a normative criterion privileges `idCut4`
(`false`) and rejects `idCut4.swap` (`true`), any descriptive law of `dirMonist4` alone cannot
entail which cut humans ought to privilege. -/
theorem fourStateCutPrivilegeNonEntail (DLaw : Monist (Bool × Bool) → Prop)
    (hLaw : DLaw dirMonist4) :
    let ShouldPrivilege : Bool → Prop := fun b => b = false
    ParamIndep (fun (M' : Monist (Bool × Bool)) (_ : Bool) => DLaw M') ∧
    ShouldPrivilege false ∧ ¬ ShouldPrivilege true ∧
    ¬ (∀ M' b, DLaw M' → ShouldPrivilege b) :=
  let h := monistDynamicsCannotSelectCut DLaw (fun b : Bool => b = false) hLaw (v₀ := true)
    Bool.noConfusion
  ⟨h.1, rfl, Bool.noConfusion, h.2⟩

end Dao.Core.Communication.SubsystemFactorization
