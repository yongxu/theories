import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Communication.SubsystemFactorization

set_option autoImplicit false
set_option genInjectivity false

/-!
# Choice-Bearing Cut Controllability and Non-Commuting Spillover

Starting from a single monist map `M : Monist X`, a cut `c : Cut X B E`, and a non-trivial family
of internal perturbations `Pert : Act → X → X` acting before `M.step` (`x ↦ M.step (Pert a x)`),
this module lifts subsystem factorization from deterministic single-action invariance to a genuine
choice-bearing game read solely through the induced body window `c.obs`.

**Main theorem.** `monistControllableIff`: for any cut `c`, monist dynamics `M`, internal
perturbations `Pert`, and body-observable guard `g ∘ c.obs`, `CanKeep (c.toChoiceTriple M Pert g) x`
holds if and only if there is a body-level region `K : B → Prop` containing `c.obs x` inside `g`
where each `b` in `K` admits a single action `a : Act` keeping `c.actBodyStep M Pert b e a` inside
`K` for every environment state `e : E`.

**Main theorem.** `bodyClosureReducesToBodyGame`: whenever `BodyClosure c M Pert` holds (for
instance when `Pert` preserves the environment coordinate locally and `M` has autonomous body
dynamics), `CanKeep (c.toChoiceTriple M Pert g) x` reduces identically to the pure body-level
choice game `CanKeep (c.toBodyChoiceTriple M Pert e₀ g) (c.obs x)` independently of `e₀ : E`.

**Main theorem.** `monistChoiceMattersWitness`: on the 6-state oscillating monist system
`oscMonist6` (`Place × Bool`) with two internal environment-preserving perturbations `Act := Bool`,
`CanKeep` holds on both safe body states and strictly separates from both `ViabilityKernel` and
`Triple.body`; every constant policy hits `.lost` within two steps from every safe initial state,
whereas the `c.obs`-adaptive policy `adaptivePolicy6` keeps the guard forever.

**Main theorem.** `nonCommutingPertBreaksCutSafety`: on the 6-state matching system
`matchMonist6` (`Place × Bool`), comparing the environment-preserving baseline `pertAlign6` against
`pertLeak6` — which has the exact same body action on every `(act, x)` and differs solely by a
single-point environment leak at `(true, (.left, true))` — isolates the causal effect of
non-commutation: `pertAlign6` keeps `CanKeep` on all four safe states with `Closed` infinite
survival and no `PrefixSplit` at any horizon `T`, whereas `pertLeak6` violates `PertPreservesEnv`,
fails dynamical commutation, creates `FiberSplit` and `PrefixSplit` at horizon `0` under
`fun _ => true` (blinding every `SoundAlarm` and refuting `ExactPrefixCert`), and collapses
`CanKeep` to empty on all six states, even though full state visibility (`window = id`) keeps
`CanKeep` on all four safe states.

**Main theorem.** `pertDynamicsCannotSelectPolicy`: instantiating `Boundaries.ParamIndep`, any
descriptive law depending only on `(M, Pert, c)` cannot exclude a rival policy or guard violating a
normative privilege target (`独 ⊭`), instantiated concretely on `oscMonist6`
(`sixStatePolicyPrivilegeNonEntail`).

## Source -> Transformation -> Cost Ledger

- **Sources:** a monist map `M.step : X → X`, a constructive bijection `c : Cut X B E`, an internal
  perturbation family `Pert : Act → X → X`, and a body guard `g : B → Prop`.
- **Transformation:** `M.toActProcess Pert` composes `Pert` with `M.step`; using `c.obs` directly as
  the observation window builds `c.toChoiceTriple M Pert g : Triple X Act B`, whose `CanKeep`
  region is characterized constructively by `QuotientControlled` and reduced under `BodyClosure` to
  `c.toBodyChoiceTriple M Pert e₀ g` on `B`.
- **Costs and walls:** if `Pert` leaks into the environment (`¬ PertPreservesEnv`), `c.obs` can
  lose controllability completely despite full-state recoverability; finite prefixes at a split
  horizon cannot certify future safety; descriptive triples carry no normative criterion selecting
  which policy or guard ought to be privileged.
- **Dumb baseline check:** `dumbConstantPolicyFailsAll` shows that on `oscMonist6`, every constant
  policy `fun _ => a` fails by `t = 2` from every initially safe state, whereas `adaptivePolicy6`
  reading only `c.obs` survives for all `t`.

## Assumes and Does Not Show

- **Assumes:** deterministic `M.step : X → X`, constructive bijection `Cut X B E`, externally
  supplied actuator family `Pert : Act → X → X`, and body-observable guard `g : B → Prop`.
  `bodyClosureReducesToBodyGame` additionally assumes `BodyClosure c M Pert` and an environment
  inhabitant `e₀ : E`.
- **Does not show (`验 ⊭`, `独 ⊭`):** does not derive `Cut`, `Pert`, or `g` from `M.step` alone;
  `CanKeep` asserts existence of a safe action per reading rather than computing an optimal policy
  on arbitrary infinite carriers; finite prefix logs do not certify split properties; and descriptive
  dynamics do not entail normative preferences over policies or cuts.
-/

namespace Dao.Core.Communication.EndogenousCutEmergence

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Communication.SubsystemFactorization

universe u v w a p

/-! ## 1. Choice-Bearing Monist Dynamics and Cut-Commuting Perturbations -/

/-- A monist system `M` equipped with an internal perturbation/actuator family `Pert : Act → X → X`
acting before `M.step`: `step x a y ↔ y = M.step (Pert a x)`. -/
def toActProcess {X : Type u} {Act : Type a}
    (M : Monist X) (Pert : Act → X → X) : Process X Act where
  step x a y := y = M.step (Pert a x)

/-- Every action is enabled at every state under `toActProcess`. -/
theorem toActProcessEnabled {X : Type u} {Act : Type a}
    (M : Monist X) (Pert : Act → X → X) (x : X) (act : Act) :
    Enabled (toActProcess M Pert) x act :=
  ⟨M.step (Pert act x), rfl⟩

/-- Induced one-step body update under perturbation `act` followed by `M.step`. -/
def actBodyStep {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X)
    (b : B) (e : E) (act : Act) : B :=
  c.obs (M.step (Pert act (c.invFun (b, e))))

/-- Induced one-step environment update under perturbation `act` followed by `M.step`. -/
def actEnvStep {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X)
    (b : B) (e : E) (act : Act) : E :=
  c.env (M.step (Pert act (c.invFun (b, e))))

/-- Any cut factorizes the perturbed monist step exactly into `(actBodyStep, actEnvStep)`. -/
theorem cutFactorizesActStep {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X) (act : Act) (x : X) :
    c.toFun (M.step (Pert act x)) =
      (actBodyStep c M Pert (c.obs x) (c.env x) act,
       actEnvStep c M Pert (c.obs x) (c.env x) act) := by
  unfold actBodyStep actEnvStep Cut.obs Cut.env
  have hx : c.invFun ((c.toFun x).1, (c.toFun x).2) = x := c.left_inv x
  rw [hx]

/-- Closed-loop trajectory driven by a memoryless body-reading policy `π : B → Act`. -/
def policyOrbit {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X) (π : B → Act) : Nat → X → X
  | 0, x => x
  | t + 1, x =>
    let cur := policyOrbit c M Pert π t x
    M.step (Pert (π (c.obs cur)) cur)

/-- Body observation prefix up to horizon `T` along `policyOrbit`. -/
def actPrefixOf {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X) (π : B → Act) : Nat → X → List B
  | 0, x => [c.obs x]
  | t + 1, x => actPrefixOf c M Pert π t x ++ [c.obs (policyOrbit c M Pert π (t + 1) x)]

/-- Cut-commuting internal perturbations: every perturbation leaves the environment coordinate
strictly unchanged. -/
def PertPreservesEnv {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (Pert : Act → X → X) : Prop :=
  ∀ act x, c.env (Pert act x) = c.env x

/-- Stronger locality condition: `Pert` preserves the environment coordinate and its effect on the
body coordinate does not depend on the environment. -/
def PertBodyLocal {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (Pert : Act → X → X) : Prop :=
  PertPreservesEnv c Pert ∧
  ∀ act b e₁ e₂, c.obs (Pert act (c.invFun (b, e₁))) = c.obs (Pert act (c.invFun (b, e₂)))

/-- When `PertPreservesEnv` holds, `Pert` decomposes into a body update and the identity on `E`. -/
theorem pertPreservesEnvFactors {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (Pert : Act → X → X)
    (hPres : PertPreservesEnv c Pert) (act : Act) (x : X) :
    c.toFun (Pert act x) = (c.obs (Pert act x), c.env x) :=
  Prod.ext rfl (hPres act x)

/-- Environment-independence of the induced perturbed body dynamics. -/
def BodyClosure {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X) : Prop :=
  ∀ act b e₁ e₂, actBodyStep c M Pert b e₁ act = actBodyStep c M Pert b e₂ act

/-- Body-independent perturbations composed with autonomous body dynamics automatically satisfy
`BodyClosure` (only the body-locality half of `PertBodyLocal` is needed once `hAuto` erases
environment dependence in `c.bodyStep`). -/
theorem bodyClosureOfLocalAndAuto {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X)
    (hObsLocal : ∀ act b e₁ e₂,
      c.obs (Pert act (c.invFun (b, e₁))) = c.obs (Pert act (c.invFun (b, e₂))))
    (hAuto : ∀ b e₁ e₂, c.bodyStep M b e₁ = c.bodyStep M b e₂) :
    BodyClosure c M Pert := by
  intro act b e₁ e₂
  have h1 : actBodyStep c M Pert b e₁ act =
      c.bodyStep M (c.obs (Pert act (c.invFun (b, e₁))))
        (c.env (Pert act (c.invFun (b, e₁)))) :=
    congrArg Prod.fst (cutFactorizesStep c M (Pert act (c.invFun (b, e₁))))
  have h2 : actBodyStep c M Pert b e₂ act =
      c.bodyStep M (c.obs (Pert act (c.invFun (b, e₂))))
        (c.env (Pert act (c.invFun (b, e₂)))) :=
    congrArg Prod.fst (cutFactorizesStep c M (Pert act (c.invFun (b, e₂))))
  rw [h1, h2, hObsLocal act b e₁ e₂]
  exact hAuto _ _ _

/-- Choice-bearing cut triple using `c.obs` directly as the window (no external window added). -/
def toChoiceTriple {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X) (g : B → Prop) :
    Triple X Act B where
  proc := toActProcess M Pert
  window := c.obs
  guard x := g (c.obs x)

/-- With trivial single identity perturbation, `toChoiceTriple` reduces identically to
`Cut.toTriple`. -/
theorem toChoiceTripleTrivialEq {X : Type u} {B : Type v} {E : Type w}
    (c : Cut X B E) (M : Monist X) (g : B → Prop) :
    toChoiceTriple c M (fun (_ : PUnit.{1}) x => x) g = c.toTriple M g :=
  rfl

/-- Because every action is enabled in `toActProcess`, the unit's body always lies inside
`CanKeep` whenever `Act` is inhabited (while `CanKeep` can be strictly larger). -/
theorem bodySubCanKeepOfInhabited {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X) (g : B → Prop)
    (act₀ : Act) {x : X} (hBody : (toChoiceTriple c M Pert g).body x) :
    CanKeep (toChoiceTriple c M Pert g) x :=
  canKeepOfBody (toChoiceTriple c M Pert g)
    (fun _ _ => ⟨act₀, fun r _ => toActProcessEnabled M Pert r act₀⟩) x hBody

/-! ## 2. Exact Quotient-Controllability `↔` and Body-Level Reduction -/

/-- Constructive quotient controllability predicate: there is a body region `K : B → Prop`
containing `c.obs x`, lying inside `g`, such that every `b` in `K` has one action keeping
`actBodyStep c M Pert b e act` in `K` for all environment states `e : E`. -/
def QuotientControlled {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X) (g : B → Prop) (x : X) : Prop :=
  Exists fun K : B → Prop =>
    K (c.obs x) ∧ ∀ b : B, K b → g b ∧ Exists fun act : Act =>
      ∀ e : E, K (actBodyStep c M Pert b e act)

/-- **Exact Quotient-Controllability Equivalence (`monistControllableIff`):**
`g ∘ c.obs` is keepable from the induced body quotient under `Pert` if and only if
`OneOperator.CanKeep (toChoiceTriple c M Pert g) x`. -/
theorem monistControllableIff {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X) (g : B → Prop) (x : X) :
    QuotientControlled c M Pert g x ↔ CanKeep (toChoiceTriple c M Pert g) x := by
  let T := toChoiceTriple c M Pert g
  constructor
  · rintro ⟨K, hxK, hStep⟩
    refine (canKeepIff T x).mpr ⟨fun y => K (c.obs y), hxK, fun y hy => ?_⟩
    obtain ⟨_, act, hNext⟩ := hStep (c.obs y) hy
    refine ⟨act, fun r hEq => ?_⟩
    have hr : c.obs r = c.obs y := hEq.symm
    refine ⟨(hStep (c.obs r) (hr ▸ hy)).1, toActProcessEnabled M Pert r act, fun t ht => ?_⟩
    change t = M.step (Pert act r) at ht
    rw [ht]
    have hObsT : c.obs (M.step (Pert act r)) = actBodyStep c M Pert (c.obs r) (c.env r) act :=
      congrArg Prod.fst (cutFactorizesActStep c M Pert act r)
    rw [hObsT, hr]
    exact hNext (c.env r)
  · intro hKeep
    refine ⟨fun b => Exists fun y => c.obs y = b ∧ CanKeep T y, ⟨x, rfl, hKeep⟩, ?_⟩
    rintro b ⟨y, hyb, hyK⟩
    obtain ⟨act, ok⟩ := (gfpFixed (chooseOpMono T) y).mp hyK
    have hgy : g b := hyb ▸ (ok y rfl).1
    refine ⟨hgy, act, fun e => ?_⟩
    let r := c.invFun (b, e)
    have hrObs : c.obs r = b := congrArg Prod.fst (c.right_inv (b, e))
    have hEq : T.window y = T.window r := hyb.trans hrObs.symm
    have hNextK : CanKeep T (M.step (Pert act r)) := (ok r hEq).2.2 _ rfl
    exact ⟨M.step (Pert act r), rfl, hNextK⟩

/-- Pure body-level choice triple obtained by fixing any reference environment `e₀ : E`. -/
def toBodyChoiceTriple {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X) (e₀ : E) (g : B → Prop) :
    Triple B Act B where
  proc := ⟨fun b act b' => b' = actBodyStep c M Pert b e₀ act⟩
  window := id
  guard := g

/-- **Body-Closure Reduction (`bodyClosureReducesToBodyGame`):**
under `BodyClosure c M Pert`, `CanKeep` of the full monist choice triple reduces identically to
`CanKeep` of the pure body-level choice game on `B` with full body visibility, independently of the
reference environment `e₀ : E`. -/
theorem bodyClosureReducesToBodyGame {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X) (g : B → Prop)
    (hBC : BodyClosure c M Pert) (e₀ : E) (x : X) :
    (CanKeep (toChoiceTriple c M Pert g) x ↔ CanKeep (toBodyChoiceTriple c M Pert e₀ g) (c.obs x)) ∧
    (CanKeep (toBodyChoiceTriple c M Pert e₀ g) (c.obs x) ↔
      Gfp (fun K b => g b ∧ Exists fun act : Act => K (actBodyStep c M Pert b e₀ act)) (c.obs x)) := by
  let TB := toBodyChoiceTriple c M Pert e₀ g
  have h1 : CanKeep (toChoiceTriple c M Pert g) x ↔ CanKeep TB (c.obs x) := by
    refine (monistControllableIff c M Pert g x).symm.trans ?_
    constructor
    · rintro ⟨K, hxK, hStep⟩
      refine (canKeepIff TB (c.obs x)).mpr ⟨K, hxK, fun b hb => ?_⟩
      obtain ⟨hgb, act, hNext⟩ := hStep b hb
      refine ⟨act, fun r hEq => ?_⟩
      have hr : r = b := hEq.symm
      rw [hr]
      exact ⟨hgb, ⟨actBodyStep c M Pert b e₀ act, rfl⟩, fun t ht => ht ▸ hNext e₀⟩
    · intro hB
      obtain ⟨K, hxK, hStep⟩ := (canKeepIff TB (c.obs x)).mp hB
      refine ⟨K, hxK, fun b hb => ?_⟩
      obtain ⟨act, ok⟩ := hStep b hb
      refine ⟨(ok b rfl).1, act, fun e => ?_⟩
      rw [hBC act b e e₀]
      exact (ok b rfl).2.2 _ rfl
  have h2 : CanKeep TB (c.obs x) ↔
      Gfp (fun K b => g b ∧ Exists fun act : Act => K (actBodyStep c M Pert b e₀ act)) (c.obs x) :=
    (canKeepSeeingAll TB (fun _ _ h => h) (c.obs x)).trans
      ⟨gfpMono (fun _ _ h => ⟨h.1, match h.2 with | ⟨act, _, hAll⟩ => ⟨act, hAll _ rfl⟩⟩) (c.obs x),
       gfpMono (fun _ _ h => ⟨h.1, match h.2 with | ⟨act, hK⟩ => ⟨act, ⟨_, rfl⟩, fun _ ht => ht ▸ hK⟩⟩) (c.obs x)⟩
  exact ⟨h1, h2⟩

/-- Under `BodyClosure`, the reduced body-level `CanKeep` region does not depend on which
reference environment `e₁, e₂ : E` is picked. -/
theorem bodyChoiceGameEnvIndep {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X) (g : B → Prop)
    (hBC : BodyClosure c M Pert) (e₁ e₂ : E) (x : X) :
    CanKeep (toBodyChoiceTriple c M Pert e₁ g) (c.obs x) ↔
    CanKeep (toBodyChoiceTriple c M Pert e₂ g) (c.obs x) :=
  (bodyClosureReducesToBodyGame c M Pert g hBC e₁ x).1.symm.trans
    (bodyClosureReducesToBodyGame c M Pert g hBC e₂ x).1

/-- Soundness of an explicit body-readable policy `π : B → Act`: if `K : B → Prop` is invariant
under `π` for every environment `e : E`, then `policyOrbit` stays inside `K` and `g` forever and
every `c.sameBody`-equivalent start also stays safe forever. -/
theorem policyOrbitKeepsGuard {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X) (g : B → Prop)
    (π : B → Act) (K : B → Prop)
    (hInv : ∀ b, K b → g b ∧ ∀ e : E, K (actBodyStep c M Pert b e (π b)))
    {x : X} (hx : K (c.obs x)) :
    (∀ t, K (c.obs (policyOrbit c M Pert π t x)) ∧ g (c.obs (policyOrbit c M Pert π t x))) ∧
    (∀ y, c.sameBody x y → ∀ t, g (c.obs (policyOrbit c M Pert π t y))) := by
  have hK : ∀ z, K (c.obs z) → ∀ t, K (c.obs (policyOrbit c M Pert π t z)) := by
    intro z hz t
    induction t with
    | zero => exact hz
    | succ t ih =>
      let cur := policyOrbit c M Pert π t z
      have hStep : c.obs (M.step (Pert (π (c.obs cur)) cur)) =
          actBodyStep c M Pert (c.obs cur) (c.env cur) (π (c.obs cur)) :=
        congrArg Prod.fst (cutFactorizesActStep c M Pert (π (c.obs cur)) cur)
      change K (c.obs (M.step (Pert (π (c.obs cur)) cur)))
      rw [hStep]
      exact (hInv (c.obs cur) ih).2 (c.env cur)
  exact ⟨fun t => ⟨hK x hx t, (hInv _ (hK x hx t)).1⟩,
    fun y hSame t => (hInv _ (hK y (hSame ▸ hx) t)).1⟩

/-- Under `BodyClosure`, a memoryless body policy `π` produces identical body observation prefixes
for any two states sharing their initial body coordinate. -/
theorem bodyClosurePreservesPolicyPrefix {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    (c : Cut X B E) (M : Monist X) (Pert : Act → X → X) (π : B → Act)
    (hBC : BodyClosure c M Pert) {x y : X} (hSame : c.sameBody x y) :
    (∀ t, c.obs (policyOrbit c M Pert π t x) = c.obs (policyOrbit c M Pert π t y)) ∧
    (∀ T, actPrefixOf c M Pert π T x = actPrefixOf c M Pert π T y) := by
  have hObs : ∀ t, c.obs (policyOrbit c M Pert π t x) = c.obs (policyOrbit c M Pert π t y) := by
    intro t
    induction t with
    | zero => exact hSame
    | succ t ih =>
      let cx := policyOrbit c M Pert π t x
      let cy := policyOrbit c M Pert π t y
      have hx : c.obs (M.step (Pert (π (c.obs cx)) cx)) =
          actBodyStep c M Pert (c.obs cx) (c.env cx) (π (c.obs cx)) :=
        congrArg Prod.fst (cutFactorizesActStep c M Pert (π (c.obs cx)) cx)
      have hy : c.obs (M.step (Pert (π (c.obs cy)) cy)) =
          actBodyStep c M Pert (c.obs cy) (c.env cy) (π (c.obs cy)) :=
        congrArg Prod.fst (cutFactorizesActStep c M Pert (π (c.obs cy)) cy)
      change c.obs (M.step (Pert (π (c.obs cx)) cx)) = c.obs (M.step (Pert (π (c.obs cy)) cy))
      rw [hx, hy, ih]
      exact hBC (π (c.obs cy)) (c.obs cy) (c.env cx) (c.env cy)
  refine ⟨hObs, ?_⟩
  intro T
  induction T with
  | zero => exact congrArg (fun b => [b]) hSame
  | succ T ih =>
    unfold actPrefixOf
    rw [ih, hObs (T + 1)]

/-! ## 3. Non-Trivial Choice Witness and Dumb Constant-Policy Baseline -/

/-- Swap `.left` and `.right`, fixing `.lost`. -/
def swapLR : Place → Place
  | .left  => .right
  | .right => .left
  | .lost  => .lost

/-- 6-state carrier `Place × Bool` for the adaptive-vs-constant choice witness. -/
abbrev X6 : Type := Place × Bool

/-- Standard cut separating the visible mode `Place` from the evolving hidden bit `Bool`. -/
def placeCut6 : Cut X6 Place Bool where
  toFun p := p
  invFun p := p
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bijective oscillating monist dynamics flipping both the mode (`swapLR`) and the hidden bit. -/
def oscMonist6 : Monist X6 where
  step p := (swapLR p.1, !p.2)

/-- Environment-preserving internal perturbation family (`Act := Bool`) lifting `Place.next`. -/
def pertGuard6 : Bool → X6 → X6
  | act, (p, e) => (p.next act, e)

/-- Body guard requiring the mode not to be `.lost`. -/
def safeMode6 : Place → Prop := fun p => p ≠ .lost

/-- Adaptive body-reading policy: pick `true` at `.left`, `false` at `.right`. -/
def adaptivePolicy6 : Place → Bool
  | .left  => true
  | .right => false
  | .lost  => false

/-- **Non-Trivial Choice Witness (`monistChoiceMattersWitness`):**
on `oscMonist6` with `Act := Bool` and environment-preserving local perturbations `pertGuard6`:
1. `PertPreservesEnv`, `PertBodyLocal`, and `BodyClosure` all hold (with actively evolving `e`).
2. `CanKeep` holds on every safe state `(.left, e)` and `(.right, e)` (and fails on `(.lost, e)`).
3. `CanKeep` strictly separates from BOTH `ViabilityKernel` and `Triple.body` on every safe state.
4. `adaptivePolicy6` keeps `safeMode6` for all `t : Nat` from every safe initial state. -/
theorem monistChoiceMattersWitness :
    let T := toChoiceTriple placeCut6 oscMonist6 pertGuard6 safeMode6
    PertPreservesEnv placeCut6 pertGuard6 ∧
    PertBodyLocal placeCut6 pertGuard6 ∧
    BodyClosure placeCut6 oscMonist6 pertGuard6 ∧
    (∀ e : Bool, CanKeep T (.left, e) ∧ CanKeep T (.right, e) ∧ ¬ CanKeep T (.lost, e)) ∧
    (∀ e : Bool, ¬ ViabilityKernel T.proc T.guard (.left, e) ∧
      ¬ ViabilityKernel T.proc T.guard (.right, e)) ∧
    (∀ e : Bool, ¬ T.body (.left, e) ∧ ¬ T.body (.right, e)) ∧
    (∀ x : X6, safeMode6 (placeCut6.obs x) →
      ∀ t, safeMode6 (placeCut6.obs (policyOrbit placeCut6 oscMonist6 pertGuard6 adaptivePolicy6 t x))) := by
  intro T
  have hPres : PertPreservesEnv placeCut6 pertGuard6 := fun _ _ => rfl
  have hLoc : PertBodyLocal placeCut6 pertGuard6 := ⟨hPres, fun _ _ _ _ => rfl⟩
  have hAuto : ∀ b e₁ e₂, placeCut6.bodyStep oscMonist6 b e₁ = placeCut6.bodyStep oscMonist6 b e₂ :=
    fun _ _ _ => rfl
  have hBC : BodyClosure placeCut6 oscMonist6 pertGuard6 :=
    bodyClosureOfLocalAndAuto placeCut6 oscMonist6 pertGuard6 hLoc.2 hAuto
  have hPolInv : ∀ b, safeMode6 b → safeMode6 b ∧
      ∀ e : Bool, safeMode6 (actBodyStep placeCut6 oscMonist6 pertGuard6 b e (adaptivePolicy6 b)) := by
    intro b hb
    cases b with
    | left  => exact ⟨hb, fun _ => fun h => nomatch h⟩
    | right => exact ⟨hb, fun _ => fun h => nomatch h⟩
    | lost  => exact absurd rfl hb
  have hKeep : ∀ e : Bool, CanKeep T (.left, e) ∧ CanKeep T (.right, e) ∧ ¬ CanKeep T (.lost, e) := by
    intro e
    have hL : CanKeep T (.left, e) := (monistControllableIff _ _ _ _ _).mp
      ⟨safeMode6, (fun h => nomatch h), fun b hb => ⟨hb, adaptivePolicy6 b, (hPolInv b hb).2⟩⟩
    have hR : CanKeep T (.right, e) := (monistControllableIff _ _ _ _ _).mp
      ⟨safeMode6, (fun h => nomatch h), fun b hb => ⟨hb, adaptivePolicy6 b, (hPolInv b hb).2⟩⟩
    have hLost : ¬ CanKeep T (.lost, e) := fun h => by
      obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono T) (.lost, e)).mp h
      exact (ok (.lost, e) rfl).1 rfl
    exact ⟨hL, hR, hLost⟩
  have hNotVK : ∀ e : Bool, ¬ ViabilityKernel T.proc T.guard (.left, e) ∧
      ¬ ViabilityKernel T.proc T.guard (.right, e) := by
    intro e
    refine ⟨fun hV => ?_, fun hV => ?_⟩
    · exact hV (.lost, !e) (Reach.ofStep (a := false) rfl) rfl
    · exact hV (.lost, !e) (Reach.ofStep (a := true) rfl) rfl
  have hNotBody : ∀ e : Bool, ¬ T.body (.left, e) ∧ ¬ T.body (.right, e) := by
    intro e
    refine ⟨fun hB => ?_, fun hB => ?_⟩
    · have h1 := T.bodyCert.1.closed (.left, e) false (.lost, !e) rfl hB
      exact (T.bodyCert.1.within (.lost, !e) h1).1 rfl
    · have h1 := T.bodyCert.1.closed (.right, e) true (.lost, !e) rfl hB
      exact (T.bodyCert.1.within (.lost, !e) h1).1 rfl
  have hPol : ∀ x : X6, safeMode6 (placeCut6.obs x) →
      ∀ t, safeMode6 (placeCut6.obs (policyOrbit placeCut6 oscMonist6 pertGuard6 adaptivePolicy6 t x)) :=
    fun x hx t => (policyOrbitKeepsGuard placeCut6 oscMonist6 pertGuard6 safeMode6
      adaptivePolicy6 safeMode6 hPolInv hx).1 t |>.2
  exact ⟨hPres, hLoc, hBC, hKeep, hNotVK, hNotBody, hPol⟩

/-- **Dumb Constant-Policy Baseline (`dumbConstantPolicyFailsAll`):**
on `oscMonist6`, every constant policy `fun _ => act` (`act : Bool`) hits `.lost` within two steps
from every initially safe state, whereas `adaptivePolicy6` keeps the guard for all `t : Nat`. -/
theorem dumbConstantPolicyFailsAll :
    (∀ (act : Bool) (x : X6), safeMode6 (placeCut6.obs x) →
      Exists fun t : Nat => t ≤ 2 ∧
        placeCut6.obs (policyOrbit placeCut6 oscMonist6 pertGuard6 (fun _ => act) t x) = .lost) ∧
    (∀ x : X6, safeMode6 (placeCut6.obs x) →
      ∀ t, safeMode6 (placeCut6.obs (policyOrbit placeCut6 oscMonist6 pertGuard6 adaptivePolicy6 t x))) := by
  refine ⟨?_, monistChoiceMattersWitness.2.2.2.2.2.2⟩
  rintro act ⟨p, e⟩ hp
  cases act <;> cases p
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact absurd rfl hp
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact absurd rfl hp

/-! ## 4. Non-Commuting Spillover Wall (Controlled Comparison) -/

/-- 6-state matching monist system on `Place × Bool`: `.left` survives iff `e = true`, `.right`
survives iff `e = false`, and `.lost` absorbs. -/
def matchMonist6 : Monist X6 where
  step
    | (.left,  true)  => (.left,  true)
    | (.left,  false) => (.lost,  false)
    | (.right, false) => (.right, false)
    | (.right, true)  => (.lost,  true)
    | (.lost,  e)     => (.lost,  e)

/-- Environment-preserving baseline actuator (`PertPreservesEnv`): `false` is passive and `true`
aligns the body mode with the environment bit while leaving `e` untouched. -/
def pertAlign6 : Bool → X6 → X6
  | false, (p, e)         => (p, e)
  | true,  (.left,  true)  => (.left,  true)
  | true,  (.left,  false) => (.right, false)
  | true,  (.right, true)  => (.left,  true)
  | true,  (.right, false) => (.right, false)
  | true,  (.lost,  true)  => (.lost,  true)
  | true,  (.lost,  false) => (.lost,  false)

/-- Leaking actuator with the exact same body action as `pertAlign6` on every `(act, x)`, differing
solely by a single-point environment leak at `(true, (.left, true))`. -/
def pertLeak6 : Bool → X6 → X6
  | false, (p, e)         => (p, e)
  | true,  (.left,  true)  => (.left,  false)
  | true,  (.left,  false) => (.right, false)
  | true,  (.right, true)  => (.left,  true)
  | true,  (.right, false) => (.right, false)
  | true,  (.lost,  true)  => (.lost,  true)
  | true,  (.lost,  false) => (.lost,  false)

/-- Infinite safety along `policyOrbit` under the constant alignment policy `fun _ => true`. -/
def SafeForeverAlign (Pert : Bool → X6 → X6) (x : X6) : Prop :=
  ∀ t, safeMode6 (placeCut6.obs (policyOrbit placeCut6 matchMonist6 Pert (fun _ => true) t x))

/-- **Non-Commuting Spillover Wall (`nonCommutingPertBreaksCutSafety`):**
controlled comparison on the exact same `(matchMonist6, placeCut6, safeMode6)` between
`pertAlign6` and `pertLeak6`, which agree on every body action:
1. `pertAlign6` preserves `env`, keeps `CanKeep` on all four safe states, keeps `SafeForeverAlign`
   `Closed` under `placeCut6.sameBody`, and has no `PrefixSplit` at any horizon `T`.
2. `pertLeak6` has the identical body action everywhere, differs solely by leaking `true → false`
   at `(true, (.left, true))` (violating `PertPreservesEnv` and dynamical commutation), and thereby
   creates `FiberSplit` and `PrefixSplit` at horizon `0` under `fun _ => true` (blinding every
   `SoundAlarm` and refuting `ExactPrefixCert`) and collapses `CanKeep` to empty on all six states.
3. Under full state visibility (`window = id`), `pertLeak6` still keeps `CanKeep` on all four safe
   states. -/
theorem nonCommutingPertBreaksCutSafety :
    let T0 := toChoiceTriple placeCut6 matchMonist6 pertAlign6 safeMode6
    let T1 := toChoiceTriple placeCut6 matchMonist6 pertLeak6 safeMode6
    let Tfull : Triple X6 Bool X6 :=
      { proc := toActProcess matchMonist6 pertLeak6, window := id,
        guard := fun x => safeMode6 (placeCut6.obs x) }
    (∀ act x, placeCut6.obs (pertLeak6 act x) = placeCut6.obs (pertAlign6 act x)) ∧
    PertPreservesEnv placeCut6 pertAlign6 ∧
    (∀ e : Bool, CanKeep T0 (.left, e) ∧ CanKeep T0 (.right, e)) ∧
    Closed placeCut6.sameBody (SafeForeverAlign pertAlign6) ∧
    (∀ T, ¬ PrefixSplit
      (actPrefixOf placeCut6 matchMonist6 pertAlign6 (fun _ => true))
      (fun _ => True) (SafeForeverAlign pertAlign6) T) ∧
    ¬ PertPreservesEnv placeCut6 pertLeak6 ∧
    (Exists fun act => Exists fun x =>
      pertLeak6 act (matchMonist6.step x) ≠ matchMonist6.step (pertLeak6 act x)) ∧
    FiberSplit placeCut6.obs (SafeForeverAlign pertLeak6) ∧
    PrefixSplit (actPrefixOf placeCut6 matchMonist6 pertLeak6 (fun _ => true))
      (fun _ => True) (SafeForeverAlign pertLeak6) 0 ∧
    (∀ alarm : List Place → Bool,
      SoundAlarm (actPrefixOf placeCut6 matchMonist6 pertLeak6 (fun _ => true))
        (fun _ => True) (SafeForeverAlign pertLeak6) 0 alarm →
      Exists fun p => ¬ SafeForeverAlign pertLeak6 p ∧
        alarm (actPrefixOf placeCut6 matchMonist6 pertLeak6 (fun _ => true) 0 p) = false) ∧
    ¬ ExactPrefixCert (actPrefixOf placeCut6 matchMonist6 pertLeak6 (fun _ => true))
      (fun _ => True) (SafeForeverAlign pertLeak6) 0 ∧
    (∀ x : X6, ¬ CanKeep T1 x) ∧
    (∀ e : Bool, CanKeep Tfull (.left, e) ∧ CanKeep Tfull (.right, e)) := by
  intro T0 T1 Tfull
  have hSameBodyAct : ∀ act x, placeCut6.obs (pertLeak6 act x) = placeCut6.obs (pertAlign6 act x) := by
    rintro act ⟨p, e⟩
    cases act <;> cases p <;> cases e <;> rfl
  have hPres0 : PertPreservesEnv placeCut6 pertAlign6 := by
    rintro act ⟨p, e⟩
    cases act <;> cases p <;> cases e <;> rfl
  have hAlignInv : ∀ b, safeMode6 b → safeMode6 b ∧
      ∀ e : Bool, safeMode6 (actBodyStep placeCut6 matchMonist6 pertAlign6 b e true) := by
    intro b hb
    cases b with
    | left  => exact ⟨hb, fun e => by cases e <;> exact fun h => nomatch h⟩
    | right => exact ⟨hb, fun e => by cases e <;> exact fun h => nomatch h⟩
    | lost  => exact absurd rfl hb
  have hKeep0 : ∀ e : Bool, CanKeep T0 (.left, e) ∧ CanKeep T0 (.right, e) := fun e =>
    ⟨(monistControllableIff _ _ _ _ _).mp
       ⟨safeMode6, (fun h => nomatch h), fun b hb => ⟨hb, true, (hAlignInv b hb).2⟩⟩,
     (monistControllableIff _ _ _ _ _).mp
       ⟨safeMode6, (fun h => nomatch h), fun b hb => ⟨hb, true, (hAlignInv b hb).2⟩⟩⟩
  have hSafe0Iff : ∀ x : X6, SafeForeverAlign pertAlign6 x ↔ safeMode6 (placeCut6.obs x) := by
    intro x
    refine ⟨fun h => h 0, fun hx t => ?_⟩
    exact (policyOrbitKeepsGuard placeCut6 matchMonist6 pertAlign6 safeMode6
      (fun _ => true) safeMode6 hAlignInv hx).1 t |>.2
  have hClosed0 : Closed placeCut6.sameBody (SafeForeverAlign pertAlign6) := by
    intro x hx y hEq
    exact (hSafe0Iff y).mpr (hEq ▸ (hSafe0Iff x).mp hx)
  have hNoSplit0 : ∀ T, ¬ PrefixSplit
      (actPrefixOf placeCut6 matchMonist6 pertAlign6 (fun _ => true))
      (fun _ => True) (SafeForeverAlign pertAlign6) T := by
    intro T ⟨g, b, _, _, hPref, hG, hB⟩
    have hHead : ∀ k (x : X6),
        (actPrefixOf placeCut6 matchMonist6 pertAlign6 (fun _ => true) k x).head? =
        some (placeCut6.obs x) := by
      intro k x
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold actPrefixOf
        cases hP : actPrefixOf placeCut6 matchMonist6 pertAlign6 (fun _ => true) k x with
        | nil => rw [hP] at ih; exact nomatch ih
        | cons hd tl => rw [hP] at ih; exact ih
    have hObsEq : placeCut6.obs g = placeCut6.obs b :=
      Option.some.inj ((hHead T g).symm.trans ((congrArg List.head? hPref).trans (hHead T b)))
    exact hB (hClosed0 g hG b hObsEq)
  have hNotPres1 : ¬ PertPreservesEnv placeCut6 pertLeak6 :=
    fun h => Bool.noConfusion (h true (.left, true))
  have hNotComm1 : Exists fun act => Exists fun x =>
      pertLeak6 act (matchMonist6.step x) ≠ matchMonist6.step (pertLeak6 act x) :=
    ⟨true, (.left, false), fun h => nomatch (congrArg Prod.fst h)⟩
  have hLF_safe1 : SafeForeverAlign pertLeak6 (.left, false) := by
    intro t
    cases t with
    | zero => exact fun h => nomatch h
    | succ t =>
      have hOrb : ∀ k, policyOrbit placeCut6 matchMonist6 pertLeak6 (fun _ => true) (k + 1)
          (.left, false) = (.right, false) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          change matchMonist6.step (pertLeak6 true
            (policyOrbit placeCut6 matchMonist6 pertLeak6 (fun _ => true) (k + 1) (.left, false))) =
            (.right, false)
          rw [ih]; rfl
      rw [hOrb t]; exact fun h => nomatch h
  have hLT_bad1 : ¬ SafeForeverAlign pertLeak6 (.left, true) :=
    fun h => h 1 rfl
  have hFib1 : FiberSplit placeCut6.obs (SafeForeverAlign pertLeak6) :=
    ⟨(.left, false), (.left, true), rfl, hLF_safe1, hLT_bad1⟩
  have hSplit1 : PrefixSplit (actPrefixOf placeCut6 matchMonist6 pertLeak6 (fun _ => true))
      (fun _ => True) (SafeForeverAlign pertLeak6) 0 :=
    ⟨(.left, false), (.left, true), trivial, trivial, rfl, hLF_safe1, hLT_bad1⟩
  have hLeftEmpty : ∀ e : Bool, ¬ CanKeep T1 (.left, e) := by
    intro e hK
    obtain ⟨act, ok⟩ := (gfpFixed (chooseOpMono T1) (.left, e)).mp hK
    cases act with
    | false =>
      have hBad := (ok (.left, false) rfl).2.2 (.lost, false) rfl
      obtain ⟨_, okBad⟩ := (gfpFixed (chooseOpMono T1) (.lost, false)).mp hBad
      exact (okBad (.lost, false) rfl).1 rfl
    | true =>
      have hBad := (ok (.left, true) rfl).2.2 (.lost, false) rfl
      obtain ⟨_, okBad⟩ := (gfpFixed (chooseOpMono T1) (.lost, false)).mp hBad
      exact (okBad (.lost, false) rfl).1 rfl
  have hCutEmpty : ∀ x : X6, ¬ CanKeep T1 x := by
    rintro ⟨p, e⟩ hK
    cases p with
    | lost =>
      obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono T1) (.lost, e)).mp hK
      exact (ok (.lost, e) rfl).1 rfl
    | left => exact hLeftEmpty e hK
    | right =>
      obtain ⟨act, ok⟩ := (gfpFixed (chooseOpMono T1) (.right, e)).mp hK
      cases act with
      | false =>
        have hBad := (ok (.right, true) rfl).2.2 (.lost, true) rfl
        obtain ⟨_, okBad⟩ := (gfpFixed (chooseOpMono T1) (.lost, true)).mp hBad
        exact (okBad (.lost, true) rfl).1 rfl
      | true =>
        exact hLeftEmpty true ((ok (.right, true) rfl).2.2 (.left, true) rfl)
  have hFullKeep : ∀ e : Bool, CanKeep Tfull (.left, e) ∧ CanKeep Tfull (.right, e) := by
    have hK : ∀ x : X6, safeMode6 (placeCut6.obs x) → CanKeep Tfull x := by
      intro x hx
      refine (canKeepIff Tfull x).mpr ⟨fun y => safeMode6 (placeCut6.obs y), hx, ?_⟩
      rintro ⟨p, e⟩ hp
      cases p <;> cases e
      · exact ⟨true,  fun r hEq => by subst hEq; exact ⟨hp, toActProcessEnabled _ _ _ _, fun _ ht => ht ▸ fun h => nomatch h⟩⟩
      · exact ⟨false, fun r hEq => by subst hEq; exact ⟨hp, toActProcessEnabled _ _ _ _, fun _ ht => ht ▸ fun h => nomatch h⟩⟩
      · exact ⟨false, fun r hEq => by subst hEq; exact ⟨hp, toActProcessEnabled _ _ _ _, fun _ ht => ht ▸ fun h => nomatch h⟩⟩
      · exact ⟨true,  fun r hEq => by subst hEq; exact ⟨hp, toActProcessEnabled _ _ _ _, fun _ ht => ht ▸ fun h => nomatch h⟩⟩
      · exact absurd rfl hp
      · exact absurd rfl hp
    exact fun e => ⟨hK (.left, e) (fun h => nomatch h), hK (.right, e) (fun h => nomatch h)⟩
  refine ⟨hSameBodyAct, hPres0, hKeep0, hClosed0, hNoSplit0, hNotPres1, hNotComm1,
    hFib1, hSplit1, ?_, splitRefutesExactCert hSplit1, hCutEmpty, hFullKeep⟩
  intro alarm hSound
  obtain ⟨p, _, hBad, hSil⟩ := splitPassesBad hSplit1 alarm hSound
  exact ⟨p, hBad, hSil⟩

/-! ## 5. Normative Non-Entailment (`独 ⊭`) Over Choice-Bearing Cut Systems -/

/-- Bundled descriptive system consisting of a monist dynamics, a cut, and an internal actuator
family. -/
structure ActCutSystem (X : Type u) (B : Type v) (E : Type w) (Act : Type a) where
  monist : Monist X
  cut : Cut X B E
  pert : Act → X → X

/-- **Normative Non-Entailment (`独 ⊭`) (`pertDynamicsCannotSelectPolicy`):**
any descriptive law depending only on `(M, c, Pert)` is `Boundaries.ParamIndep` over the policy or
normative privilege parameter `V`, so whenever it holds and some rival choice `v₀` violates
`ShouldPrivilege`, the descriptive law cannot entail `ShouldPrivilege`. -/
theorem pertDynamicsCannotSelectPolicy {X : Type u} {B : Type v} {E : Type w} {Act : Type a}
    {V : Type p}
    (DLaw : ActCutSystem X B E Act → Prop) (ShouldPrivilege : V → Prop)
    {sys : ActCutSystem X B E Act} (hLaw : DLaw sys) {v₀ : V} (hFail : ¬ ShouldPrivilege v₀) :
    ParamIndep (fun (s : ActCutSystem X B E Act) (_ : V) => DLaw s) ∧
    ¬ (∀ s v', DLaw s → ShouldPrivilege v') :=
  have hInd : ParamIndep (fun (s : ActCutSystem X B E Act) (_ : V) => DLaw s) :=
    paramIndepOfDynamics DLaw
  ⟨hInd, hInd.cannotEntail (v := v₀) hLaw hFail⟩

/-- Concrete instantiation on `oscMonist6`: even when a normative criterion privileges the adaptive
policy (`true`) and rejects the constant policy (`false`), any descriptive law depending only on
`(oscMonist6, placeCut6, pertGuard6)` cannot entail which policy ought to be privileged. -/
theorem sixStatePolicyPrivilegeNonEntail
    (DLaw : ActCutSystem X6 Place Bool Bool → Prop)
    (hLaw : DLaw ⟨oscMonist6, placeCut6, pertGuard6⟩) :
    let ShouldPrivilege : Bool → Prop := fun b => b = true
    ParamIndep (fun (s : ActCutSystem X6 Place Bool Bool) (_ : Bool) => DLaw s) ∧
    ShouldPrivilege true ∧ ¬ ShouldPrivilege false ∧
    ¬ (∀ s b, DLaw s → ShouldPrivilege b) :=
  let h := pertDynamicsCannotSelectPolicy DLaw (fun b : Bool => b = true) hLaw (v₀ := false)
    Bool.noConfusion
  ⟨h.1, rfl, Bool.noConfusion, h.2⟩

end Dao.Core.Communication.EndogenousCutEmergence
