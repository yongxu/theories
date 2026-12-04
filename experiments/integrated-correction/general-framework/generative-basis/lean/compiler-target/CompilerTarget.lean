import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched
import Becoming.Kernel.Diagonal
import Becoming.Kernel.FiniteCounting
import Becoming.PremiseRecognition
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import OpenOntology.Core
import DaoliNativeKernel

/-!
# Daoli Compiler Target Facade (`CompilerTarget.lean`)

Frozen, strictly **`0`-axiom** (`[]`, `Init`-only) public facade for Target A and Target B,
sitting cleanly above `Becoming.Kernel.*`, `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`,
`OpenOntology.Core`, and `DaoliNativeKernel`.

- Zero `Lean.*`, zero `Mathlib.*`, zero `OperationalSpace.*`, zero `SeeingTheWay.*`, zero `DaoliDSL`.
- Zero `#eval`, `#guard_msgs`, `run_cmd`, `initialize`, `builtin_initialize`, `sorry`, `axiom`,
  `unsafe`, `implemented_by`.
- Zero Stratum-3 glyphs (`生`, `计`, `愿`) in any authored declaration or notation name.
- Every theorem in `Daoli.Target` has a 1:1 exact ASCII mirror in `Daoli.EN.Target`.

What is not proved: empirical premise recognition on real-world or finite logs (`PremiseRecognition`,
Rule 2 correspondence is not checked), unbounded non-finite refutation beyond Target B bounds,
normative Stratum-3 commitments (`ParamIndep` / `not_entails` blocks derivation), and Mathlib
periphery theorems outside `CompilerTarget.Periphery`.
-/

namespace Daoli.Target

open Generative
open _root_.Becoming.Kernel.Modal
open _root_.Becoming.Kernel.DissipativeOpen

universe u v w z v₂ w₂ z₂

/-! ## 1. Canonical Disambiguated Primitives (`abbrev` = `rfl`) -/

abbrev agree {S : Type u} (R : S → S → Prop) : S → S → Prop := R
abbrev «际» (S : Type u) : Type u := S → S → Prop
abbrev «同» {U : Type u} (R : U → U → Prop) (u₁ u₂ : U) : Prop := R u₁ u₂
abbrev «界同» := @_root_.Becoming.Kernel.Modal.ContextEq.{u, v}
abbrev «拟确» := @_root_.Becoming.Kernel.Modal.ExactSummary.{u, v, w}
abbrev «承» := @_root_.Becoming.Kernel.Modal.Box.{u}
abbrev «闭» := @_root_.Becoming.Kernel.Modal.Closed.{u}
abbrev «核» := @_root_.Becoming.Kernel.Modal.Gfp.{u}
abbrev «守步» := @_root_.Becoming.Kernel.Modal.guardBoxOp.{u}
abbrev «独» := @_root_.Becoming.Kernel.Modal.ParamIndep.{u, v}
abbrev «返» := @ConstructiveSynthesis.ReflectiveCapture.OpenFuture.{u, v}
abbrev «几» := @Daoli.Native.«几»
abbrev «解锁» := @Daoli.Native.«解锁»
abbrev «可撤» := @Daoli.Native.«可撤».{u, v, w, z}

/-! ## 2. Canonical Disambiguated Notations (`open scoped Daoli.Target`) -/

scoped notation:max "同[" R "]" => Daoli.Target.agree R
scoped notation:max "界同[" L "]" => _root_.Becoming.Kernel.Modal.ContextEq L
scoped notation:max "拟确[" L ", " q "]" => _root_.Becoming.Kernel.Modal.ExactSummary L q
scoped notation:max "□[" R "]" => _root_.Becoming.Kernel.Modal.Box R
scoped notation:max "闭[" R "]" => _root_.Becoming.Kernel.Modal.Closed R
scoped notation:max "核[" F "]" => _root_.Becoming.Kernel.Modal.Gfp F
scoped notation:max "零[" M "]" => _root_.Becoming.Kernel.DissipativeOpen.OrderedScale.zero M
scoped notation:65 a:65 " +[" M "] " b:66 => _root_.Becoming.Kernel.DissipativeOpen.OrderedScale.add M a b
scoped notation:50 a:51 " ≤[" M "] " b:51 => _root_.Becoming.Kernel.DissipativeOpen.OrderedScale.le M a b

declare_syntax_cat daoliPreList
syntax term : daoliPreList
syntax "(" ident " : " term ")" : daoliPreList
syntax term ";" daoliPreList : daoliPreList
syntax "(" ident " : " term ")" ";" daoliPreList : daoliPreList

scoped syntax:10 "前[" "]" " ⊩ " term:10 : term
scoped syntax:10 "前[" daoliPreList "]" " ⊩ " term:10 : term

scoped macro_rules
  | `(前[] ⊩ $c) => `($c)
  | `(前[($h:ident : $p:term)] ⊩ $c) => `(∀ ($h : $p), $c)
  | `(前[($h:ident : $p:term); $ps:daoliPreList] ⊩ $c) =>
      `(∀ ($h : $p), 前[$ps] ⊩ $c)
  | `(前[$p:term] ⊩ $c) => `($p → $c)
  | `(前[$p:term; $ps:daoliPreList] ⊩ $c) => `($p → (前[$ps] ⊩ $c))

/-! ## 3. First-Class Morphisms (`映[obs / 撤 / 模]`) -/

abbrev ObsMap := _root_.Becoming.AdmissibleMap.{u, v}

-- Disable generated constructor injectivity lemmas (`injEq` on `Prop` fields pulls `propext`).
set_option genInjectivity false in
structure HandoffMap {S : Type u} {A : Type v} {C : Type w} {B : Type z}
    (P : Process S A) (Q : Process C B) (s₀ : S) (c₀ : C) where
  proj : C → S
  revocable : Daoli.Native.«可撤» P Q proj s₀ c₀

def admissibleHandoffProj {O₁ : OpenOntology.OntologyStage.{u}}
    {O₂ : OpenOntology.OntologyStage.{v}} {s₀ : O₁.State} {c₀ : O₂.State}
    {switchDraw : Nat} (H : OpenOntology.AdmissibleHandoff O₁ O₂ s₀ c₀ switchDraw)
    (hr : Daoli.Native.«可撤» O₁.proc O₂.proc H.pullback.projState s₀ c₀) :
    HandoffMap O₁.proc O₂.proc s₀ c₀ :=
  ⟨H.pullback.projState, hr⟩

theorem admissibleHandoffProj_preserves {O₁ : OpenOntology.OntologyStage.{u}}
    {O₂ : OpenOntology.OntologyStage.{v}} {s₀ : O₁.State} {c₀ : O₂.State}
    {switchDraw : Nat} (H : OpenOntology.AdmissibleHandoff O₁ O₂ s₀ c₀ switchDraw)
    (hr : Daoli.Native.«可撤» O₁.proc O₂.proc H.pullback.projState s₀ c₀) :
    (admissibleHandoffProj H hr).proj c₀ = s₀ ∧
      O₁.floor s₀ + switchDraw ≤ O₁.reserve s₀ ∧
      switchDraw + O₂.reserve c₀ ≤ O₁.reserve s₀ :=
  ⟨H.proj_source, H.afford_switch, H.reserve_after_switch⟩

abbrev SimMap := @_root_.Becoming.Kernel.Enriched.VSimulation.{u, v, w, z, v₂}

scoped syntax:max atomic("映[obs]" notFollowedBy(ident " :")) term:arg : term
scoped syntax:max atomic("映[撤]" notFollowedBy(ident " :")) term:arg : term
scoped syntax:max atomic("映[模]" notFollowedBy(ident " :")) term:arg : term

scoped macro_rules
  | `(映[obs] $f) => `(_root_.Becoming.Kernel.Modal.AdmissibleMap.mk $f)
  | `(映[撤] $m) => `(($m : Daoli.Target.HandoffMap _ _ _ _))
  | `(映[模] $m) => `(($m : Daoli.Target.SimMap _ _ _))

/-! ## 4. Polymorphic Coupling (`coupledPairScale`) & Core Theorems (`0` Axioms) -/

/-- Polymorphic two-component dissipative coupling preserving `(Y₁ × Y₂)` outputs. -/
def coupledPairScale {V : Type u} (M : OrderedScale V) (hI : Interchange M)
    {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative V M X₂ U₂ Y₂) :
    DiscreteDissipative V M (X₁ × X₂) (U₁ × U₂) (Y₁ × Y₂) where
  step p a p' := D₁.step p.1 a.1 p'.1 ∧ D₂.step p.2 a.2 p'.2
  out p a := (D₁.out p.1 a.1, D₂.out p.2 a.2)
  storage p := D₁.storage p.1 +[M] D₂.storage p.2
  inRate a y := D₁.inRate a.1 y.1 +[M] D₂.inRate a.2 y.2
  outRate a y := D₁.outRate a.1 y.1 +[M] D₂.outRate a.2 y.2
  dissipative p a p' hs := by
    simpa only [pairNetwork, OrderedScale.sum, M.add_zero] using
      (pairNetwork D₁ D₂).pooled_le hI (x := p) (x' := p') (u := a) hs

/-- Polymorphic cyclic pair neutrality and `Gfp` invariance over arbitrary `OrderedScale`. -/
theorem «偶环中和守核_泛» {V : Type u} (M : OrderedScale V)
    (hI : Interchange M) (hRC : RightCancellative M)
    {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative V M X₂ U₂ Y₂)
    (R : V) (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop)
    (hCyclicNeutral : ∀ x₁ x₂ a₁ a₂, Allowed (x₁, x₂) (a₁, a₂) →
      D₁.inRate a₁ (D₁.out x₁ a₁) +[M] D₂.inRate a₂ (D₂.out x₂ a₂) ≤[M]
      D₁.outRate a₁ (D₁.out x₁ a₁) +[M] D₂.outRate a₂ (D₂.out x₂ a₂)) :
    let D₁₂_sys := coupledPairScale M hI D₁ D₂
    let D₁₂ := D₁₂_sys.toProcess Allowed
    let G := D₁₂_sys.sublevel R
    闭[procStepRel D₁₂] G ∧
      (∀ x₁ x₂, G (x₁, x₂) → 核[guardBoxOp (procStepRel D₁₂) G] (x₁, x₂)) ∧
      (∀ x₁ x₂ x₁' x₂' us, G (x₁, x₂) →
        Trace D₁₂ (x₁, x₂) us (x₁', x₂') → G (x₁', x₂')) := by
  let D := coupledPairScale M hI D₁ D₂
  have hn : ∀ p a, Allowed p a →
      D.inRate a (D.out p a) ≤[M] D.outRate a (D.out p a) :=
    fun p a => hCyclicNeutral p.1 p.2 a.1 a.2
  have viable (p : X₁ × X₂) (hp : D.sublevel R p) :=
    neutral_pair_gfp_viability D R hRC hn (guard := D.sublevel R) (fun _ h => h) hp
  exact ⟨neutral_pair_invariant D R hRC hn,
    fun x y h => (viable (x, y) h).1,
    fun x y x' y' us h tr => (viable (x, y) h).2 (x', y') ⟨us, tr⟩⟩

theorem «偶环中和守核» : type_of% (@cyclic_pair_dissipative_invariant.{v,w,z,v₂,w₂,z₂}) :=
  @cyclic_pair_dissipative_invariant.{v,w,z,v₂,w₂,z₂}

theorem «同盲不可两全» : type_of% (@Daoli.Native.«同盲不可两全».{u}) :=
  @Daoli.Native.«同盲不可两全».{u}

theorem «察转早于三限» : type_of% (@Daoli.Native.«察转早于三限») :=
  @Daoli.Native.«察转早于三限»

theorem «独不推义» : type_of% (@ParamIndep.cannot_entail_dep.{u,v}) :=
  @ParamIndep.cannot_entail_dep.{u,v}

theorem «独不推义_定» : type_of% (@ParamIndep.cannot_entail.{u,v}) :=
  @ParamIndep.cannot_entail.{u,v}

theorem «窗验不证全» : type_of% (@Daoli.Native.«窗验不证全».{u}) :=
  @Daoli.Native.«窗验不证全».{u}

theorem «错局无全序» : type_of% (@Daoli.Native.«错局无全序».{u,v}) :=
  @Daoli.Native.«错局无全序».{u,v}

theorem «返大于守» : type_of% (@Daoli.Native.«返大于守») :=
  @Daoli.Native.«返大于守»

theorem «撤接保返» : type_of% (@Daoli.Native.«撤接保返».{u,v,w,z}) :=
  @Daoli.Native.«撤接保返».{u,v,w,z}

theorem «自指无全言» : type_of% (@Daoli.Native.«自指无全言».{u}) :=
  @Daoli.Native.«自指无全言».{u}

end Daoli.Target

/-! ## 5. 1:1 ASCII Mirror (`Daoli.EN.Target`) -/

namespace Daoli.EN.Target

universe u v w z v₂ w₂ z₂

abbrev agree := @Daoli.Target.agree.{u}
abbrev window_open := @Daoli.Target.«几»
abbrev escapes := @Daoli.Target.«解锁»
abbrev ObsMap := @Daoli.Target.ObsMap.{u, v}
abbrev HandoffMap := @Daoli.Target.HandoffMap.{u, v, w, z}
abbrev admissibleHandoffProj := @Daoli.Target.admissibleHandoffProj.{u, v}
abbrev SimMap := @Daoli.Target.SimMap.{u, v, w, z, v₂}
abbrev coupledPairScale := @Daoli.Target.coupledPairScale.{u, v, w, z, v₂, w₂, z₂}

abbrev admissibleHandoffProj_preserves := @Daoli.Target.admissibleHandoffProj_preserves.{u, v}
abbrev cyclic_pair_scale_invariant := @Daoli.Target.«偶环中和守核_泛».{u, v, w, z, v₂, w₂, z₂}
abbrev cyclic_pair_neutral_gfp := @Daoli.Target.«偶环中和守核».{v, w, z, v₂, w₂, z₂}
abbrev quotient_blindness_no_exact_cert := @Daoli.Target.«同盲不可两全».{u}
abbrev reflective_competing_clocks_iff := @Daoli.Target.«察转早于三限»
abbrev param_indep_cannot_entail_dep := @Daoli.Target.«独不推义».{u, v}
abbrev param_indep_cannot_entail := @Daoli.Target.«独不推义_定».{u, v}
abbrev finite_prefix_monitor_cannot_certify_eternal := @Daoli.Target.«窗验不证全».{u}
abbrev total_refutes_crossed_relations := @Daoli.Target.«错局无全序».{u, v}
abbrev open_future_strictly_stronger_than_safety := @Daoli.Target.«返大于守»
abbrev revocable_handoff_preserves_open_future := @Daoli.Target.«撤接保返».{u, v, w, z}
abbrev diagonal_unfolds_incomplete := @Daoli.Target.«自指无全言».{u}

end Daoli.EN.Target
