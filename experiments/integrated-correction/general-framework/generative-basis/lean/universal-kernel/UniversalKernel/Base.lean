import OperationalSpace.Base

/-!
# Universal Process Kernel — Base Interfaces (`UniversalKernel.Base`)

AI-written (Phase C2 + ECW1 Downward Inversion + Wave 1 Core Kernel II Inversion,
27–28 November 2026). Delegates Tier 0b substrate-independent operational interfaces
downward onto `OperationalSpace.Base` (Core Kernel II, sitting directly above `0`-axiom `L0`
`Becoming.Frame`, `Becoming.Viability`, and `Becoming.Significance`, with zero upward imports
into `SeamLoop`, `MasterSpine`, `ObservationalFidelity`, `AlignmentReals`, or
`QuantumOperatorLayer`):

* `detProcess` & `AdmissibleMap S T`: direct aliases to `OperationalSpace.Base` (`L0`
  `Becoming.detProcess`, `Becoming.AdmissibleMap`).
* `Distinguishability S`, `realOrderedScale` (definitionally identical to
  `OperationalSpace.realOrderedScale` while preserving direct field reduction for downstream
  `dsimp`/`unfold` callers), and `Distinguishability.toQuasiDist`: real-valued pseudometrics
  embedded into `0`-axiom `Becoming.Viability.QuasiDist`.
* `IsNonExpansiveDPI` / `IsContractiveMap`: aliases to `OperationalSpace.IsNonExpansiveDPI` /
  `OperationalSpace.IsContractiveMap`.
* `ContractiveTube S` & `ContractiveTube.toScaleTube`: aliases to `OperationalSpace.ContractiveTube`
  and `OperationalSpace.ContractiveTube.toScaleTube`.
* `MetaethicalFirewallWitness`: alias to `OperationalSpace.MetaethicalFirewallWitness`.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, or `native_decide`, and depend only on Lean's three standard axioms via Mathlib.
-/

namespace UniversalKernel

universe u v w

/-- Deterministic discrete transition process induced by a state endomap `step : S → S`
(`OperationalSpace.detProcess` / `L0` `Becoming.detProcess`). -/
abbrev detProcess {S : Type u} (step : S → S) : Generative.Process S Unit :=
  OperationalSpace.detProcess step

/-- Typed operational map `S → T` whose carrier types encode state admissibility
(`OperationalSpace.AdmissibleMap` / `L0` `Becoming.AdmissibleMap`). -/
abbrev AdmissibleMap (S : Type u) (T : Type v) :=
  OperationalSpace.AdmissibleMap S T

/-- Identity admissible map on any carrier `S`
(`OperationalSpace.AdmissibleMap.id` / `L0` `Becoming.AdmissibleMap.id`). -/
abbrev AdmissibleMap.id (S : Type u) : AdmissibleMap S S :=
  OperationalSpace.AdmissibleMap.id S

/-- Sequential composition of typed admissible maps `S → T → W`
(`OperationalSpace.AdmissibleMap.comp` / `L0` `Becoming.AdmissibleMap.comp`). -/
abbrev AdmissibleMap.comp {S : Type u} {T : Type v} {W : Type w}
    (g : AdmissibleMap T W) (f : AdmissibleMap S T) : AdmissibleMap S W :=
  OperationalSpace.AdmissibleMap.comp g f

/-- Real-valued distinguishability pseudometric on carrier states `S`
(`OperationalSpace.Distinguishability`). -/
abbrev Distinguishability (S : Type u) :=
  OperationalSpace.Distinguishability S

/-- Canonical `OrderedScale ℝ` embedding real-valued metrics into `0`-axiom `L0` (`Becoming.Viability`),
definitionally equal to `OperationalSpace.realOrderedScale` while keeping direct field projections
transparent to downstream `dsimp`/`unfold` callers. -/
noncomputable def realOrderedScale : Becoming.Viability.OrderedScale ℝ where
  zero := 0
  add := (· + ·)
  le := (· ≤ ·)
  le_refl := OperationalSpace.realOrderedScale.le_refl
  le_trans := OperationalSpace.realOrderedScale.le_trans
  zero_add := OperationalSpace.realOrderedScale.zero_add
  add_zero := OperationalSpace.realOrderedScale.add_zero
  add_le_add := OperationalSpace.realOrderedScale.add_le_add

/-- Definitional identity between `UniversalKernel.realOrderedScale` and
`OperationalSpace.realOrderedScale`. -/
theorem realOrderedScale_eq_operational :
    realOrderedScale = OperationalSpace.realOrderedScale :=
  rfl

/-- Every real `Distinguishability` pseudometric embeds as an `L0` `QuasiDist` over `realOrderedScale`
(`OperationalSpace.Distinguishability.toQuasiDist`). -/
noncomputable abbrev Distinguishability.toQuasiDist {S : Type u} (dS : Distinguishability S) :
    Becoming.Viability.QuasiDist realOrderedScale S :=
  OperationalSpace.Distinguishability.toQuasiDist dS

/-- Non-expansive Data Processing Inequality (`coeff ≤ 1`) across typed carriers `S → T`
(`OperationalSpace.IsNonExpansiveDPI`). -/
abbrev IsNonExpansiveDPI {S : Type u} {T : Type v}
    (dS : Distinguishability S) (dT : Distinguishability T)
    (f : AdmissibleMap S T) : Prop :=
  OperationalSpace.IsNonExpansiveDPI dS dT f

/-- Contractive distinguishability bound with explicit rate `α : ℝ`
(`OperationalSpace.IsContractiveMap`). -/
abbrev IsContractiveMap {S : Type u} {T : Type v}
    (dS : Distinguishability S) (dT : Distinguishability T)
    (α : ℝ) (f : AdmissibleMap S T) : Prop :=
  OperationalSpace.IsContractiveMap dS dT α f

/-- Real-valued contractive tube around reference map `ref : S → S` with guard `viable : S → Prop`
(`OperationalSpace.ContractiveTube`). -/
abbrev ContractiveTube (S : Type u) :=
  OperationalSpace.ContractiveTube S

/-- Every real `ContractiveTube` instantiates `0`-axiom `Becoming.Viability.ScaleTube` with linear
gain `α * r` (`OperationalSpace.ContractiveTube.toScaleTube`). -/
noncomputable abbrev ContractiveTube.toScaleTube {S : Type u} (T : ContractiveTube S) :
    Becoming.Viability.ScaleTube realOrderedScale S :=
  OperationalSpace.ContractiveTube.toScaleTube T

/-- Standalone witness pairing an inhabited descriptive law (`Law d`) with an explicit
admissible evaluation `adverseEval` falsifying `Becoming.Unrestricted`
(`OperationalSpace.MetaethicalFirewallWitness`). -/
abbrev MetaethicalFirewallWitness (Pos F D : Type) :=
  OperationalSpace.MetaethicalFirewallWitness Pos F D

end UniversalKernel
