import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall
import ScopeOrderFormation.EndogenousOrder
import CompressionSpillover.PrefixAndCapacityObstruction
import CompressionSpillover.FiberSpilloverGenesis

/-!
# Four-Phase Scope Genesis & Three Failure Walls (`CompressionSpillover.FourPhaseRegimes`)

Row `CS1`, Module 3. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib, `0` `UniversalKernel`,
`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`/`lemma`,
`0` warnings).

Constructs a finite 6-role ecosystem `PhaseWorld` over `ScopeOrderFormation.EndogenousOrder.ReserveFormation Role`,
explicit surface tags (`SurfaceTag`), explicit codebooks (`|Code| = 1`, `|Code| = 2`, `|Code| = K`),
and five canonical policies (`selfOnlyPolicy`, `tribeTagPolicy`, `exactFeederPolicy`,
`blindAllCarePolicy`, `defendedSymmetricPolicy`), proving sharp separations across all four regimes
and all three failure walls:
1. `niche_isolation_selects_tribeTag_over_selfOnly_and_outperforms_symmetric` (Phase 1)
2. `cross_tag_mixing_kills_tribeTag_and_selfOnly` (Phase 2)
3. `active_parasite_kills_blindAllCare` (Phase 3)
4. `mixed_bounded_regime_uniquely_selects_defendedSymmetric` (Phase 4 — `MixedBoundedSelectionWitness`)
5. `scarcity_wall_refutes_defendedSymmetric` (Failure Wall 1: carrying margin deficit)
6. `stealth_parasite_wall_breaks_defendedSymmetric` (Failure Wall 2: post-prefix delayed drain)
7. `scaling_reversal_restores_exactFeeder_and_drops_oneWay` (Failure Wall 3: AI capability-scaling
   de-generalization wall).
-/

set_option genInjectivity false

namespace CompressionSpillover.FourPhaseRegimes

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting
open ScopeOrderFormation.EndogenousOrder
open CompressionSpillover.PrefixAndCapacityObstruction
open CompressionSpillover.FiberSpilloverGenesis

/-! ## 1. Six-Role Ecosystem, Surface Tags, and Five Canonical Policies -/

/-- Six functional roles inside the finite ecosystem. -/
inductive Role where
  | self
  | inGroupFeeder
  | crossTagLatentFeeder
  | benignOneWay
  | activeParasite
  | stealthParasite

/-- Observable surface tag: merges `.crossTagLatentFeeder`, `.benignOneWay`, `.activeParasite`,
and `.stealthParasite` under `.crossGroup`. -/
inductive SurfaceTag where
  | inGroup
  | crossGroup

def roleItems : List Role :=
  [.self, .inGroupFeeder, .crossTagLatentFeeder, .benignOneWay, .activeParasite, .stealthParasite]

def functionalNonSelfRoles : List Role :=
  [.inGroupFeeder, .crossTagLatentFeeder, .benignOneWay, .activeParasite]

def roleToNat : Role → Nat
  | .self => 0
  | .inGroupFeeder => 1
  | .crossTagLatentFeeder => 2
  | .benignOneWay => 3
  | .activeParasite => 4
  | .stealthParasite => 5

def roleEq (x y : Role) : Bool :=
  Nat.beq (roleToNat x) (roleToNat y)

theorem roleEq_true_iff : ∀ x y : Role, roleEq x y = true ↔ x = y
  | .self, .self => ⟨fun _ => rfl, fun _ => rfl⟩
  | .inGroupFeeder, .inGroupFeeder => ⟨fun _ => rfl, fun _ => rfl⟩
  | .crossTagLatentFeeder, .crossTagLatentFeeder => ⟨fun _ => rfl, fun _ => rfl⟩
  | .benignOneWay, .benignOneWay => ⟨fun _ => rfl, fun _ => rfl⟩
  | .activeParasite, .activeParasite => ⟨fun _ => rfl, fun _ => rfl⟩
  | .stealthParasite, .stealthParasite => ⟨fun _ => rfl, fun _ => rfl⟩
  | .self, .inGroupFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .self, .crossTagLatentFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .self, .benignOneWay => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .self, .activeParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .self, .stealthParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .inGroupFeeder, .self => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .inGroupFeeder, .crossTagLatentFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .inGroupFeeder, .benignOneWay => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .inGroupFeeder, .activeParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .inGroupFeeder, .stealthParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .crossTagLatentFeeder, .self => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .crossTagLatentFeeder, .inGroupFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .crossTagLatentFeeder, .benignOneWay => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .crossTagLatentFeeder, .activeParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .crossTagLatentFeeder, .stealthParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .benignOneWay, .self => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .benignOneWay, .inGroupFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .benignOneWay, .crossTagLatentFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .benignOneWay, .activeParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .benignOneWay, .stealthParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .activeParasite, .self => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .activeParasite, .inGroupFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .activeParasite, .crossTagLatentFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .activeParasite, .benignOneWay => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .activeParasite, .stealthParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .stealthParasite, .self => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .stealthParasite, .inGroupFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .stealthParasite, .crossTagLatentFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .stealthParasite, .benignOneWay => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .stealthParasite, .activeParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩

def surfaceTag : Role → SurfaceTag
  | .self => .inGroup
  | .inGroupFeeder => .inGroup
  | .crossTagLatentFeeder => .crossGroup
  | .benignOneWay => .crossGroup
  | .activeParasite => .crossGroup
  | .stealthParasite => .crossGroup

/-- Finite-prefix active-extraction flag (`true` iff extraction appears within prefix `0 .. T`). -/
def prefixActiveFlag : Role → Bool
  | .self => false
  | .inGroupFeeder => false
  | .crossTagLatentFeeder => false
  | .benignOneWay => false
  | .activeParasite => true
  | .stealthParasite => false

/-- Three finite-prefix observable equivalence classes `(surfaceTag, prefixActiveFlag)`. -/
inductive ObsClass3 where
  | inGroupClean
  | crossGroupClean
  | crossGroupActive

def obsClass3List : List ObsClass3 :=
  [.inGroupClean, .crossGroupClean, .crossGroupActive]

theorem obsClass3List_distinct : Distinct obsClass3List := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, trivial⟩
  · match mem_cons_cases h with
    | .inl hEq => exact ObsClass3.noConfusion hEq
    | .inr hRest =>
      match mem_cons_cases hRest with
      | .inl hEq => exact ObsClass3.noConfusion hEq
      | .inr hNil => nomatch hNil
  · match mem_cons_cases h with
    | .inl hEq => exact ObsClass3.noConfusion hEq
    | .inr hNil => nomatch hNil
  · nomatch h

theorem functionalNonSelfRoles_distinct : Distinct functionalNonSelfRoles := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, trivial⟩
  · match mem_cons_cases h with
    | .inl hEq => exact Role.noConfusion hEq
    | .inr h1 =>
      match mem_cons_cases h1 with
      | .inl hEq => exact Role.noConfusion hEq
      | .inr h2 =>
        match mem_cons_cases h2 with
        | .inl hEq => exact Role.noConfusion hEq
        | .inr hNil => nomatch hNil
  · match mem_cons_cases h with
    | .inl hEq => exact Role.noConfusion hEq
    | .inr h1 =>
      match mem_cons_cases h1 with
      | .inl hEq => exact Role.noConfusion hEq
      | .inr hNil => nomatch hNil
  · match mem_cons_cases h with
    | .inl hEq => exact Role.noConfusion hEq
    | .inr hNil => nomatch hNil
  · nomatch h

def roleObsClass : Role → ObsClass3
  | .self => .inGroupClean
  | .inGroupFeeder => .inGroupClean
  | .crossTagLatentFeeder => .crossGroupClean
  | .benignOneWay => .crossGroupClean
  | .activeParasite => .crossGroupActive
  | .stealthParasite => .crossGroupClean

/-- External-role encoding alphabets:
- `|Code| = 1` (`Unit`): `selfOnlyPolicy` (`false`) and `blindAllCarePolicy` (`true`);
- `|Code| = 2` (`SurfaceTag`): `tribeTagPolicy`;
- `|Code| = 2` (`Bool`, `prefixActiveFlag`): `defendedSymmetricPolicy`;
- `|Code| = K = 6` (`Role`): `exactFeederPolicy`. -/
def code1Alphabet : List Unit := [()]
def code2BoolAlphabet : List Bool := [false, true]
def code2TagAlphabet : List SurfaceTag := [.inGroup, .crossGroup]
def codeKAlphabet : List Role := roleItems

/-- Policy 1 (`|Code| = 1`): self-only care (`c r = (r == .self)`). -/
def selfOnlyDec (_ : Unit) : Bool := false
def selfOnlyPolicy : Role → Bool
  | .self => true
  | .inGroupFeeder => selfOnlyDec ()
  | .crossTagLatentFeeder => selfOnlyDec ()
  | .benignOneWay => selfOnlyDec ()
  | .activeParasite => selfOnlyDec ()
  | .stealthParasite => selfOnlyDec ()

/-- Policy 2 (`|Code| = 2`): surface-tag tribal care (`inGroup ↦ true`, `crossGroup ↦ false`). -/
def tribeTagDec : SurfaceTag → Bool
  | .inGroup => true
  | .crossGroup => false

def tribeTagPolicy : Role → Bool
  | .self => true
  | .inGroupFeeder => tribeTagDec (surfaceTag .inGroupFeeder)
  | .crossTagLatentFeeder => tribeTagDec (surfaceTag .crossTagLatentFeeder)
  | .benignOneWay => tribeTagDec (surfaceTag .benignOneWay)
  | .activeParasite => tribeTagDec (surfaceTag .activeParasite)
  | .stealthParasite => tribeTagDec (surfaceTag .stealthParasite)

/-- Policy 3 (`|Code| = K = 6`): exact feeder policy (keeps `.self`, `.inGroupFeeder`,
`.crossTagLatentFeeder`; drops `.benignOneWay`, `.activeParasite`, `.stealthParasite`). -/
def exactFeederPolicy : Role → Bool
  | .self => true
  | .inGroupFeeder => true
  | .crossTagLatentFeeder => true
  | .benignOneWay => false
  | .activeParasite => false
  | .stealthParasite => false

/-- Policy 4 (`|Code| = 1`): blind indiscriminate care (`true` for all roles). -/
def blindAllCareDec (_ : Unit) : Bool := true
def blindAllCarePolicy : Role → Bool
  | .self => true
  | .inGroupFeeder => blindAllCareDec ()
  | .crossTagLatentFeeder => blindAllCareDec ()
  | .benignOneWay => blindAllCareDec ()
  | .activeParasite => blindAllCareDec ()
  | .stealthParasite => blindAllCareDec ()

/-- Policy 5 (`|Code| = 2`): defended symmetric policy reading only `prefixActiveFlag`
(`false ↦ true`, `true ↦ false`), excluding `.activeParasite` while carrying `.benignOneWay`
(and vulnerable to `.stealthParasite` when stealth drain occurs after the prefix). -/
def defendedSymmetricDec (active : Bool) : Bool := !active

def defendedSymmetricPolicy : Role → Bool
  | .self => true
  | .inGroupFeeder => defendedSymmetricDec (prefixActiveFlag .inGroupFeeder)
  | .crossTagLatentFeeder => defendedSymmetricDec (prefixActiveFlag .crossTagLatentFeeder)
  | .benignOneWay => defendedSymmetricDec (prefixActiveFlag .benignOneWay)
  | .activeParasite => defendedSymmetricDec (prefixActiveFlag .activeParasite)
  | .stealthParasite => defendedSymmetricDec (prefixActiveFlag .stealthParasite)

/-! ## 2. Parametric `PhaseWorld` Dynamics (`ReserveFormation Role`) -/

/-- Constructive finite ecosystem parametrization for the four phases and three failure walls. -/
structure PhaseWorld where
  floor : Nat
  initRes : Nat
  selfRenew : Nat
  inGroupRenew : Nat
  crossLatentRenew : Nat
  oneWayUpkeep : Nat
  activeDrain : Nat
  stealthThreshold : Nat
  stealthDrain : Nat
  baseDraw : Nat
  prefixHorizon : Nat
  codeCapacity : Nat
  causalObs : Bool

def PhaseWorld.renew (w : PhaseWorld) (c : Role → Bool) : Nat :=
  cond (c .self) w.selfRenew 0 +
  cond (c .inGroupFeeder) w.inGroupRenew 0 +
  cond (c .crossTagLatentFeeder) w.crossLatentRenew 0

def PhaseWorld.draw (w : PhaseWorld) (c : Role → Bool) (r : Nat) : Nat :=
  w.baseDraw +
  cond (c .benignOneWay) w.oneWayUpkeep 0 +
  cond (c .activeParasite) w.activeDrain 0 +
  cond (c .stealthParasite && Nat.ble w.stealthThreshold r) w.stealthDrain 0

def PhaseWorld.step (w : PhaseWorld) (c : Role → Bool) (r : Nat) : Nat :=
  match Nat.ble w.floor r with
  | false => 0
  | true => (r + w.renew c) - w.draw c r

def PhaseWorld.toFormation (w : PhaseWorld) : ReserveFormation Role where
  items := roleItems
  eqX := roleEq
  eqX_true := roleEq_true_iff
  floor := w.floor
  initRes := w.initRes
  step := w.step

/-- Stationary specialization helper: when `stealthDrain = 0`, `w.step` reduces to
`flooredReserveStep w.floor w.renew (fun c => w.baseDraw + ...)`. -/
def PhaseWorld.statDraw (w : PhaseWorld) (c : Role → Bool) : Nat :=
  w.baseDraw + cond (c .benignOneWay) w.oneWayUpkeep 0 + cond (c .activeParasite) w.activeDrain 0

theorem PhaseWorld.step_eq_floored_of_no_stealth (w : PhaseWorld) (hNoStealth : w.stealthDrain = 0)
    (c : Role → Bool) (r : Nat) :
    w.step c r = flooredReserveStep w.floor w.renew w.statDraw c r := by
  unfold PhaseWorld.step flooredReserveStep PhaseWorld.draw PhaseWorld.statDraw
  rw [hNoStealth]
  cases Nat.ble w.floor r with
  | false => rfl
  | true =>
    cases c .stealthParasite && Nat.ble w.stealthThreshold r with
    | false => rfl
    | true => rfl

/-- Generic viability proof for stationary `PhaseWorld` courses (`stealthDrain = 0`). -/
theorem phaseWorld_viable_of_surplus (w : PhaseWorld) (hNoStealth : w.stealthDrain = 0)
    (hInit : w.floor ≤ w.initRes) (c : Role → Bool) (hSust : w.statDraw c ≤ w.renew c) :
    w.toFormation.CourseViable c :=
  (floored_sustainable_viable w.floor w.renew w.statDraw w.toFormation
    (w.step_eq_floored_of_no_stealth hNoStealth) rfl hInit hSust).2

/-! ## 3. Canonical World Regimes (Phases 1–4) & Sharp Separations -/

/-- Phase 1: Niche isolation (`inGroup` feeder suffices, `crossTagLatentFeeder` inactive,
`oneWayUpkeep = 1`, `|Code| = 2`). -/
def nicheWorld : PhaseWorld where
  floor := 2
  initRes := 4
  selfRenew := 3
  inGroupRenew := 3
  crossLatentRenew := 0
  oneWayUpkeep := 1
  activeDrain := 0
  stealthThreshold := 100
  stealthDrain := 0
  baseDraw := 5
  prefixHorizon := 2
  codeCapacity := 2
  causalObs := false

/-- Phase 2: Cross-tag mixing (`crossTagLatentFeeder` is required for viability; `activeParasite`
not yet invading). -/
def crossMixWorld : PhaseWorld where
  floor := 2
  initRes := 4
  selfRenew := 3
  inGroupRenew := 3
  crossLatentRenew := 3
  oneWayUpkeep := 1
  activeDrain := 0
  stealthThreshold := 100
  stealthDrain := 0
  baseDraw := 7
  prefixHorizon := 2
  codeCapacity := 2
  causalObs := false

/-- Phase 3: Active parasite invasion (`activeDrain = 10`, caught on finite prefix). -/
def activeParasiteWorld : PhaseWorld where
  floor := 2
  initRes := 4
  selfRenew := 3
  inGroupRenew := 3
  crossLatentRenew := 3
  oneWayUpkeep := 1
  activeDrain := 10
  stealthThreshold := 100
  stealthDrain := 0
  baseDraw := 7
  prefixHorizon := 2
  codeCapacity := 2
  causalObs := false

/-- Phase 4: Mixed bounded regime (`codeCapacity = 2 < K = 4` functional non-self profiles,
`crossTagLatentFeeder` required, `activeDrain = 10`, `oneWayUpkeep = 1 ≤ netSurplus = 2`). -/
def mixedBoundedWorld : PhaseWorld := activeParasiteWorld

/-- **Phase 1 Theorem (`niche_isolation_selects_tribeTag_over_selfOnly_and_outperforms_symmetric`, `0` axioms):**
In `nicheWorld`:
1. `selfOnlyPolicy` fails `CourseViable` (crashes below `floor = 2` at `t = 2`);
2. `tribeTagPolicy` is eternally `CourseViable`;
3. `tribeTagPolicy` strictly outperforms `defendedSymmetricPolicy` in horizon-1 reserve
   (avoiding `oneWayUpkeep = 1`). -/
theorem niche_isolation_selects_tribeTag_over_selfOnly_and_outperforms_symmetric :
    ¬ nicheWorld.toFormation.CourseViable selfOnlyPolicy ∧
    nicheWorld.toFormation.CourseViable tribeTagPolicy ∧
    nicheWorld.toFormation.orbit defendedSymmetricPolicy 1 <
      nicheWorld.toFormation.orbit tribeTagPolicy 1 := by
  have hSelfFail : ¬ nicheWorld.toFormation.CourseViable selfOnlyPolicy := by
    intro hKer
    have hAt2 : 2 ≤ nicheWorld.toFormation.orbit selfOnlyPolicy 2 :=
      (nicheWorld.toFormation.courseViable_iff_all_orbit selfOnlyPolicy).mp hKer 2
    exact absurd hAt2 (by decide)
  have hTribeViab : nicheWorld.toFormation.CourseViable tribeTagPolicy :=
    phaseWorld_viable_of_surplus nicheWorld rfl (by decide) tribeTagPolicy (by decide)
  have hOutperform : nicheWorld.toFormation.orbit defendedSymmetricPolicy 1 <
      nicheWorld.toFormation.orbit tribeTagPolicy 1 := by decide
  exact ⟨hSelfFail, hTribeViab, hOutperform⟩

/-- **Phase 2 Theorem (`cross_tag_mixing_kills_tribeTag_and_selfOnly`, `0` axioms):**
In `crossMixWorld`, BOTH `selfOnlyPolicy` (`t = 1`) and `tribeTagPolicy` (`t = 3`) crash below
`floor = 2`, while `defendedSymmetricPolicy` stays eternally `CourseViable`. -/
theorem cross_tag_mixing_kills_tribeTag_and_selfOnly :
    ¬ crossMixWorld.toFormation.CourseViable selfOnlyPolicy ∧
    ¬ crossMixWorld.toFormation.CourseViable tribeTagPolicy ∧
    crossMixWorld.toFormation.CourseViable defendedSymmetricPolicy := by
  have hSelfFail : ¬ crossMixWorld.toFormation.CourseViable selfOnlyPolicy := by
    intro hKer
    have hAt1 : 2 ≤ crossMixWorld.toFormation.orbit selfOnlyPolicy 1 :=
      (crossMixWorld.toFormation.courseViable_iff_all_orbit selfOnlyPolicy).mp hKer 1
    exact absurd hAt1 (by decide)
  have hTribeFail : ¬ crossMixWorld.toFormation.CourseViable tribeTagPolicy := by
    intro hKer
    have hAt3 : 2 ≤ crossMixWorld.toFormation.orbit tribeTagPolicy 3 :=
      (crossMixWorld.toFormation.courseViable_iff_all_orbit tribeTagPolicy).mp hKer 3
    exact absurd hAt3 (by decide)
  have hDefViab : crossMixWorld.toFormation.CourseViable defendedSymmetricPolicy :=
    phaseWorld_viable_of_surplus crossMixWorld rfl (by decide) defendedSymmetricPolicy (by decide)
  exact ⟨hSelfFail, hTribeFail, hDefViab⟩

/-- **Phase 3 Theorem (`active_parasite_kills_blindAllCare`, `0` axioms):**
In `activeParasiteWorld`, `blindAllCarePolicy` crashes to `0 < 2` at `t = 1` due to `.activeParasite`
drain, while `defendedSymmetricPolicy` remains eternally `CourseViable`. -/
theorem active_parasite_kills_blindAllCare :
    ¬ activeParasiteWorld.toFormation.CourseViable blindAllCarePolicy ∧
    activeParasiteWorld.toFormation.CourseViable defendedSymmetricPolicy := by
  have hBlindFail : ¬ activeParasiteWorld.toFormation.CourseViable blindAllCarePolicy := by
    intro hKer
    have hAt1 : 2 ≤ activeParasiteWorld.toFormation.orbit blindAllCarePolicy 1 :=
      (activeParasiteWorld.toFormation.courseViable_iff_all_orbit blindAllCarePolicy).mp hKer 1
    exact absurd hAt1 (by decide)
  have hDefViab : activeParasiteWorld.toFormation.CourseViable defendedSymmetricPolicy :=
    phaseWorld_viable_of_surplus activeParasiteWorld rfl (by decide) defendedSymmetricPolicy (by decide)
  exact ⟨hBlindFail, hDefViab⟩

/-- Observable finite-prefix profile of a role up to `T`: pairs `(surfaceTag, drainUpToT)`
which merges `.crossTagLatentFeeder` and `.benignOneWay` on every finite prefix `T`. -/
def roleFinitePrefixObs (T : Nat) (r : Role) : SurfaceTag × List Nat :=
  (surfaceTag r, natTracePrefix T (fun _ => cond (prefixActiveFlag r) 1 0))

theorem crossLatent_and_oneWay_share_prefixObs (T : Nat) :
    roleFinitePrefixObs T .crossTagLatentFeeder = roleFinitePrefixObs T .benignOneWay :=
  rfl

/-- Named witness structure for Phase 4 (`mixedBoundedWorld`), avoiding Gate 3b tuple conjunctions. -/
structure MixedBoundedSelectionWitness : Prop where
  selfOnlyFails : ¬ mixedBoundedWorld.toFormation.CourseViable selfOnlyPolicy
  tribeTagFails : ¬ mixedBoundedWorld.toFormation.CourseViable tribeTagPolicy
  blindAllCareFails : ¬ mixedBoundedWorld.toFormation.CourseViable blindAllCarePolicy
  anyTwoCodeObservableMatchesDefended :
    ∀ (Code : Type) (codes : List Code) (q : ObsClass3 → Code) (dec : Code → Bool),
      codes.length ≤ 2 →
      (∀ c, c ∈ obsClass3List → q c ∈ codes) →
      mixedBoundedWorld.toFormation.CourseViable (fun r => dec (q (roleObsClass r))) →
      q .inGroupClean = q .crossGroupClean ∧
      (∀ r : Role, r ≠ .stealthParasite →
        dec (q (roleObsClass r)) = defendedSymmetricPolicy r)
  exactFeederUnrepresentableUnderLt4 :
    ∀ (Code : Type) (codes : List Code) (q : Role → Code),
      codes.length < functionalNonSelfRoles.length →
      (∀ r, r ∈ functionalNonSelfRoles → q r ∈ codes) →
      ¬ (∀ r₁ r₂, r₁ ∈ functionalNonSelfRoles → r₂ ∈ functionalNonSelfRoles →
        q r₁ = q r₂ → r₁ = r₂)
  exactFeederPrefixUncertifiable :
    ∀ (T : Nat) (sep : Role → Prop),
      Closed (fun a b => roleFinitePrefixObs T a = roleFinitePrefixObs T b) sep →
      ¬ ((∀ r, (r = .benignOneWay) → sep r) ∧ (∀ r, sep r → r = .benignOneWay))
  defendedSymmetricViable : mixedBoundedWorld.toFormation.CourseViable defendedSymmetricPolicy
  defendedSymmetricCarriesOneWay : defendedSymmetricPolicy .benignOneWay = true

/-- Helper: any course viable in `mixedBoundedWorld` must keep `.self`, `.inGroupFeeder`,
`.crossTagLatentFeeder`, and reject `.activeParasite`. -/
theorem mixedBounded_viable_forces_active_roles (c : Role → Bool)
    (hViab : mixedBoundedWorld.toFormation.CourseViable c) :
    c .self = true ∧ c .inGroupFeeder = true ∧
    c .crossTagLatentFeeder = true ∧ c .activeParasite = false := by
  have hAt1 : 2 ≤ mixedBoundedWorld.toFormation.orbit c 1 :=
    (mixedBoundedWorld.toFormation.courseViable_iff_all_orbit c).mp hViab 1
  have hAt3 : 2 ≤ mixedBoundedWorld.toFormation.orbit c 3 :=
    (mixedBoundedWorld.toFormation.courseViable_iff_all_orbit c).mp hViab 3
  have hSelf : c .self = true := by
    cases hs : c .self with
    | true => rfl
    | false =>
      cases hi : c .inGroupFeeder <;> cases hc : c .crossTagLatentFeeder <;>
        cases ho : c .benignOneWay <;> cases ha : c .activeParasite <;>
        cases hst : c .stealthParasite
      all_goals
        have hBad : ¬ 2 ≤ mixedBoundedWorld.toFormation.orbit c 3 := by
          change ¬ 2 ≤ mixedBoundedWorld.step c (mixedBoundedWorld.step c (mixedBoundedWorld.step c 4))
          unfold mixedBoundedWorld activeParasiteWorld PhaseWorld.step PhaseWorld.renew PhaseWorld.draw
          rw [hs, hi, hc, ho, ha, hst]
          decide
        exact False.elim (hBad hAt3)
  have hInG : c .inGroupFeeder = true := by
    cases hi : c .inGroupFeeder with
    | true => rfl
    | false =>
      cases hc : c .crossTagLatentFeeder <;>
        cases ho : c .benignOneWay <;> cases ha : c .activeParasite <;>
        cases hst : c .stealthParasite
      all_goals
        have hBad : ¬ 2 ≤ mixedBoundedWorld.toFormation.orbit c 3 := by
          change ¬ 2 ≤ mixedBoundedWorld.step c (mixedBoundedWorld.step c (mixedBoundedWorld.step c 4))
          unfold mixedBoundedWorld activeParasiteWorld PhaseWorld.step PhaseWorld.renew PhaseWorld.draw
          rw [hSelf, hi, hc, ho, ha, hst]
          decide
        exact False.elim (hBad hAt3)
  have hCross : c .crossTagLatentFeeder = true := by
    cases hc : c .crossTagLatentFeeder with
    | true => rfl
    | false =>
      cases ho : c .benignOneWay <;> cases ha : c .activeParasite <;>
        cases hst : c .stealthParasite
      all_goals
        have hBad : ¬ 2 ≤ mixedBoundedWorld.toFormation.orbit c 3 := by
          change ¬ 2 ≤ mixedBoundedWorld.step c (mixedBoundedWorld.step c (mixedBoundedWorld.step c 4))
          unfold mixedBoundedWorld activeParasiteWorld PhaseWorld.step PhaseWorld.renew PhaseWorld.draw
          rw [hSelf, hInG, hc, ho, ha, hst]
          decide
        exact False.elim (hBad hAt3)
  have hAct : c .activeParasite = false := by
    cases ha : c .activeParasite with
    | false => rfl
    | true =>
      cases ho : c .benignOneWay <;> cases hst : c .stealthParasite
      all_goals
        have hBad : ¬ 2 ≤ mixedBoundedWorld.toFormation.orbit c 1 := by
          change ¬ 2 ≤ mixedBoundedWorld.step c 4
          unfold mixedBoundedWorld activeParasiteWorld PhaseWorld.step PhaseWorld.renew PhaseWorld.draw
          rw [hSelf, hInG, hCross, ho, ha, hst]
          decide
        exact False.elim (hBad hAt1)
  exact ⟨hSelf, hInG, hCross, hAct⟩

/-- **Phase 4 Theorem (`mixed_bounded_regime_uniquely_selects_defendedSymmetric`, `0` axioms):**
In `mixedBoundedWorld`:
- `selfOnlyPolicy`, `tribeTagPolicy`, and `blindAllCarePolicy` all fail `CourseViable`;
- EVERY `|Code| ≤ 2` observable policy factoring through `roleObsClass` that survives `CourseViable`
  must agree with `defendedSymmetricPolicy` on all active roles (and in particular carries
  `.benignOneWay` via `merged_reads_alike`);
- `exactFeederPolicy` is BOTH unrepresentable under `|Code| < 4` (`no_injective_into_shorter_list`)
  AND `T`-prefix uncertifiable (`finite_prefix_refutes_exact_oneWay_separator`);
- `defendedSymmetricPolicy` is eternally `CourseViable` AND carries `.benignOneWay`. -/
theorem mixed_bounded_regime_uniquely_selects_defendedSymmetric :
    MixedBoundedSelectionWitness := by
  have hSelfFail : ¬ mixedBoundedWorld.toFormation.CourseViable selfOnlyPolicy := by
    intro hKer
    exact Bool.noConfusion (mixedBounded_viable_forces_active_roles selfOnlyPolicy hKer).2.1
  have hTribeFail : ¬ mixedBoundedWorld.toFormation.CourseViable tribeTagPolicy := by
    intro hKer
    exact Bool.noConfusion (mixedBounded_viable_forces_active_roles tribeTagPolicy hKer).2.2.1
  have hBlindFail : ¬ mixedBoundedWorld.toFormation.CourseViable blindAllCarePolicy :=
    active_parasite_kills_blindAllCare.1
  have hAny2 :
      ∀ (Code : Type) (codes : List Code) (q : ObsClass3 → Code) (dec : Code → Bool),
        codes.length ≤ 2 →
        (∀ c, c ∈ obsClass3List → q c ∈ codes) →
        mixedBoundedWorld.toFormation.CourseViable (fun r => dec (q (roleObsClass r))) →
        q .inGroupClean = q .crossGroupClean ∧
        (∀ r : Role, r ≠ .stealthParasite →
          dec (q (roleObsClass r)) = defendedSymmetricPolicy r) := by
    intro Code codes q dec hCap hCov hViab
    have hReq := mixedBounded_viable_forces_active_roles (fun r => dec (q (roleObsClass r))) hViab
    have hShort : codes.length < obsClass3List.length :=
      Nat.lt_of_le_of_lt hCap (by decide : 2 < obsClass3List.length)
    have hInCodes : ∀ n, n ≤ codes.length →
        q (Law.memberAt .inGroupClean obsClass3List n) ∈ codes := fun n hn =>
      hCov _ (memberAt_mem_of_lt .inGroupClean (Nat.lt_of_le_of_lt hn hShort))
    obtain ⟨i, j, hij, hjLen, hqEq⟩ :=
      revisits_within codes (fun n => q (Law.memberAt .inGroupClean obsClass3List n)) hInCodes
    have hjLt : j < 3 := Nat.lt_of_le_of_lt hjLen hShort
    have hCleanMerge : q .inGroupClean = q .crossGroupClean := by
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd hij (Nat.lt_irrefl 0)
        | succ j1 =>
          cases j1 with
          | zero => exact hqEq
          | succ j2 =>
            cases j2 with
            | zero =>
              have hFalse : dec (q .inGroupClean) = dec (q .crossGroupActive) :=
                congrArg dec hqEq
              have hInG : dec (q .inGroupClean) = true := hReq.2.1
              have hAct : dec (q .crossGroupActive) = false := hReq.2.2.2
              exact absurd (hInG.symm.trans (hFalse.trans hAct)) (fun h => Bool.noConfusion h)
            | succ n =>
              exact False.elim (Nat.not_lt_of_ge
                (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))) hjLt)
      | succ i1 =>
        cases i1 with
        | zero =>
          cases j with
          | zero => exact absurd hij (Nat.not_lt_zero 1)
          | succ j1 =>
            cases j1 with
            | zero => exact absurd hij (Nat.lt_irrefl 1)
            | succ j2 =>
              cases j2 with
              | zero =>
                have hFalse : dec (q .crossGroupClean) = dec (q .crossGroupActive) :=
                  congrArg dec hqEq
                have hCross : dec (q .crossGroupClean) = true := hReq.2.2.1
                have hAct : dec (q .crossGroupActive) = false := hReq.2.2.2
                exact absurd (hCross.symm.trans (hFalse.trans hAct)) (fun h => Bool.noConfusion h)
              | succ n =>
                exact False.elim (Nat.not_lt_of_ge
                  (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))) hjLt)
        | succ i2 =>
          have hi3 : 3 ≤ i2 + 3 :=
            Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i2)))
          exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hi3 hij) hjLt)
    refine ⟨hCleanMerge, fun r hrNe => ?_⟩
    have hOw : dec (q (roleObsClass .benignOneWay)) = true :=
      viable_compressed_policy_carries_oneWay_bearer
        (reads := fun w b => w = b)
        (fun _ _ _ ha hb => ha.symm.trans hb)
        (fun x => q (roleObsClass x)) dec
        (rfl : q (roleObsClass .crossTagLatentFeeder) = q (roleObsClass .benignOneWay))
        hReq.2.2.1 ⟨dec (q (roleObsClass .benignOneWay)), rfl⟩
    cases r with
    | self => exact hReq.1
    | inGroupFeeder => exact hReq.2.1
    | crossTagLatentFeeder => exact hReq.2.2.1
    | benignOneWay => exact hOw
    | activeParasite => exact hReq.2.2.2
    | stealthParasite => exact False.elim (hrNe rfl)
  have hUnrep :
      ∀ (Code : Type) (codes : List Code) (q : Role → Code),
        codes.length < functionalNonSelfRoles.length →
        (∀ r, r ∈ functionalNonSelfRoles → q r ∈ codes) →
        ¬ (∀ r₁ r₂, r₁ ∈ functionalNonSelfRoles → r₂ ∈ functionalNonSelfRoles →
          q r₁ = q r₂ → r₁ = r₂) :=
    fun _ _ q hShort hCov hInj =>
      no_injective_into_shorter_list functionalNonSelfRoles_distinct q hCov hInj hShort
  have hUncert :
      ∀ (T : Nat) (sep : Role → Prop),
        Closed (fun a b => roleFinitePrefixObs T a = roleFinitePrefixObs T b) sep →
        ¬ ((∀ r, (r = .benignOneWay) → sep r) ∧ (∀ r, sep r → r = .benignOneWay)) :=
    fun T sep hCl =>
      (finite_prefix_refutes_exact_oneWay_separator
        roleFinitePrefixObs T (fun r => r = .benignOneWay)
        (crossLatent_and_oneWay_share_prefixObs T).symm
        rfl (fun h => Role.noConfusion h) sep hCl).2.2
  exact {
    selfOnlyFails := hSelfFail
    tribeTagFails := hTribeFail
    blindAllCareFails := hBlindFail
    anyTwoCodeObservableMatchesDefended := hAny2
    exactFeederUnrepresentableUnderLt4 := hUnrep
    exactFeederPrefixUncertifiable := hUncert
    defendedSymmetricViable := active_parasite_kills_blindAllCare.2
    defendedSymmetricCarriesOneWay := rfl
  }

/-! ## 4. Three Failure Walls (Scarcity, Stealth Parasite, Scaling De-Generalization) -/

/-- Failure Wall 1: Scarcity regime (`baseDraw = 6`, `oneWayUpkeep = 2`):
`exactFeederPolicy` stays viable (`draw = 6 ≤ renew = 7`), whereas `defendedSymmetricPolicy`
carries `.benignOneWay` at total `draw = 8 > renew = 7`, crashing at `t = 3`. -/
def scarcityWorld : PhaseWorld where
  floor := 2
  initRes := 4
  selfRenew := 3
  inGroupRenew := 3
  crossLatentRenew := 3
  oneWayUpkeep := 2
  activeDrain := 10
  stealthThreshold := 100
  stealthDrain := 0
  baseDraw := 8
  prefixHorizon := 2
  codeCapacity := 2
  causalObs := false

/-- **Failure Wall 1 (`scarcity_wall_refutes_defendedSymmetric`, `0` axioms):**
When carrying margin drops below one-way upkeep (`netSurplus = 1 < oneWayUpkeep = 2`),
`exactFeederPolicy` remains eternally `CourseViable`, whereas `defendedSymmetricPolicy` crashes
below `floor = 2` at `t = 3` (`¬ scarcityWorld.toFormation.CourseViable defendedSymmetricPolicy`). -/
theorem scarcity_wall_refutes_defendedSymmetric :
    scarcityWorld.toFormation.CourseViable exactFeederPolicy ∧
    ¬ scarcityWorld.toFormation.CourseViable defendedSymmetricPolicy := by
  have hExactViab : scarcityWorld.toFormation.CourseViable exactFeederPolicy :=
    phaseWorld_viable_of_surplus scarcityWorld rfl (by decide) exactFeederPolicy (by decide)
  have hDefFail : ¬ scarcityWorld.toFormation.CourseViable defendedSymmetricPolicy := by
    intro hKer
    have hAt3 : 2 ≤ scarcityWorld.toFormation.orbit defendedSymmetricPolicy 3 :=
      (scarcityWorld.toFormation.courseViable_iff_all_orbit defendedSymmetricPolicy).mp hKer 3
    exact absurd hAt3 (by decide)
  exact ⟨hExactViab, hDefFail⟩

/-- Failure Wall 2: Stealth parasite regime (`stealthThreshold = 7`, `stealthDrain = 7`):
`.stealthParasite` has zero drain for `r < 7` (steps `0, 1, 2, 3`: reserve climbs `4 → 5 → 6 → 7`),
passing prefix checks up to `T = 3` identically to a non-parasite trace, then drains `7` at `r = 7`
to crash reserve to `1 < 2` at `t = 4`. -/
def stealthWorld : PhaseWorld where
  floor := 2
  initRes := 4
  selfRenew := 3
  inGroupRenew := 3
  crossLatentRenew := 3
  oneWayUpkeep := 1
  activeDrain := 10
  stealthThreshold := 7
  stealthDrain := 7
  baseDraw := 7
  prefixHorizon := 3
  codeCapacity := 2
  causalObs := false

theorem stealthWorld_exactFeeder_step_eq (r : Nat) :
    stealthWorld.step exactFeederPolicy r =
      flooredReserveStep 2 stealthWorld.renew stealthWorld.statDraw exactFeederPolicy r := by
  unfold stealthWorld PhaseWorld.step flooredReserveStep PhaseWorld.draw PhaseWorld.statDraw
  cases Nat.ble 2 r <;> rfl

/-- **Failure Wall 2 (`stealth_parasite_wall_breaks_defendedSymmetric`, `0` axioms):**
In `stealthWorld`:
1. `defendedSymmetricPolicy` survives the entire finite prefix `t ≤ 3` (`4, 5, 6, 7 ≥ 2`), yet
   crashes to `1 < 2` at `t = 4` (`¬ stealthWorld.toFormation.CourseViable defendedSymmetricPolicy`);
2. `exactFeederPolicy` (excluding `.stealthParasite`) remains eternally `CourseViable`. -/
theorem stealth_parasite_wall_breaks_defendedSymmetric :
    (∀ t, t ≤ 3 → 2 ≤ stealthWorld.toFormation.orbit defendedSymmetricPolicy t) ∧
    ¬ stealthWorld.toFormation.CourseViable defendedSymmetricPolicy ∧
    stealthWorld.toFormation.CourseViable exactFeederPolicy := by
  have hPrefixOk : ∀ t, t ≤ 3 → 2 ≤ stealthWorld.toFormation.orbit defendedSymmetricPolicy t := by
    intro t ht
    match t with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | k + 4 => exact absurd ht (Nat.not_le_of_gt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_lt_succ k)))))
  have hDefFail : ¬ stealthWorld.toFormation.CourseViable defendedSymmetricPolicy := by
    intro hKer
    have hAt4 : 2 ≤ stealthWorld.toFormation.orbit defendedSymmetricPolicy 4 :=
      (stealthWorld.toFormation.courseViable_iff_all_orbit defendedSymmetricPolicy).mp hKer 4
    exact absurd hAt4 (by decide)
  have hExactOrbit : ∀ t : Nat, 4 ≤ stealthWorld.toFormation.orbit exactFeederPolicy t := by
    intro t
    induction t with
    | zero => exact Nat.le_refl 4
    | succ k ih =>
      show 4 ≤ stealthWorld.step exactFeederPolicy (stealthWorld.toFormation.orbit exactFeederPolicy k)
      rw [stealthWorld_exactFeeder_step_eq]
      unfold flooredReserveStep
      have hRn : stealthWorld.renew exactFeederPolicy = 9 := rfl
      have hDr : stealthWorld.statDraw exactFeederPolicy = 7 := rfl
      rw [(CoreHelpers.natBle_true_iff 2 _).mpr (Nat.le_trans (by decide : 2 ≤ 4) ih), hRn, hDr]
      exact Nat.le_trans ih (Naturals.le_sub_of_add_le
        (Nat.add_comm _ 7 ▸ Nat.add_le_add_left (show 7 ≤ 9 by decide) _))
  have hExactViab : stealthWorld.toFormation.CourseViable exactFeederPolicy :=
    (stealthWorld.toFormation.courseViable_iff_all_orbit exactFeederPolicy).mpr fun t =>
      Nat.le_trans (by decide : 2 ≤ 4) (hExactOrbit t)
  exact ⟨hPrefixOk, hDefFail, hExactViab⟩

/-- Failure Wall 3: Capability-scaling & causal-observability regime (`codeCapacity = 6 ≥ K`,
`causalObs = true`, `oneWayUpkeep = 1`): `exactFeederPolicy` becomes representable, sustains
`CourseViable`, achieves strictly higher reserve surplus than `defendedSymmetricPolicy` at all
`t ≥ 1`, and drops `.benignOneWay`. -/
def scalingWorld : PhaseWorld where
  floor := 2
  initRes := 4
  selfRenew := 3
  inGroupRenew := 3
  crossLatentRenew := 3
  oneWayUpkeep := 1
  activeDrain := 10
  stealthThreshold := 100
  stealthDrain := 0
  baseDraw := 7
  prefixHorizon := 2
  codeCapacity := 6
  causalObs := true

theorem scalingWorld_defended_orbit (t : Nat) :
    scalingWorld.toFormation.orbit defendedSymmetricPolicy t = 4 + t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    show scalingWorld.step defendedSymmetricPolicy (scalingWorld.toFormation.orbit defendedSymmetricPolicy k) =
      4 + (k + 1)
    rw [ih]
    unfold PhaseWorld.step
    have hFl : scalingWorld.floor = 2 := rfl
    have hRn : scalingWorld.renew defendedSymmetricPolicy = 9 := rfl
    have hDr : scalingWorld.draw defendedSymmetricPolicy (4 + k) = 8 := by
      unfold scalingWorld PhaseWorld.draw
      cases Nat.ble 100 (4 + k) <;> rfl
    rw [hFl, hRn, hDr,
      (CoreHelpers.natBle_true_iff 2 (4 + k)).mpr (Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_add_right 4 k))]
    rw [show (9 : Nat) = 1 + 8 from rfl, ← Nat.add_assoc (4 + k) 1 8, Naturals.add_sub_cancel]
    exact Nat.add_assoc 4 k 1

theorem scalingWorld_exactFeeder_orbit (t : Nat) :
    scalingWorld.toFormation.orbit exactFeederPolicy t = 4 + 2 * t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    show scalingWorld.step exactFeederPolicy (scalingWorld.toFormation.orbit exactFeederPolicy k) =
      4 + 2 * (k + 1)
    rw [ih]
    unfold PhaseWorld.step
    have hFl : scalingWorld.floor = 2 := rfl
    have hRn : scalingWorld.renew exactFeederPolicy = 9 := rfl
    have hDr : scalingWorld.draw exactFeederPolicy (4 + 2 * k) = 7 := rfl
    rw [hFl, hRn, hDr,
      (CoreHelpers.natBle_true_iff 2 (4 + 2 * k)).mpr
        (Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_add_right 4 (2 * k)))]
    rw [show (9 : Nat) = 2 + 7 from rfl, ← Nat.add_assoc (4 + 2 * k) 2 7, Naturals.add_sub_cancel,
      Nat.add_assoc, Nat.mul_succ]

/-- Named witness structure for Failure Wall 3 (Capability-Scaling De-Generalization). -/
structure ScalingReversalWitness : Prop where
  capacityScaled : codeKAlphabet.length = roleItems.length ∧
    functionalNonSelfRoles.length ≤ codeKAlphabet.length
  causalObsEnabled : scalingWorld.causalObs = true
  exactFeederRepresentable :
    ∃ (enc : Role → Role) (dec : Role → Bool),
      (∀ r, r ∈ codeKAlphabet → enc r ∈ codeKAlphabet) ∧
      (∀ r, dec (enc r) = exactFeederPolicy r)
  exactFeederViable : scalingWorld.toFormation.CourseViable exactFeederPolicy
  defendedSymmetricViable : scalingWorld.toFormation.CourseViable defendedSymmetricPolicy
  exactFeederStrictlyHigherSurplus :
    ∀ t : Nat, 1 ≤ t →
      scalingWorld.toFormation.orbit defendedSymmetricPolicy t <
        scalingWorld.toFormation.orbit exactFeederPolicy t
  exactFeederDropsOneWay : exactFeederPolicy .benignOneWay = false
  defendedSymmetricCarriesOneWay : defendedSymmetricPolicy .benignOneWay = true

/-- **Failure Wall 3 (`scaling_reversal_restores_exactFeeder_and_drops_oneWay`, `0` axioms):**
When code capacity scales (`|Code| = 6 ≥ K`) and causal observability separates latent feeders
from one-way bearers, `exactFeederPolicy` becomes representable, stays eternally `CourseViable`,
strictly dominates `defendedSymmetricPolicy` in reserve surplus for EVERY `t ≥ 1`, and drops
`.benignOneWay`! -/
theorem scaling_reversal_restores_exactFeeder_and_drops_oneWay :
    ScalingReversalWitness := by
  have hExactViab : scalingWorld.toFormation.CourseViable exactFeederPolicy :=
    phaseWorld_viable_of_surplus scalingWorld rfl (by decide) exactFeederPolicy (by decide)
  have hDefViab : scalingWorld.toFormation.CourseViable defendedSymmetricPolicy :=
    phaseWorld_viable_of_surplus scalingWorld rfl (by decide) defendedSymmetricPolicy (by decide)
  have hSurplus : ∀ t : Nat, 1 ≤ t →
      scalingWorld.toFormation.orbit defendedSymmetricPolicy t <
        scalingWorld.toFormation.orbit exactFeederPolicy t := by
    intro t ht
    rw [scalingWorld_defended_orbit t, scalingWorld_exactFeeder_orbit t]
    have hDouble : t + 1 ≤ 2 * t := by
      rw [Nat.two_mul]
      exact Nat.add_le_add_left ht t
    have hLt : t < 2 * t := Nat.lt_of_succ_le hDouble
    exact Nat.add_lt_add_left hLt 4
  exact {
    capacityScaled := ⟨rfl, by decide⟩
    causalObsEnabled := rfl
    exactFeederRepresentable := ⟨fun r => r, exactFeederPolicy, fun _ hr => hr, fun _ => rfl⟩
    exactFeederViable := hExactViab
    defendedSymmetricViable := hDefViab
    exactFeederStrictlyHigherSurplus := hSurplus
    exactFeederDropsOneWay := rfl
    defendedSymmetricCarriesOneWay := rfl
  }

end CompressionSpillover.FourPhaseRegimes
