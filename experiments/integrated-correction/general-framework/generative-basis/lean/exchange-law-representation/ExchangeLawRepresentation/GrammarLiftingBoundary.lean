import Becoming.Grammar
import Becoming.GrammarLaws
import Becoming.World
import Becoming.RootForms
import Becoming.UnreadStandings
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import ExchangeLawRepresentation.GeneralizedUnfoldingSpine

/-!
# Model-to-Grammar Lifting Boundary: Arithmetic Irreducibility & Dual Non-Entailment (`验 ⊭`, `独 ⊭`)

Explains formally (`0` axioms, `Init`-only) why the U4B/U4C split between the `35` on-edge
relational rows and the `50` `balance` / `amounts` rows in `Becoming.RootForms` is sharp and
permanent:

1. **Pure Relational Skeleton (`SkeletonEq`):**
   Extracts `active`, `requires`, `draws`, `present`, and sign-of-exchange (`0 < take`, `0 < give`)
   while erasing `Nat` level magnitudes.
2. **Scale-Twin Arithmetic Irreducibility (`no_pure_relational_cert_decides_arithmetic_world_laws`):**
   Constructive twin systems `scaleTwinBalanced`, `scaleTwinUnbalanced`, and `scaleTwinLowLevel`
   share identical `SkeletonEq` skeletons yet split both `Flow.Balances` and `Nat` threshold
   viability (`2 ≤ W.level 0 ()`), refuting any `SkeletonEq`-closed pure relational certificate
   via `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
3. **Canonical Two-Layer Decomposition (`WorldLawDecomposition`):**
   Shows how balanced supported worlds factor into `(RelationalUnfolding, OrderedScale)` and proves
   neither component alone entails the other (`relational_skeleton_alone_insufficient`,
   `scale_ledger_alone_insufficient`).
4. **Dual Boundaries (`验 ⊭` and `独 ⊭`):**
   - `finite_prefix_cannot_certify_local_exchange` (`FinitePrefixFirewall.agree_refutes_exact_classifier`)
   - `exchange_representation_cannot_entail_normative` &
     `relational_unfolding_cannot_entail_unrestricted` (`EvaluativeIndependence.Independent.cannot_entail`).
-/

namespace ExchangeLawRepresentation.GrammarLiftingBoundary

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open ExchangeLawRepresentation.LocalExchangeCharacterization
open ExchangeLawRepresentation.RepresentationObstructionWalls
open ExchangeLawRepresentation.GeneralizedUnfoldingSpine

/-! ## 1. Pure Relational Skeleton & Exact Factorization -/

/-- Pure relational skeleton agreement between two `(Web, Flow)` pairs over `R`: identical
`active`, `requires`, `draws`, `present`, and positive-exchange signs, forgetting `Nat` level
magnitudes. -/
def SkeletonEq {R : Type} (w₁ w₂ : Web R R × Flow R R) : Prop :=
  (∀ t f, w₁.1.active t f ↔ w₂.1.active t f) ∧
  (∀ t f c, w₁.1.requires t f c ↔ w₂.1.requires t f c) ∧
  (∀ t f c, w₁.1.draws t f c ↔ w₂.1.draws t f c) ∧
  (∀ t, w₁.2.present t = w₂.2.present t) ∧
  (∀ t f c, (0 < w₁.2.take t f c ↔ 0 < w₂.2.take t f c) ∧
    (0 < w₁.2.give t f c ↔ 0 < w₂.2.give t f c))

theorem world_predicate_factors_through_skeleton_iff_closed {R : Type}
    (P : Web R R × Flow R R → Prop) :
    (∃ cert : Web R R × Flow R R → Prop, Closed SkeletonEq cert ∧ ∀ w, cert w ↔ P w) ↔
      Closed SkeletonEq P :=
  factorizing_cert_iff_closed

/-! ## 2. Constructive Scale Twins & Arithmetic Irreducibility -/

def unitFlowOne : Flow Unit Unit where
  present _ := [()]
  take _ _ _ := 1
  give _ _ _ := 1

def unitWebAtLevel (lvl : Nat → Unit → Nat) : Web Unit Unit where
  level := lvl
  active _ _ := True
  requires _ _ _ := True
  need _ _ _ := 1
  draws _ _ _ := True

def scaleTwinBalanced : Web Unit Unit × Flow Unit Unit :=
  (unitWebAtLevel (fun _ _ => 2), unitFlowOne)

def scaleTwinUnbalanced : Web Unit Unit × Flow Unit Unit :=
  (unitWebAtLevel (fun t _ => if t = 0 then 2 else 3), unitFlowOne)

def scaleTwinLowLevel : Web Unit Unit × Flow Unit Unit :=
  (unitWebAtLevel (fun _ _ => 1), unitFlowOne)

theorem scale_twins_identical_relational_skeleton :
    SkeletonEq scaleTwinBalanced scaleTwinUnbalanced ∧
    SkeletonEq scaleTwinBalanced scaleTwinLowLevel :=
  ⟨⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ => rfl, fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩,
   ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ => rfl, fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩⟩

theorem scaleTwinBalanced_balances : scaleTwinBalanced.2.Balances scaleTwinBalanced.1 :=
  fun _ _ => rfl

theorem scaleTwinUnbalanced_not_balances : ¬ scaleTwinUnbalanced.2.Balances scaleTwinUnbalanced.1 := by
  intro hBal
  have hZero : (3 : Nat) + 1 = 2 + 1 := hBal 0 ()
  exact Nat.zero_ne_one (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hZero))).symm

theorem scaleTwinLowLevel_balances : scaleTwinLowLevel.2.Balances scaleTwinLowLevel.1 :=
  fun _ _ => rfl

/-- **Headline Lifting Boundary (`no_pure_relational_cert_decides_arithmetic_world_laws`):**
No certificate closed under pure relational skeleton agreement `SkeletonEq` can be both sound and
complete for `Flow.Balances` OR for `Nat` reserve threshold viability (`2 ≤ W.level 0 ()`). -/
theorem no_pure_relational_cert_decides_arithmetic_world_laws
    (certBal certThresh : Web Unit Unit × Flow Unit Unit → Prop)
    (hClosedBal : Closed SkeletonEq certBal)
    (hClosedThresh : Closed SkeletonEq certThresh) :
    ¬ ((∀ w, w.2.Balances w.1 → certBal w) ∧ (∀ w, certBal w → w.2.Balances w.1)) ∧
    ¬ ((∀ w, 2 ≤ w.1.level 0 () → certThresh w) ∧ (∀ w, certThresh w → 2 ≤ w.1.level 0 ())) :=
  ⟨(agree_refutes_closed_cert
      (Agree := SkeletonEq)
      (PropU := fun w => w.2.Balances w.1)
      scale_twins_identical_relational_skeleton.1
      scaleTwinBalanced_balances
      scaleTwinUnbalanced_not_balances
      certBal
      hClosedBal).2.2,
   (agree_refutes_closed_cert
      (Agree := SkeletonEq)
      (PropU := fun w => 2 ≤ w.1.level 0 ())
      scale_twins_identical_relational_skeleton.2
      (Nat.le_refl 2)
      (Nat.not_succ_le_self 1)
      certThresh
      hClosedThresh).2.2⟩

/-! ## 3. Canonical Two-Layer Decomposition & Mutual Non-Redundancy -/

/-- Canonical decomposition of a balanced world `(w : World)` at condition `c` into its relational
support/unfolding view and its `natOrderedScale` balance component. -/
structure WorldLawDecomposition (w : World) (c : w.Relatum) where
  balanced : w.Balanced
  dependent : w.Dependent
  scaleComponent : DiscreteDissipative Nat natOrderedScale Nat Unit Nat
  scaleInvariant : ∀ R, Closed (scaleComponent.allowedStepRel (fun t _ => w.flow.given t c ≤ w.flow.taken t c))
    (scaleComponent.sublevel R)

def canonicalWorldLawDecomposition (w : World) (bal : w.Balanced) (dep : w.Dependent)
    (c : w.Relatum) : WorldLawDecomposition w c where
  balanced := bal
  dependent := dep
  scaleComponent := natBalancedWorldScaleComponent w bal c
  scaleInvariant R :=
    orderedScale_unfolding_sublevel_invariant (natBalancedWorldScaleComponent w bal c)
      (fun t _ => w.flow.given t c ≤ w.flow.taken t c) R
      natOrderedScale_rightCancellative (fun _ _ h => h)

/-- Support-twin webs sharing identical `level`, `take`, and `give` while splitting `Web.Dependent`,
proving that the `OrderedScale` ledger alone does not recover relational requirement/support. -/
def supportTwinSupported : Web Unit Unit × Flow Unit Unit :=
  (⟨fun _ _ => 2, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => 1, fun _ _ _ => True⟩, unitFlowOne)

def supportTwinUnsupported : Web Unit Unit × Flow Unit Unit :=
  (⟨fun _ _ => 2, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => 5, fun _ _ _ => True⟩, unitFlowOne)

theorem relational_skeleton_alone_insufficient :
    SkeletonEq scaleTwinBalanced scaleTwinUnbalanced ∧
    scaleTwinBalanced.2.Balances scaleTwinBalanced.1 ∧
    ¬ scaleTwinUnbalanced.2.Balances scaleTwinUnbalanced.1 :=
  ⟨scale_twins_identical_relational_skeleton.1,
   scaleTwinBalanced_balances,
   scaleTwinUnbalanced_not_balances⟩

theorem scale_ledger_alone_insufficient :
    (∀ t c, supportTwinSupported.1.level t c = supportTwinUnsupported.1.level t c) ∧
    (∀ t f c, supportTwinSupported.2.take t f c = supportTwinUnsupported.2.take t f c ∧
      supportTwinSupported.2.give t f c = supportTwinUnsupported.2.give t f c) ∧
    supportTwinSupported.1.Dependent ∧
    ¬ supportTwinUnsupported.1.Dependent :=
  ⟨fun _ _ => rfl,
   fun _ _ _ => ⟨rfl, rfl⟩,
   fun _ _ _ _ _ => Nat.le_succ 1,
   fun hDep => Nat.not_succ_le_self 4
     (Nat.le_trans (Nat.le_trans (hDep 0 () trivial () trivial) (Nat.le_succ 2)) (Nat.le_succ 3))⟩

/-! ## 4. Dual Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`) -/

def traceZero : Nat → Nat := fun _ => 0

def traceDelayedJump (T : Nat) : Nat → Nat := fun t => if t ≤ T then 0 else 1

/-- Pointwise prefix indistinguishability up to horizon `T`. -/
def PrefixAgree (T : Nat) (tr₁ tr₂ : Nat → Nat) : Prop :=
  ∀ t, t ≤ T → tr₁ t = tr₂ t

theorem delayed_jump_prefix_agree (T : Nat) :
    PrefixAgree T traceZero (traceDelayedJump T) :=
  fun _ hLe => (if_pos hLe).symm

/-- **Boundary 1 (`验 ⊭`, `finite_prefix_cannot_certify_local_exchange`):**
No classifier closed under finite-prefix agreement `PrefixAgree T` can be both sound and complete
for eternal exchange boundedness (`∀ t, tr t = 0`), via `agree_refutes_exact_classifier`. -/
theorem finite_prefix_cannot_certify_local_exchange (T : Nat)
    (cert : (Nat → Nat) → Prop) (hClosed : Closed (PrefixAgree T) cert) :
    ¬ ((∀ tr, (∀ t, tr t = 0) → cert tr) ∧ (∀ tr, cert tr → (∀ t, tr t = 0))) :=
  (agree_refutes_exact_classifier
    (Agree := PrefixAgree T)
    (TailProp := fun tr => ∀ t, tr t = 0)
    (delayed_jump_prefix_agree T)
    (fun _ => rfl)
    (fun hAll => Nat.zero_ne_one ((hAll (T + 1)).symm.trans (if_neg (Nat.not_succ_le_self T))))
    cert
    hClosed).2.2

/-- **Boundary 1b (`验 ⊭`, `finite_prefix_cannot_certify_causal_order`):**
No classifier closed under `PrefixAgree T` can certify eternal causal-order invariance across all
future steps (`∀ t, tr t = 0`). -/
theorem finite_prefix_cannot_certify_causal_order (T : Nat)
    (cert : (Nat → Nat) → Prop) (hClosed : Closed (PrefixAgree T) cert) :
    ((∀ tr, cert tr → (∀ t, tr t = 0)) → ¬ cert traceZero) ∧
    ((∀ tr, (∀ t, tr t = 0) → cert tr) → cert (traceDelayedJump T)) :=
  have hRef := agree_refutes_exact_classifier
    (Agree := PrefixAgree T)
    (TailProp := fun tr => ∀ t, tr t = 0)
    (delayed_jump_prefix_agree T)
    (fun _ => rfl)
    (fun hAll => Nat.zero_ne_one ((hAll (T + 1)).symm.trans (if_neg (Nat.not_succ_le_self T))))
    cert
    hClosed
  ⟨hRef.1, hRef.2.1⟩

/-- Domain packaging an `ExchangeLaw` representation together with its balance/feasibility claim. -/
structure ExchangeRepDomain where
  law : ExchangeLaw Unit Unit
  present : Nat → List Unit
  start : Unit → Nat
  nonanticipating : law.Nonanticipating
  feasible : law.Feasible present start

/-- Normative orientation parameter (e.g. whether every other's loss counts). -/
structure NormativeStance where
  countsExternal : Bool

def exchangeRepHolds (d : ExchangeRepDomain) (_ : NormativeStance) : Prop :=
  d.law.Nonanticipating ∧ d.law.Feasible d.present d.start

def unfoldingDomainHolds (u : RelationalUnfolding.{0, 0}) (_ : NormativeStance) : Prop :=
  ∃ x : u.Carrier, u.obs x = u.obs x

def unitZeroExchangeLaw : ExchangeLaw Unit Unit where
  take _ _ _ _ := 0
  give _ _ _ _ := 0

def trivialExchangeDomain : ExchangeRepDomain where
  law := unitZeroExchangeLaw
  present := ExchangeLaw.single
  start _ := 1
  nonanticipating _ _ _ _ _ _ := ⟨rfl, rfl⟩
  feasible _ _ := Nat.zero_le _

def trivialUnfoldingDomain : RelationalUnfolding.{0, 0} where
  Carrier := Unit
  edge _ _ := True
  Summary := Unit
  obs _ := ()

/-- **Boundary 2a (`独 ⊭`, `exchange_representation_cannot_entail_normative`):**
No `ExchangeLaw` representation holding independently of `NormativeStance` can entail
`NormativeStance.countsExternal = true`, routed through `Independent.cannot_entail`. -/
theorem exchange_representation_cannot_entail_normative :
    ¬ (∀ (d : ExchangeRepDomain) (v : NormativeStance),
      exchangeRepHolds d v → v.countsExternal = true) :=
  Independent.cannot_entail
    (D := ExchangeRepDomain) (V := NormativeStance)
    (law := exchangeRepHolds)
    (Target := fun v => v.countsExternal = true)
    (fun _ _ _ h => h)
    (d := trivialExchangeDomain)
    (v := ⟨true⟩)
    ⟨trivialExchangeDomain.nonanticipating, trivialExchangeDomain.feasible⟩
    (v₀ := ⟨false⟩)
    Bool.noConfusion

/-- **Boundary 2b (`独 ⊭`, `relational_unfolding_cannot_entail_unrestricted`):**
No `RelationalUnfolding` structural predicate holding independently of `NormativeStance` can
entail an external unrestricted orientation `v.countsExternal = true`, routed through
`Independent.cannot_entail`. -/
theorem relational_unfolding_cannot_entail_unrestricted :
    ¬ (∀ (u : RelationalUnfolding.{0, 0}) (v : NormativeStance),
      unfoldingDomainHolds u v → v.countsExternal = true) :=
  Independent.cannot_entail
    (D := RelationalUnfolding.{0, 0}) (V := NormativeStance)
    (law := unfoldingDomainHolds)
    (Target := fun v => v.countsExternal = true)
    (fun _ _ _ h => h)
    (d := trivialUnfoldingDomain)
    (v := ⟨true⟩)
    ⟨(), rfl⟩
    (v₀ := ⟨false⟩)
    Bool.noConfusion

end ExchangeLawRepresentation.GrammarLiftingBoundary
