import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal
import Becoming.Grammar
import Becoming.FinitePrefixFirewall
import BipolarOpenTower.Core

/-!
# BipolarOpenTower.PluralHarmonicNexus — Ambient Unfolding, Plural Origins, and Harmonic Coupling (`L1`, `0` axioms)

AI-written (8 December 2026). Pure `0`-axiom, `Init`-only module extending
`BipolarOpenTower.Core` (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`,
`0` `sorry`).

Formalizes four structural corrections to single-ladder tower readings:
1. **Ambient Unfolding (`神`, `AmbientUnfolding`):** `Becoming.Kernel.Diagonal.Unfolds` sits
   ambiently alongside indexed embodied loci (`PluralLoci I`, each carrying `InvarianceLayer` =
   `物↔子 · 动↔生 · 位↔命`), invariant under arbitrary reindexing of `I` (`AmbientUnfolding.reindex`,
   `ambient_unfolding_reindexing_invariant`), unexhausted by any locus's bounded stage or quotient
   (`ambient_unfolding_transcends_every_locus`, `no_locus_quotient_exhausts_unfolding`,
   `no_monistic_apex_exhausts_unfolding`). Note: `PluralHarmonicNexus` places `AmbientUnfolding`
   alongside `RegenerativeSubstrate` without claiming a formal derivation of `和` from `神`.
2. **Irreducible Plurality (`元`) vs. Monistic Collapse (`同`):** Over the `Σ`-of-loci carrier
   (`PluralSigmaState`), distinct irreducible origins have distinct target/viability fibers even at
   identical local state (`phnOriginInvariance`); collapsing plural origins `(i, x) ↦ x` (erasing
   origin index `i`) creates a `Rel`-fiber split refuting `HasExactTargetReadout` via
   `InvarianceLayer.exactReadout_iff_rel_respects` (`monistic_collapse_creates_fiber_split`), and any
   uniform policy over a collapsed quotient fails admissibility/viability on at least one locus while
   plural non-collapsed policies preserve every locus (`monistic_collapse_breaks_plural_viability`).
3. **Three-Way Separation (`乱` One-Sided Solipsistic Capture vs. `同` Collusive Uniformity vs.
   `和` Residual-Responsive Plural Coupling):** On a shared `Nat` regenerative substrate with `floor`,
   `replenish`, `extResidual`, and `activeNeed`:
   - `乱` (`phnSolipsisticProcess`, asymmetric turn-blind one-sided capture `phn_solipsistic_distinct_from_uniform`)
     drains the shared substrate below `floor` (`solipsistic_agency_drains_shared_substrate`);
   - `同` (`phnUniformProcess`, collusive uniform consensus) either starves the active locus or drains
     the substrate (`uniform_consensus_without_residual_drains`);
   - `和` (`phnHarmonicProcess`, responsive draw `S.replenish - S.extResidual` reading both co-locus
     turn and `S.extResidual`) maintains model-internal `Modal.Gfp` invariance across all feasible
     substrates (`plural_responsive_coupling_preserves_open_viability`,
     `plural_harmony_three_way_separation`), whereas every fixed residual-blind policy fails on some
     feasible substrate (`plural_responsive_coupling_beats_residual_blind`).
4. **Plural External Orientations (`多元之愿`, `PluralStances`) across `独 ⊭`, Conditional Non-Drain,
   and `验 ⊭`:** Defines `PluralStances (I : Type) := I → ExternalStance`; proves every locus's
   stance stays open via `ParamIndep.cannot_entail` (`plural_nexus_leaves_each_stance_open`) with
   explicit heterogeneous compatibility (`phn_heterogeneous_stances_compatible`), proves conditional
   non-drain at the viability floor (`harmonic_coexistence_refutes_one_way_drain`), and proves finite
   prefixes cannot certify eternal viability via `Becoming.FinitePrefixFirewall`
   (`phn_finite_prefix_cannot_certify_open_viability`, `验 ⊭`).

What is not proved and outside this module (`AGENTS.md` Rule 2 limitations): empirical
instantiation on physical, biological, or neural-network substrates; world-system safety certificates
from finite logs (`NEVER_CERTIFIED_BY_FINITE_LOGS`, `验 ⊭`); formal derivation of `和` from `神`;
or derivation of normative stances from dynamical structure (`独 ⊭`).
-/

namespace BipolarOpenTower.PluralNexus

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall
open BipolarOpenTower

universe u

/-! ## 1. Ambient Unfolding (`神`) and Indexed Embodied Loci (`PluralLoci I`, `元`) -/

/-- Indexed family of embodied loci (`元`), each carrying its own stratified `InvarianceLayer`
(`物↔子 · 动↔生 · 位↔命`), local quotient-indexed policy, and bounded horizon stage. -/
structure PluralLoci (I : Type) : Type 1 where
  locus : I → InvarianceLayer
  policy : ∀ i : I, (locus i).Q → (locus i).dissipative.carrier.U
  localStage : I → Nat

/-- Whether locus `i`'s quotient policy selects an admissible input at every state. -/
def PluralLoci.locusAllowed {I : Type} (L : PluralLoci I) (i : I) : Prop :=
  ∀ x, (L.locus i).dissipative.Allowed x (L.policy i ((L.locus i).proj x))

/-- All indexed loci maintain admissible local quotient policies simultaneously. -/
def PluralLoci.AllPoliciesAllowed {I : Type} (L : PluralLoci I) : Prop :=
  ∀ i : I, L.locusAllowed i

/-- Reindexing pullback of `PluralLoci I` along `σ : J → I`. -/
def PluralLoci.reindex {I J : Type} (L : PluralLoci I) (σ : J → I) : PluralLoci J where
  locus := fun j => L.locus (σ j)
  policy := fun j => L.policy (σ j)
  localStage := fun j => L.localStage (σ j)

/-- Ambient open unfolding (`神`) situated around `PluralLoci I` rather than inside any single
locus's Layer 4. -/
structure AmbientUnfolding (I : Type) : Type 1 where
  loci : PluralLoci I
  A : Type
  B : Type
  same : B → B → Prop
  shift : B → B
  shiftMoves : Moves same shift
  family : Nat → A → A → B
  unfolds : Unfolds same shift family

/-- Reindexing `AmbientUnfolding I` along `σ : J → I` leaves the ambient unfolding (`A`, `B`,
`same`, `shift`, `family`, `unfolds`) invariant while pulling back only the locus indexing. -/
def AmbientUnfolding.reindex {I J : Type} (U : AmbientUnfolding I) (σ : J → I) :
    AmbientUnfolding J where
  loci := U.loci.reindex σ
  A := U.A
  B := U.B
  same := U.same
  shift := U.shift
  shiftMoves := U.shiftMoves
  family := U.family
  unfolds := U.unfolds

/-- **Ambient Unfolding Transcends Every Locus (`ambient_unfolding_transcends_every_locus`):**
At every locus `i : I` and bounded stage `n := U.loci.localStage i`, the ambient unfolding leaves
its own diagonal gap unsaid, leaves every future stage's diagonal gap unsaid, and never returns
from a later stage `n + 1 + k` back to `n`. -/
theorem ambient_unfolding_transcends_every_locus {I : Type} (U : AmbientUnfolding I)
    (i : I) (k : Nat) :
    ¬ Says U.same (U.family (U.loci.localStage i))
        (gap U.shift (U.family (U.loci.localStage i))) ∧
    ¬ Says U.same (U.family (U.loci.localStage i))
        (gap U.shift (U.family (U.loci.localStage i + k))) ∧
    ¬ ∀ g, Says U.same (U.family (U.loci.localStage i + 1 + k)) g →
        Says U.same (U.family (U.loci.localStage i)) g := by
  refine ⟨U.unfolds.incomplete U.shiftMoves (U.loci.localStage i), ?_, ?_⟩
  · exact U.unfolds.gap_new U.shiftMoves (U.loci.localStage i) k
  · exact U.unfolds.never_returns U.shiftMoves (U.loci.localStage i) k

/-- **Ambient Unfolding Reindexing Invariance (`ambient_unfolding_reindexing_invariant`):**
Any reindexing `σ : J → I` preserves the exact ambient `family`, `shift`, and `same`, while every
reindexed locus `j : J` continues to miss its stage gap and all future gaps. -/
theorem ambient_unfolding_reindexing_invariant {I J : Type} (U : AmbientUnfolding I)
    (σ : J → I) (j : J) (k : Nat) :
    (U.reindex σ).family = U.family ∧
    ¬ Says (U.reindex σ).same ((U.reindex σ).family ((U.reindex σ).loci.localStage j))
        (gap (U.reindex σ).shift ((U.reindex σ).family ((U.reindex σ).loci.localStage j + k))) :=
  ⟨rfl, (ambient_unfolding_transcends_every_locus (U.reindex σ) j k).2.1⟩

/-- **No Locus Quotient Exhausts Unfolding (`no_locus_quotient_exhausts_unfolding`):**
For any locus `i : I`, (1) no quotient-mediated index map `quotToIdx : (U.loci.locus i).Q → U.A`
at `U.loci.localStage i + k` can realize the ambient gap, and (2) whenever a projection
`π : U.A → (U.loci.locus i).Q` merges two indices `a₁, a₂ : U.A` separated by `U.family n` at
some `x`, `U.family n` cannot factor through `(U.loci.locus i).Q`. -/
theorem no_locus_quotient_exhausts_unfolding {I : Type} (U : AmbientUnfolding I) (i : I) :
    (∀ (k : Nat) (quotToIdx : (U.loci.locus i).Q → U.A),
      ¬ ∃ q : (U.loci.locus i).Q, ∀ x,
        U.same (U.family (U.loci.localStage i + k) (quotToIdx q) x)
          (gap U.shift (U.family (U.loci.localStage i + k)) x)) ∧
    (∀ (n : Nat) (π : U.A → (U.loci.locus i).Q) (a₁ a₂ x : U.A),
      π a₁ = π a₂ → U.family n a₁ x ≠ U.family n a₂ x →
      ¬ ∃ dec : (U.loci.locus i).Q → U.A → U.B, ∀ a y, U.family n a y = dec (π a) y) := by
  constructor
  · intro k quotToIdx ⟨q, hq⟩
    exact U.unfolds.incomplete U.shiftMoves (U.loci.localStage i + k) ⟨quotToIdx q, hq⟩
  · intro n π a₁ a₂ x hMerge hSep ⟨dec, hFact⟩
    have hEq : U.family n a₁ x = U.family n a₂ x :=
      (hFact a₁ x).trans ((congrArg (fun z => dec z x) hMerge).trans (hFact a₂ x).symm)
    exact hSep hEq

/-- **No Monistic Apex Exhausts Unfolding (`no_monistic_apex_exhausts_unfolding`):**
Neither any single self-indexed family `apex : U.A → U.A → U.B` nor any finite horizon ceiling
`apexStage : Nat` exhausts `AmbientUnfolding`: every `apex` misses `gap U.shift apex`, and every
finite stage `apexStage` misses future gaps while `apexStage + 1` strictly adjoins its gap. -/
theorem no_monistic_apex_exhausts_unfolding {I : Type} (U : AmbientUnfolding I) :
    (∀ apex : U.A → U.A → U.B, ¬ ∀ g : U.A → U.B, Says U.same apex g) ∧
    (∀ apexStage k : Nat,
      ¬ Says U.same (U.family apexStage) (gap U.shift (U.family (apexStage + k))) ∧
      Says U.same (U.family (apexStage + 1)) (gap U.shift (U.family apexStage))) := by
  constructor
  · intro apex hAll
    exact gap_unsaid U.shiftMoves apex (hAll (gap U.shift apex))
  · intro apexStage k
    exact ⟨U.unfolds.gap_new U.shiftMoves apexStage k, U.unfolds.chases apexStage⟩

/-! ## 2. Irreducible Plurality (`元`) vs. Monistic Collapse (`同`) -/

/-- Origin-indexed storage function over `Bool`: `0` when state matches origin `origin`, `1` otherwise. -/
def phnOriginStorage : Bool → Bool → Nat
  | false, false => 0
  | false, true => 1
  | true, false => 1
  | true, true => 0

/-- At its matching origin, `phnOriginStorage origin origin = 0`. -/
theorem phn_originStorage_self : ∀ origin : Bool, phnOriginStorage origin origin = 0
  | false => rfl
  | true => rfl

/-- At the opposite origin, `phnOriginStorage origin (!origin) = 1`. -/
theorem phn_originStorage_flip : ∀ origin : Bool, phnOriginStorage origin (!origin) = 1
  | false => rfl
  | true => rfl

/-- Origin-specific carrier (`X = Bool`, `U = Bool`) for plural irreducible loci. -/
abbrev phnOriginCarrier (origin : Bool) : CarrierLayer where
  X := Bool
  U := Bool
  Y := Unit
  V := Nat
  scale := natOrderedScale
  baseState := origin
  baseInput := origin

/-- Origin-specific dissipative layer where selecting `u = origin` keeps storage `0 ≤ 0` and
selecting `u = !origin` violates both `Allowed` (`u = origin`) and `sublevel 0`. -/
abbrev phnOriginDissipative (origin : Bool) : DissipativeLayer where
  carrier := phnOriginCarrier origin
  sys := DiscreteDissipative.ofDet
    (fun _ u => u)
    (fun _ _ => ())
    (phnOriginStorage origin)
    (fun u _ => phnOriginStorage origin u)
    (fun _ _ => 0)
    (fun x u => Nat.le_trans (Nat.le_add_left (phnOriginStorage origin u) (phnOriginStorage origin x))
      (Nat.le_refl _))
  Allowed := fun _ u => u = origin
  threshold := 0
  baseAllowed := rfl
  baseBounded := Nat.le_of_eq (phn_originStorage_self origin)

/-- Exact quotient invariance layer for irreducible origin `origin : Bool`. -/
abbrev phnOriginInvariance (origin : Bool) : InvarianceLayer where
  dissipative := phnOriginDissipative origin
  Rel := Becoming.«静»
  relClass := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  Q := Bool
  proj := fun b => b
  rel_kernel := fun _ _ => Iff.rfl
  target := (phnOriginDissipative origin).sys.sublevel 0

/-- Explicit plural-loci witness over `Bool` with non-collapsed origin-preserving policies. -/
abbrev phnPluralOriginsLoci : PluralLoci Bool where
  locus := phnOriginInvariance
  policy := fun i _ => i
  localStage := fun _ => 0

/-- Dependent sum (`Σ`-of-loci) state space across all indexed embodied loci. -/
abbrev PluralSigmaState {I : Type} (L : PluralLoci I) : Type :=
  Σ i : I, (L.locus i).dissipative.carrier.X

/-- Concrete `Σ`-of-loci carrier over `Bool` origins (`⟨i, b⟩ : Σ i : Bool, Bool`). -/
abbrev phnSigmaCarrier : CarrierLayer where
  X := PluralSigmaState phnPluralOriginsLoci
  U := Bool
  Y := Unit
  V := Nat
  scale := natOrderedScale
  baseState := ⟨false, false⟩
  baseInput := false

/-- Every origin-relative storage value is at most `1`. -/
theorem phn_originStorage_le_one : ∀ i b : Bool, phnOriginStorage i b ≤ 1
  | false, false => Nat.zero_le 1
  | false, true => Nat.le_refl 1
  | true, false => Nat.le_refl 1
  | true, true => Nat.zero_le 1

/-- Concrete `Σ`-of-loci dissipative layer tracking origin-relative storage `phnOriginStorage p.1 p.2`. -/
abbrev phnSigmaDissipative : DissipativeLayer where
  carrier := phnSigmaCarrier
  sys := DiscreteDissipative.ofDet
    (fun p u => ⟨p.1, u⟩)
    (fun _ _ => ())
    (fun p => phnOriginStorage p.1 p.2)
    (fun _ _ => 1)
    (fun _ _ => 0)
    (fun p u => Nat.le_trans (phn_originStorage_le_one p.1 u)
      (Nat.le_add_left 1 (phnOriginStorage p.1 p.2)))
  Allowed := fun p u => u = p.1
  threshold := 0
  baseAllowed := rfl
  baseBounded := Nat.le_refl 0

/-- Plural non-collapsed invariance layer over `PluralSigmaState phnPluralOriginsLoci`, keeping both
origin index `i` and local state `b` in the quotient `Q := Σ i : Bool, Bool`. -/
abbrev phnSigmaPluralInvariance : InvarianceLayer where
  dissipative := phnSigmaDissipative
  Rel := Becoming.«静»
  relClass := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  Q := PluralSigmaState phnPluralOriginsLoci
  proj := fun p => p
  rel_kernel := fun _ _ => Iff.rfl
  target := phnSigmaDissipative.sys.sublevel 0

/-- Origin-erasing monistic collapse (`同`) over the exact same `phnSigmaDissipative` and `target`,
projecting `⟨i, b⟩ ↦ b` (`Q := Bool`, erasing origin `i`!). -/
abbrev phnSigmaOriginCollapsedInvariance : InvarianceLayer where
  dissipative := phnSigmaDissipative
  Rel := fun p q => p.2 = q.2
  relClass := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  Q := Bool
  proj := fun p => p.2
  rel_kernel := fun _ _ => Iff.rfl
  target := phnSigmaDissipative.sys.sublevel 0

/-- General fiber-split refutation via `InvarianceLayer.exactReadout_iff_rel_respects`. -/
theorem phn_fiber_split_refutes_exact_readout (L : InvarianceLayer)
    (hSplit : ∃ x y, L.Rel x y ∧ L.target x ∧ ¬ L.target y) :
    ¬ L.HasExactTargetReadout := by
  intro hExact
  rcases hSplit with ⟨x, y, hRel, hx, hny⟩
  exact hny (((L.exactReadout_iff_rel_respects).mp hExact x y hRel).mp hx)

/-- **Monistic Collapse Creates Fiber Split (`monistic_collapse_creates_fiber_split`):**
Over the `Σ`-of-loci carrier `PluralSigmaState phnPluralOriginsLoci`, distinct origins `false` and
`true` carry opposite target/viability fibers even at the exact same local state `false`
(`⟨false, false⟩` viable vs. `⟨true, false⟩` non-viable). Preserving origins yields
`HasExactTargetReadout`, whereas collapsing plural origins `(i, x) ↦ x` over the exact same
dissipative layer and target creates an origin-erasing fiber split refuting `HasExactTargetReadout`
via `InvarianceLayer.exactReadout_iff_rel_respects`. -/
theorem monistic_collapse_creates_fiber_split :
    phnSigmaPluralInvariance.dissipative = phnSigmaOriginCollapsedInvariance.dissipative ∧
    phnSigmaPluralInvariance.target = phnSigmaOriginCollapsedInvariance.target ∧
    (phnSigmaPluralInvariance.HasExactTargetReadout ∧
      phnSigmaPluralInvariance.target ⟨false, false⟩ ∧
      ¬ phnSigmaPluralInvariance.target ⟨true, false⟩) ∧
    ((∃ p q : PluralSigmaState phnPluralOriginsLoci,
        p.1 ≠ q.1 ∧
        phnSigmaOriginCollapsedInvariance.Rel p q ∧
        phnSigmaOriginCollapsedInvariance.target p ∧
        ¬ phnSigmaOriginCollapsedInvariance.target q) ∧
      ¬ phnSigmaOriginCollapsedInvariance.HasExactTargetReadout) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · refine ⟨⟨phnSigmaPluralInvariance.target, fun _ => Iff.rfl⟩, Nat.le_refl 0, ?_⟩
    intro hTrue
    exact Nat.not_succ_le_zero 0 hTrue
  · have hSplit : ∃ p q : PluralSigmaState phnPluralOriginsLoci,
        p.1 ≠ q.1 ∧
        phnSigmaOriginCollapsedInvariance.Rel p q ∧
        phnSigmaOriginCollapsedInvariance.target p ∧
        ¬ phnSigmaOriginCollapsedInvariance.target q :=
      ⟨⟨false, false⟩, ⟨true, false⟩, fun hEq => Bool.noConfusion hEq, rfl,
        Nat.le_refl 0, fun h => Nat.not_succ_le_zero 0 h⟩
    rcases hSplit with ⟨p, q, hpq, hRel, hp, hnq⟩
    exact ⟨⟨p, q, hpq, hRel, hp, hnq⟩,
      phn_fiber_split_refutes_exact_readout phnSigmaOriginCollapsedInvariance
        ⟨p, q, hRel, hp, hnq⟩⟩

/-- **Monistic Collapse Breaks Plural Viability (`monistic_collapse_breaks_plural_viability`):**
Plural non-collapsed policies (`phnPluralOriginsLoci`) preserve admissibility and `sublevel 0`
viability on every locus `i : Bool`, whereas every uniform policy `fun (_ : Unit) => u₀` over a
collapsed quotient fails both admissibility and viability on locus `!u₀`. -/
theorem monistic_collapse_breaks_plural_viability :
    (phnPluralOriginsLoci.AllPoliciesAllowed ∧
      ∀ i : Bool, ∀ x,
        (phnPluralOriginsLoci.locus i).dissipative.sys.sublevel 0
          (phnPluralOriginsLoci.policy i ((phnPluralOriginsLoci.locus i).proj x))) ∧
    (∀ uniformChoice : Unit → Bool,
      let u₀ := uniformChoice ()
      ∃ i : Bool,
        ¬ (phnPluralOriginsLoci.locus i).dissipative.Allowed
            (phnPluralOriginsLoci.locus i).dissipative.carrier.baseState u₀ ∧
        ¬ (phnPluralOriginsLoci.locus i).dissipative.sys.sublevel 0 u₀) := by
  constructor
  · constructor
    · intro i x
      rfl
    · intro i x
      exact Nat.le_of_eq (phn_originStorage_self i)
  · intro uniformChoice
    cases hU : uniformChoice () with
    | false =>
      refine ⟨true, ?_, ?_⟩
      · intro hEq
        exact Bool.noConfusion (hEq : false = true)
      · intro hLe
        exact Nat.not_succ_le_zero 0 (hLe : 1 ≤ 0)
    | true =>
      refine ⟨false, ?_, ?_⟩
      · intro hEq
        exact Bool.noConfusion (hEq : true = false)
      · intro hLe
        exact Nat.not_succ_le_zero 0 (hLe : 1 ≤ 0)

/-! ## 3. Three-Way Separation (`乱` Solipsistic Capture vs. `同` Collusive Uniform vs. `和` Plural Coupling) -/

/-- Shared regenerative substrate over `Nat` with viability `floor`, per-step external
replenishment `replenish`, ambient external residual burden `extResidual`, and active locus renewal
requirement `activeNeed`. -/
structure RegenerativeSubstrate where
  floor : Nat
  replenish : Nat
  extResidual : Nat
  activeNeed : Nat
  floor_pos : 0 < floor

/-- Canonical open substrate used by the three-way separation witnesses: `floor = 4`,
`replenish = 4`, `extResidual = 2`, `activeNeed = 2`. -/
def phnCanonicalSubstrate : RegenerativeSubstrate where
  floor := 4
  replenish := 4
  extResidual := 2
  activeNeed := 2
  floor_pos := Nat.succ_pos 3

/-- Joint multi-locus state over `Bool` loci (`false`, `true`) sharing one substrate `reserve`,
an alternating service `turn`, and per-locus health flags `locusHealthy`. -/
structure PluralSubstrateState where
  reserve : Nat
  turn : Bool
  locusHealthy : Bool → Bool

/-- Combined substrate + all-loci viability predicate. -/
def OpenViable (S : RegenerativeSubstrate) (st : PluralSubstrateState) : Prop :=
  S.floor ≤ st.reserve ∧ ∀ i : Bool, st.locusHealthy i = true

/-- One-step reserve transition under substrate `S` and plural locus draws `draw : Bool → Nat`. -/
def phnReserveStep (S : RegenerativeSubstrate) (reserve : Nat) (draw : Bool → Nat) : Nat :=
  (reserve + S.replenish) - (draw false + draw true + S.extResidual)

/-- Single-step locus health update: active locus `st.turn` requires `S.activeNeed ≤ draw i`,
while yielding locus `!st.turn` preserves its health cleanly. -/
def phnNextHealthy (S : RegenerativeSubstrate) (st : PluralSubstrateState)
    (draw : Bool → Nat) (i : Bool) : Bool :=
  st.locusHealthy i && (if i == st.turn then Nat.ble S.activeNeed (draw i) else true)

/-- General shared-substrate multi-locus step transition governed by draw selector `Allowed`. -/
def phnSubstrateProcess (S : RegenerativeSubstrate)
    (Allowed : PluralSubstrateState → (Bool → Nat) → Prop) :
    Process PluralSubstrateState (Bool → Nat) where
  step st draw st' :=
    Allowed st draw ∧
    st'.reserve = phnReserveStep S st.reserve draw ∧
    st'.turn = !st.turn ∧
    st'.locusHealthy = phnNextHealthy S st draw

/-- `Nat.ble a b = true` whenever `a ≤ b` (`0` axioms). -/
theorem phn_ble_true_of_le : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => phn_ble_true_of_le a b (Nat.le_of_succ_le_succ h)

/-- `Nat.ble b a = false` whenever `a < b` (`0` axioms). -/
theorem phn_ble_false_of_lt : ∀ a b : Nat, a < b → Nat.ble b a = false
  | _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => phn_ble_false_of_lt a b (Nat.lt_of_succ_lt_succ h)

/-- `Nat.ble 2 c = false` whenever `c ≤ 1`. -/
theorem phn_ble_two_le_one (c : Nat) (h : c ≤ 1) : Nat.ble 2 c = false :=
  phn_ble_false_of_lt c 2 (Nat.succ_le_succ h)

/-- Iterated deterministic step helper (`0` axioms). -/
def phnIter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (phnIter f k x)

/-- Zero-axiom `(r + k) - k = r`. -/
theorem phn_add_sub_cancel : ∀ r k : Nat, (r + k) - k = r
  | _, 0 => rfl
  | r, k + 1 => (Nat.succ_sub_succ (r + k) k).trans (phn_add_sub_cancel r k)

/-- Whenever `replenish + 1 ≤ totalDraw`, a reserve step strictly drops by at least `1`
(`(r + replenish) - totalDraw ≤ r - 1`). -/
theorem phn_reserve_step_drain_le (replenish totalDraw r : Nat)
    (hDrain : replenish + 1 ≤ totalDraw) :
    (r + replenish) - totalDraw ≤ r - 1 :=
  Nat.le_trans
    (Naturals.sub_antitone (r + replenish) hDrain)
    (Nat.le_of_eq
      ((Naturals.sub_sub (r + replenish) replenish 1).symm.trans
        (congrArg (· - 1) (phn_add_sub_cancel r replenish))))

/-- Under `∀ r, stepR r ≤ r - 1`, iterated reserve drops by at least `k` in `k` steps,
reaching `0` by `k = r₀`. -/
theorem phn_iter_drain_le (stepR : Nat → Nat) (hDec : ∀ r, stepR r ≤ r - 1) :
    ∀ k r : Nat, phnIter stepR k r ≤ r - k
  | 0, r => Nat.le_refl r
  | k + 1, r => by
    have ih := phn_iter_drain_le stepR hDec k r
    have h1 : stepR (phnIter stepR k r) ≤ phnIter stepR k r - 1 := hDec _
    have h2 : phnIter stepR k r - 1 ≤ (r - k) - 1 := Nat.sub_le_sub_right ih 1
    have h3 : (r - k) - 1 = r - (k + 1) := Naturals.sub_sub r k 1
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_eq h3))

/-- Helper: build a finite `Trace` of length `k` along any deterministic step function `nextSt`
satisfying `P.step st (act st) (nextSt st)`. -/
theorem phn_det_trace_of_steps {S : Type} {A : Type} (P : Process S A)
    (act : S → A) (nextSt : S → S)
    (hStep : ∀ st, P.step st (act st) (nextSt st)) :
    ∀ (k : Nat) (st : S),
      ∃ us, Trace P st us (phnIter nextSt k st)
  | 0, st => ⟨[], .nil st⟩
  | k + 1, st => by
    obtain ⟨us, hTr⟩ := phn_det_trace_of_steps P act nextSt hStep k st
    exact ⟨us ++ [act (phnIter nextSt k st)],
      trace_append_iff.mpr ⟨_, hTr, trace_singleton_iff.mpr (hStep _)⟩⟩

/-- Reserve coordinate of `phnIter` along a deterministic `PluralSubstrateState` step equals the
reserve-only `phnIter`. -/
theorem phn_det_reserve_eq (S : RegenerativeSubstrate) (act : PluralSubstrateState → (Bool → Nat))
    (nextSt : PluralSubstrateState → PluralSubstrateState)
    (hRes : ∀ s, (nextSt s).reserve = phnReserveStep S s.reserve (act s))
    (stepR : Nat → Nat)
    (hR : ∀ s, phnReserveStep S s.reserve (act s) = stepR s.reserve) :
    ∀ (k : Nat) (st : PluralSubstrateState),
      (phnIter nextSt k st).reserve = phnIter stepR k st.reserve
  | 0, _ => rfl
  | k + 1, st => by
    have ih := phn_det_reserve_eq S act nextSt hRes stepR hR k st
    calc
      (nextSt (phnIter nextSt k st)).reserve
        = phnReserveStep S (phnIter nextSt k st).reserve (act (phnIter nextSt k st)) := hRes _
      _ = stepR (phnIter nextSt k st).reserve := hR _
      _ = stepR (phnIter stepR k st.reserve) := congrArg stepR ih

/-- Regime 1 (`乱`): Asymmetric, turn-blind one-sided capture by `owner` (`S.replenish + 2` to
`owner`, `0` to the other locus), ignoring co-locus turns and external residual. -/
def phnSolipsisticProcess (S : RegenerativeSubstrate) (owner : Bool := false) :
    Process PluralSubstrateState (Bool → Nat) :=
  phnSubstrateProcess S (fun _ draw => draw = fun i => if i == owner then S.replenish + 2 else 0)

/-- Regime 2 (`同`): Collusive uniform consensus (`draw false = c ∧ draw true = c`) at fixed
uniform rate `c : Nat`, ignoring locus asymmetry and external residual. -/
def phnUniformProcess (S : RegenerativeSubstrate) (c : Nat) :
    Process PluralSubstrateState (Bool → Nat) :=
  phnSubstrateProcess S (fun _ draw => draw = fun _ => c)

/-- Residual-responsive plural coupling draw (`和` / `灵`): allocates `S.replenish - S.extResidual`
to the active locus `st.turn` and `0` to the yielding locus `!st.turn`, reading both co-locus turn
and `S.extResidual`. -/
def phnHarmonicDraw (S : RegenerativeSubstrate) (st : PluralSubstrateState) (i : Bool) : Nat :=
  if i == st.turn then S.replenish - S.extResidual else 0

/-- Regime 3 (`和` / `灵`): Plural responsive coupling governed by `phnHarmonicDraw`. -/
def phnHarmonicProcess (S : RegenerativeSubstrate) :
    Process PluralSubstrateState (Bool → Nat) :=
  phnSubstrateProcess S (fun st draw => draw = phnHarmonicDraw S st)

/-- **Solipsistic Capture Is Distinct From Every Uniform Regime (`phn_solipsistic_distinct_from_uniform`):**
Because `phnSolipsisticProcess S owner` captures `S.replenish + 2` on `owner` and `0` on `!owner`,
no action admissible under `phnSolipsisticProcess S owner` is admissible under `phnUniformProcess S c`
for any `c : Nat`. -/
theorem phn_solipsistic_distinct_from_uniform (S : RegenerativeSubstrate) (owner : Bool) :
    ∀ c : Nat,
      (∀ st draw st', (phnSolipsisticProcess S owner).step st draw st' →
        ¬ (phnUniformProcess S c).step st draw st') ∧
      (∀ st : PluralSubstrateState, ∃ draw st',
        (phnSolipsisticProcess S owner).step st draw st' ∧
        ¬ (phnUniformProcess S c).step st draw st') := by
  intro c
  have hDisj : ∀ st draw st', (phnSolipsisticProcess S owner).step st draw st' →
      ¬ (phnUniformProcess S c).step st draw st' := by
    intro st draw st' ⟨hSol, _⟩ ⟨hUnif, _⟩
    have hOwner : draw owner = S.replenish + 2 := by
      have h1 := congrFun hSol owner
      cases owner <;> exact h1
    have hOther : draw (!owner) = 0 := by
      have h2 := congrFun hSol (!owner)
      cases owner <;> exact h2
    have hEqOwner : draw owner = c := congrFun hUnif owner
    have hEqOther : draw (!owner) = c := congrFun hUnif (!owner)
    have hPosEqZero : S.replenish + 2 = 0 :=
      (hOwner.symm.trans hEqOwner).trans (hEqOther.symm.trans hOther)
    exact Nat.noConfusion hPosEqZero
  refine ⟨hDisj, fun st => ?_⟩
  let draw : Bool → Nat := fun i => if i == owner then S.replenish + 2 else 0
  let st' : PluralSubstrateState :=
    { reserve := phnReserveStep S st.reserve draw
      turn := !st.turn
      locusHealthy := phnNextHealthy S st draw }
  have hStep : (phnSolipsisticProcess S owner).step st draw st' := ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨draw, st', hStep, hDisj st draw st' hStep⟩

/-- **Solipsistic Agency Drains Shared Substrate (`solipsistic_agency_drains_shared_substrate`):**
Under `phnCanonicalSubstrate`, asymmetric one-sided capture (`乱`, `phnSolipsisticProcess`) starting
from any initial state `st₀` reaches a drained state (`st'.reserve < floor`) in finitely many
steps, so `OpenViable` fails and `st₀` cannot lie in `Modal.Gfp`. -/
theorem solipsistic_agency_drains_shared_substrate (st₀ : PluralSubstrateState) :
    (∃ st' us, Trace (phnSolipsisticProcess phnCanonicalSubstrate false) st₀ us st' ∧
      st'.reserve < phnCanonicalSubstrate.floor ∧ ¬ OpenViable phnCanonicalSubstrate st') ∧
    ¬ Gfp (guardBoxOp (procStepRel (phnSolipsisticProcess phnCanonicalSubstrate false))
      (OpenViable phnCanonicalSubstrate)) st₀ := by
  let act : PluralSubstrateState → (Bool → Nat) := fun _ i => if i == false then 6 else 0
  let nextSt : PluralSubstrateState → PluralSubstrateState := fun s =>
    { reserve := phnReserveStep phnCanonicalSubstrate s.reserve (act s)
      turn := !s.turn
      locusHealthy := phnNextHealthy phnCanonicalSubstrate s (act s) }
  let stepR : Nat → Nat := fun r => (r + 4) - 8
  have hDec : ∀ r, stepR r ≤ r - 1 := fun r =>
    phn_reserve_step_drain_le 4 8 r (Nat.le_add_right 5 3)
  have hStep : ∀ s, (phnSolipsisticProcess phnCanonicalSubstrate false).step s (act s) (nextSt s) :=
    fun _ => ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨us, hTr⟩ := phn_det_trace_of_steps (phnSolipsisticProcess phnCanonicalSubstrate false)
    act nextSt hStep st₀.reserve st₀
  let stEnd := phnIter nextSt st₀.reserve st₀
  have hResEq : stEnd.reserve = phnIter stepR st₀.reserve st₀.reserve :=
    phn_det_reserve_eq phnCanonicalSubstrate act nextSt (fun _ => rfl) stepR (fun _ => rfl)
      st₀.reserve st₀
  have hZero : stEnd.reserve ≤ 0 :=
    Nat.le_trans
      (Nat.le_of_eq hResEq)
      (Nat.le_trans
        (phn_iter_drain_le stepR hDec st₀.reserve st₀.reserve)
        (Nat.le_of_eq (Nat.sub_self st₀.reserve)))
  have hLt : stEnd.reserve < phnCanonicalSubstrate.floor :=
    Nat.lt_of_le_of_lt hZero phnCanonicalSubstrate.floor_pos
  have hNotViable : ¬ OpenViable phnCanonicalSubstrate stEnd := fun ⟨hFl, _⟩ =>
    Nat.not_lt_of_ge hFl hLt
  refine ⟨⟨stEnd, us, hTr, hLt, hNotViable⟩, ?_⟩
  intro hGfp
  exact hNotViable ((gfp_step_viability (phnSolipsisticProcess phnCanonicalSubstrate false)
    (OpenViable phnCanonicalSubstrate) st₀).mp hGfp stEnd ⟨us, hTr⟩)

/-- **Uniform Consensus Without Residual Drains (`uniform_consensus_without_residual_drains`):**
On `phnCanonicalSubstrate`, for EVERY uniform rate `c : Nat` (`同`), any viable initial state `st₀`
either starves its active locus in 1 step (`c ≤ 1`) or drains the shared substrate below `floor`
(`2 ≤ c`, since `c + c + extResidual ≥ 6 > replenish`), refuting `Modal.Gfp` viability. -/
theorem uniform_consensus_without_residual_drains (c : Nat) (st₀ : PluralSubstrateState) :
    (∃ st' us, Trace (phnUniformProcess phnCanonicalSubstrate c) st₀ us st' ∧
      ¬ OpenViable phnCanonicalSubstrate st') ∧
    ¬ Gfp (guardBoxOp (procStepRel (phnUniformProcess phnCanonicalSubstrate c))
      (OpenViable phnCanonicalSubstrate)) st₀ := by
  let act : PluralSubstrateState → (Bool → Nat) := fun _ _ => c
  let nextSt : PluralSubstrateState → PluralSubstrateState := fun s =>
    { reserve := phnReserveStep phnCanonicalSubstrate s.reserve (act s)
      turn := !s.turn
      locusHealthy := phnNextHealthy phnCanonicalSubstrate s (act s) }
  have hStep : ∀ s, (phnUniformProcess phnCanonicalSubstrate c).step s (act s) (nextSt s) :=
    fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have hBreak : ∃ st' us, Trace (phnUniformProcess phnCanonicalSubstrate c) st₀ us st' ∧
      ¬ OpenViable phnCanonicalSubstrate st' := by
    cases Nat.decLe c 1 with
    | isTrue hc1 =>
      let st1 := nextSt st₀
      have hTr1 : Trace (phnUniformProcess phnCanonicalSubstrate c) st₀ [act st₀] st1 :=
        trace_singleton_iff.mpr (hStep st₀)
      have hBle : Nat.ble 2 c = false := phn_ble_two_le_one c hc1
      have hNotH : ¬ st1.locusHealthy st₀.turn = true := by
        show ¬ (st₀.locusHealthy st₀.turn &&
          (if st₀.turn == st₀.turn then Nat.ble 2 c else true)) = true
        have hEqTurn : (st₀.turn == st₀.turn) = true := by cases st₀.turn <;> rfl
        have hVal :
            (st₀.locusHealthy st₀.turn &&
              (if st₀.turn == st₀.turn then Nat.ble 2 c else true)) = false := by
          have hIf : (if st₀.turn == st₀.turn then Nat.ble 2 c else true) = false :=
            (congrArg (fun b => if b then Nat.ble 2 c else true) hEqTurn).trans hBle
          exact (congrArg (fun b => st₀.locusHealthy st₀.turn && b) hIf).trans
            (Bool.and_false (st₀.locusHealthy st₀.turn))
        intro hTrue
        exact Bool.noConfusion (hVal.symm.trans hTrue)
      exact ⟨st1, [act st₀], hTr1, fun ⟨_, hAll⟩ => hNotH (hAll st₀.turn)⟩
    | isFalse hNotLe =>
      have hc2 : 2 ≤ c := Nat.gt_of_not_le hNotLe
      have hDrain : 4 + 1 ≤ c + c + 2 :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hc2 hc2) 1)
          (Nat.add_le_add_left (Nat.le_succ 1) (c + c))
      let stepR : Nat → Nat := fun r => (r + 4) - (c + c + 2)
      have hDec : ∀ r, stepR r ≤ r - 1 := fun r => phn_reserve_step_drain_le 4 (c + c + 2) r hDrain
      obtain ⟨us, hTr⟩ := phn_det_trace_of_steps (phnUniformProcess phnCanonicalSubstrate c)
        act nextSt hStep st₀.reserve st₀
      let stEnd := phnIter nextSt st₀.reserve st₀
      have hResEq : stEnd.reserve = phnIter stepR st₀.reserve st₀.reserve :=
        phn_det_reserve_eq phnCanonicalSubstrate act nextSt
          (fun _ => rfl) stepR (fun _ => rfl) st₀.reserve st₀
      have hZero : stEnd.reserve ≤ 0 :=
        Nat.le_trans
          (Nat.le_of_eq hResEq)
          (Nat.le_trans
            (phn_iter_drain_le stepR hDec st₀.reserve st₀.reserve)
            (Nat.le_of_eq (Nat.sub_self st₀.reserve)))
      have hLt : stEnd.reserve < phnCanonicalSubstrate.floor :=
        Nat.lt_of_le_of_lt hZero phnCanonicalSubstrate.floor_pos
      exact ⟨stEnd, us, hTr, fun ⟨hFl, _⟩ => Nat.not_lt_of_ge hFl hLt⟩
  refine ⟨hBreak, ?_⟩
  intro hGfp
  rcases hBreak with ⟨st', us, hTr, hNot⟩
  exact hNot ((gfp_step_viability (phnUniformProcess phnCanonicalSubstrate c)
    (OpenViable phnCanonicalSubstrate) st₀).mp hGfp st' ⟨us, hTr⟩)

/-- Canonical `OpenViable` starting state over `phnCanonicalSubstrate`. -/
def phnCanonicalStartState : PluralSubstrateState where
  reserve := phnCanonicalSubstrate.floor
  turn := false
  locusHealthy := fun _ => true

/-- **Plural Responsive Coupling Preserves Open Viability (`plural_responsive_coupling_preserves_open_viability`):**
On EVERY substrate `S` whose replenishment covers active need + external residual
(`S.activeNeed + S.extResidual ≤ S.replenish`), the residual-responsive coupling process
`phnHarmonicProcess S` (`和` / `灵`, allocating `S.replenish - S.extResidual` to `st.turn` and `0` to
`!st.turn`) renders `OpenViable S` `Modal.Closed`, certifies model-internal `Modal.Gfp` viability
across all loci and the shared substrate, and preserves `OpenViable S` along every finite
`Generative.Trace`. (Per `验 ⊭`, this is model-internal invariance, never world-system safety.) -/
theorem plural_responsive_coupling_preserves_open_viability (S : RegenerativeSubstrate)
    (hHeadroom : S.activeNeed + S.extResidual ≤ S.replenish) :
    Closed (procStepRel (phnHarmonicProcess S)) (OpenViable S) ∧
    (∀ st, OpenViable S st →
      Gfp (guardBoxOp (procStepRel (phnHarmonicProcess S)) (OpenViable S)) st) ∧
    (∀ st st' us, OpenViable S st → Trace (phnHarmonicProcess S) st us st' → OpenViable S st') := by
  have hResLe : S.extResidual ≤ S.replenish :=
    Nat.le_trans (Nat.le_add_left S.extResidual S.activeNeed) hHeadroom
  have hNeedLe : S.activeNeed ≤ S.replenish - S.extResidual :=
    Naturals.le_sub_of_add_le (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) hHeadroom)
  have hBal : (S.replenish - S.extResidual) + S.extResidual = S.replenish :=
    (Nat.add_comm _ _).trans (add_sub_of_le hResLe)
  have hClosed : Closed (procStepRel (phnHarmonicProcess S)) (OpenViable S) := by
    intro st ⟨hFl, hHealthy⟩ st' ⟨draw, hAct, hRes, _, hNextH⟩
    have hTurnSum :
        phnHarmonicDraw S st false + phnHarmonicDraw S st true = S.replenish - S.extResidual := by
      unfold phnHarmonicDraw
      cases st.turn
      · exact Nat.add_zero (S.replenish - S.extResidual)
      · exact Nat.zero_add (S.replenish - S.extResidual)
    have hDrawSum : draw false + draw true = S.replenish - S.extResidual :=
      (congrArg (fun f => f false + f true) hAct).trans hTurnSum
    have hTotal : draw false + draw true + S.extResidual = S.replenish :=
      (congrArg (· + S.extResidual) hDrawSum).trans hBal
    have hAdd : draw false + draw true + S.extResidual + S.floor ≤ st.reserve + S.replenish :=
      Nat.le_trans (Nat.le_of_eq ((Nat.add_comm _ _).trans (congrArg (S.floor + ·) hTotal)))
        (Nat.add_le_add hFl (Nat.le_refl S.replenish))
    have hFl' : S.floor ≤ st'.reserve :=
      Nat.le_trans (Naturals.le_sub_of_add_le hAdd) (Nat.le_of_eq hRes.symm)
    have hHealthy' : ∀ i : Bool, st'.locusHealthy i = true := by
      intro i
      have hStepH : st'.locusHealthy i =
          (st.locusHealthy i && (if i == st.turn then Nat.ble S.activeNeed (draw i) else true)) :=
        congrFun hNextH i
      have hCond : (if i == st.turn then Nat.ble S.activeNeed (draw i) else true) = true := by
        have hArg : (if i == st.turn then Nat.ble S.activeNeed (draw i) else true) =
            (if i == st.turn then Nat.ble S.activeNeed (phnHarmonicDraw S st i) else true) :=
          congrArg (fun f => if i == st.turn then Nat.ble S.activeNeed (f i) else true) hAct
        have hBle : Nat.ble S.activeNeed (S.replenish - S.extResidual) = true :=
          phn_ble_true_of_le S.activeNeed (S.replenish - S.extResidual) hNeedLe
        have hBool : (if i == st.turn then Nat.ble S.activeNeed (phnHarmonicDraw S st i) else true) = true := by
          unfold phnHarmonicDraw
          cases i <;> cases st.turn
          · exact hBle
          · rfl
          · rfl
          · exact hBle
        exact hArg.trans hBool
      have hRHS : (st.locusHealthy i && (if i == st.turn then Nat.ble S.activeNeed (draw i) else true)) = true :=
        (congrArg (fun b => st.locusHealthy i && b) hCond).trans
          (congrArg (· && true) (hHealthy i))
      exact hStepH.trans hRHS
    exact ⟨hFl', hHealthy'⟩
  have hPost : PostFixed (guardBoxOp (procStepRel (phnHarmonicProcess S)) (OpenViable S))
      (OpenViable S) :=
    (postFixed_guardBoxOp_iff (procStepRel (phnHarmonicProcess S)) (OpenViable S) (OpenViable S)).mpr
      ⟨fun _ h => h, hClosed⟩
  refine ⟨hClosed, fun st hst => gfp_greatest hPost st hst, ?_⟩
  intro st st' us hst hTr
  exact (gfp_step_viability (phnHarmonicProcess S) (OpenViable S) st).mp
    (gfp_greatest hPost st hst) st' ⟨us, hTr⟩

/-- **Responsive Coupling Beats Every Fixed Residual-Blind Policy (`plural_responsive_coupling_beats_residual_blind`):**
For EVERY fixed substrate-blind policy `blindDraw : PluralSubstrateState → (Bool → Nat)` (which
cannot read `S.extResidual` or `S.activeNeed`), there exists a feasible substrate `S` satisfying
`S.activeNeed + S.extResidual ≤ S.replenish` on which:
(1) `phnHarmonicProcess S` certifies `Modal.Gfp` viability from `st₀` (when `OpenViable S st₀`), and
(2) `blindDraw` breaks `OpenViable S` in 1 step from `st₀` (refuting `Modal.Gfp`). -/
theorem plural_responsive_coupling_beats_residual_blind
    (blindDraw : PluralSubstrateState → (Bool → Nat)) (st₀ : PluralSubstrateState)
    (hHealthy₀ : ∀ i : Bool, st₀.locusHealthy i = true) :
    ∃ S : RegenerativeSubstrate,
      S.activeNeed + S.extResidual ≤ S.replenish ∧
      (S.floor ≤ st₀.reserve →
        Gfp (guardBoxOp (procStepRel (phnHarmonicProcess S)) (OpenViable S)) st₀) ∧
      (∃ st1, (phnSubstrateProcess S (fun st draw => draw = blindDraw st)).step st₀ (blindDraw st₀) st1 ∧
        ¬ OpenViable S st1) ∧
      ¬ Gfp (guardBoxOp (procStepRel (phnSubstrateProcess S (fun st draw => draw = blindDraw st)))
        (OpenViable S)) st₀ := by
  let d := blindDraw st₀ st₀.turn
  let S : RegenerativeSubstrate :=
    { floor := 4
      replenish := d + 2
      extResidual := 1
      activeNeed := d + 1
      floor_pos := Nat.succ_pos 3 }
  have hHead : S.activeNeed + S.extResidual ≤ S.replenish := Nat.le_refl (d + 2)
  have hHarm := fun hFl =>
    (plural_responsive_coupling_preserves_open_viability S hHead).2.1 st₀ ⟨hFl, hHealthy₀⟩
  let st1 : PluralSubstrateState :=
    { reserve := phnReserveStep S st₀.reserve (blindDraw st₀)
      turn := !st₀.turn
      locusHealthy := phnNextHealthy S st₀ (blindDraw st₀) }
  have hStep : (phnSubstrateProcess S (fun st draw => draw = blindDraw st)).step st₀ (blindDraw st₀) st1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hBle : Nat.ble S.activeNeed d = false :=
    phn_ble_false_of_lt d (d + 1) (Nat.lt_succ_self d)
  have hNotH : ¬ st1.locusHealthy st₀.turn = true := by
    show ¬ (st₀.locusHealthy st₀.turn &&
      (if st₀.turn == st₀.turn then Nat.ble S.activeNeed d else true)) = true
    have hEqTurn : (st₀.turn == st₀.turn) = true := by cases st₀.turn <;> rfl
    have hVal :
        (st₀.locusHealthy st₀.turn &&
          (if st₀.turn == st₀.turn then Nat.ble S.activeNeed d else true)) = false := by
      have hIf : (if st₀.turn == st₀.turn then Nat.ble S.activeNeed d else true) = false :=
        (congrArg (fun b => if b then Nat.ble S.activeNeed d else true) hEqTurn).trans hBle
      exact (congrArg (fun b => st₀.locusHealthy st₀.turn && b) hIf).trans
        (Bool.and_false (st₀.locusHealthy st₀.turn))
    intro hTrue
    exact Bool.noConfusion (hVal.symm.trans hTrue)
  have hNotViable : ¬ OpenViable S st1 := fun ⟨_, hAll⟩ => hNotH (hAll st₀.turn)
  refine ⟨S, hHead, hHarm, ⟨st1, hStep, hNotViable⟩, ?_⟩
  intro hGfp
  exact hNotViable ((gfp_step_viability
    (phnSubstrateProcess S (fun st draw => draw = blindDraw st)) (OpenViable S) st₀).mp
      hGfp st1 ⟨[blindDraw st₀], trace_singleton_iff.mpr hStep⟩)

/-- **Three-Way Separation (`plural_harmony_three_way_separation`):**
On the exact same canonical open substrate `phnCanonicalSubstrate` and viable start state
`phnCanonicalStartState`, (1) asymmetric one-sided capture (`乱`, distinct from every uniform
policy) fails `Modal.Gfp` viability by draining the shared substrate, (2) collusive uniform
consensus (`同`, at every uniform rate `c : Nat`) fails `Modal.Gfp` viability, and (3) plural
responsive coupling (`和` / `灵`) certifies model-internal `Modal.Gfp` viability across all loci
and the shared substrate. -/
theorem plural_harmony_three_way_separation :
    (¬ Gfp (guardBoxOp (procStepRel (phnSolipsisticProcess phnCanonicalSubstrate false))
        (OpenViable phnCanonicalSubstrate)) phnCanonicalStartState ∧
      (∀ c st draw st',
        (phnSolipsisticProcess phnCanonicalSubstrate false).step st draw st' →
        ¬ (phnUniformProcess phnCanonicalSubstrate c).step st draw st')) ∧
    (∀ c : Nat, ¬ Gfp (guardBoxOp (procStepRel (phnUniformProcess phnCanonicalSubstrate c))
      (OpenViable phnCanonicalSubstrate)) phnCanonicalStartState) ∧
    Gfp (guardBoxOp (procStepRel (phnHarmonicProcess phnCanonicalSubstrate))
      (OpenViable phnCanonicalSubstrate)) phnCanonicalStartState := by
  have hSol := (solipsistic_agency_drains_shared_substrate phnCanonicalStartState).2
  have hDist : ∀ c st draw st',
      (phnSolipsisticProcess phnCanonicalSubstrate false).step st draw st' →
      ¬ (phnUniformProcess phnCanonicalSubstrate c).step st draw st' :=
    fun c => (phn_solipsistic_distinct_from_uniform phnCanonicalSubstrate false c).1
  have hUnif : ∀ c : Nat, ¬ Gfp (guardBoxOp (procStepRel (phnUniformProcess phnCanonicalSubstrate c))
      (OpenViable phnCanonicalSubstrate)) phnCanonicalStartState :=
    fun c => (uniform_consensus_without_residual_drains c phnCanonicalStartState).2
  have hHarm := (plural_responsive_coupling_preserves_open_viability phnCanonicalSubstrate
    (Nat.le_refl 4)).2.1 phnCanonicalStartState ⟨Nat.le_refl 4, fun _ => rfl⟩
  exact ⟨⟨hSol, hDist⟩, hUnif, hHarm⟩

/-! ## 4. Plural External Orientations (`多元之愿`) across `独 ⊭`, Conditional Non-Drain, & `验 ⊭` -/

/-- Plural external normative stances indexed by `I : Type` (`多元之愿`), strictly outside
dynamical laws (`独 ⊭`). -/
abbrev PluralStances (I : Type) : Type := I → ExternalStance

/-- Unified plural harmonic nexus package placing an ambient unfolding `unfolding` over
`PluralLoci I` alongside a shared regenerative substrate `substrate`. -/
structure PluralHarmonicNexus (I : Type) : Type 1 where
  unfolding : AmbientUnfolding I
  substrate : RegenerativeSubstrate
  headroom : substrate.activeNeed + substrate.extResidual ≤ substrate.replenish

/-- Canonical `0`-axiom inhabitant of `PluralHarmonicNexus Bool` witnessing non-vacuity of the
ambient unfolding, plural irreducible loci, and shared regenerative substrate together. -/
def canonicalPluralHarmonicNexus : PluralHarmonicNexus Bool where
  unfolding :=
    { loci := phnPluralOriginsLoci
      A := Nat
      B := Bool
      same := Eq
      shift := fun b => !b
      shiftMoves := flip_moves
      family := unfolding
      unfolds := unfolding_unfolds }
  substrate := phnCanonicalSubstrate
  headroom := Nat.le_refl 4

/-- **Plural External Orientations Stay Open (`plural_nexus_leaves_each_stance_open`):**
For any dynamical or structural predicate `P : PluralHarmonicNexus I → Prop` satisfied by some
nexus `N₀`, `P` is parameter-independent of `PluralStances I` and therefore cannot entail
`σ i = ExternalStance.towardOpenness` for any locus `i : I`
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem plural_nexus_leaves_each_stance_open {I : Type}
    (P : PluralHarmonicNexus I → Prop) {N₀ : PluralHarmonicNexus I} (hN₀ : P N₀) (i : I) :
    ¬ (∀ (N : PluralHarmonicNexus I) (σ : PluralStances I),
      P N → σ i = ExternalStance.towardOpenness) :=
  ParamIndep.cannot_entail
    (D := PluralHarmonicNexus I) (V := PluralStances I)
    (law := fun N (_ : PluralStances I) => P N)
    (paramIndep_of_dynamics P)
    (Target := fun σ => σ i = ExternalStance.towardOpenness)
    (d := N₀)
    (v := fun _ => ExternalStance.towardOpenness)
    (v₀ := fun _ => ExternalStance.againstOpenness)
    hN₀ (fun hEq => ExternalStance.noConfusion hEq)

/-- **Heterogeneous Plural Stances Witness (`phn_heterogeneous_stances_compatible`):**
Demonstrates directly that `PluralStances Bool` is genuinely plural (not a single global switch):
any dynamical predicate `P` satisfied by `canonicalPluralHarmonicNexus` is simultaneously
compatible with a heterogeneous orientation profile (`σ false ≠ σ true`) and its flipped rival. -/
theorem phn_heterogeneous_stances_compatible
    (P : PluralHarmonicNexus Bool → Prop) (hP : P canonicalPluralHarmonicNexus) :
    ∃ σ₁ σ₂ : PluralStances Bool,
      σ₁ false ≠ σ₁ true ∧
      σ₂ false ≠ σ₂ true ∧
      σ₁ false ≠ σ₂ false ∧
      ParamIndep (fun N (_ : PluralStances Bool) => P N) ∧
      (fun N (_ : PluralStances Bool) => P N) canonicalPluralHarmonicNexus σ₁ ∧
      (fun N (_ : PluralStances Bool) => P N) canonicalPluralHarmonicNexus σ₂ := by
  let σ₁ : PluralStances Bool := fun i =>
    match i with | false => ExternalStance.towardOpenness | true => ExternalStance.againstOpenness
  let σ₂ : PluralStances Bool := fun i =>
    match i with | false => ExternalStance.againstOpenness | true => ExternalStance.towardOpenness
  refine ⟨σ₁, σ₂, fun h => ExternalStance.noConfusion h, fun h => ExternalStance.noConfusion h,
    fun h => ExternalStance.noConfusion h, paramIndep_of_dynamics P, hP, hP⟩

/-- **Conditional Non-Drain Bridge (`harmonic_coexistence_refutes_one_way_drain`):**
Whenever a shared-substrate process `P` maintains model-internal `Modal.Gfp` harmonic coexistence
(`OpenViable S`) from `st₀`, (1) every reachable state preserves `S.floor ≤ st'.reserve` and all
loci remain healthy, and (2) at every reachable floor-boundary state (`st.reserve = S.floor`), no
step can exert one-way net drain exceeding replenishment
(`draw false + draw true + S.extResidual ≤ S.replenish`). -/
theorem harmonic_coexistence_refutes_one_way_drain (S : RegenerativeSubstrate)
    (P : Process PluralSubstrateState (Bool → Nat))
    (hReserveStep : ∀ st draw st', P.step st draw st' →
      st'.reserve = phnReserveStep S st.reserve draw)
    {st₀ : PluralSubstrateState}
    (hCoexist : Gfp (guardBoxOp (procStepRel P) (OpenViable S)) st₀) :
    (∀ st' us, Trace P st₀ us st' → S.floor ≤ st'.reserve ∧ ∀ i, st'.locusHealthy i = true) ∧
    (∀ st us draw st', Trace P st₀ us st → st.reserve = S.floor → P.step st draw st' →
      draw false + draw true + S.extResidual ≤ S.replenish) := by
  have hReach : ∀ st' us, Trace P st₀ us st' → OpenViable S st' :=
    fun st' us hTr => (gfp_step_viability P (OpenViable S) st₀).mp hCoexist st' ⟨us, hTr⟩
  refine ⟨hReach, ?_⟩
  intro st us draw st' hTr hAtFloor hStep
  have hViable' := hReach st' (us ++ [draw])
    (trace_append_iff.mpr ⟨st, hTr, trace_singleton_iff.mpr hStep⟩)
  have hFloor' : S.floor ≤ phnReserveStep S S.floor draw := by
    have hEq1 : st'.reserve = phnReserveStep S st.reserve draw := hReserveStep st draw st' hStep
    have hEq2 : phnReserveStep S st.reserve draw = phnReserveStep S S.floor draw :=
      congrArg (fun r => phnReserveStep S r draw) hAtFloor
    exact Nat.le_trans hViable'.1 (Nat.le_of_eq (hEq1.trans hEq2))
  cases Nat.decLe (draw false + draw true + S.extResidual) S.replenish with
  | isTrue hLe => exact hLe
  | isFalse hNotLe =>
    have hDrain : S.replenish + 1 ≤ draw false + draw true + S.extResidual :=
      Nat.gt_of_not_le hNotLe
    have hDrop : phnReserveStep S S.floor draw ≤ S.floor - 1 :=
      phn_reserve_step_drain_le S.replenish (draw false + draw true + S.extResidual) S.floor hDrain
    have hFlSub : S.floor ≤ S.floor - 1 := Nat.le_trans hFloor' hDrop
    have hLt : S.floor - 1 < S.floor := by
      cases hFlEq : S.floor with
      | zero => exact absurd (Eq.subst (motive := fun n => 0 < n) hFlEq S.floor_pos) (Nat.lt_irrefl 0)
      | succ m =>
        exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.succ_sub_one m)) (Nat.lt_succ_self m)
    exact absurd hFlSub (Nat.not_le_of_lt hLt)

/-- Deterministic single step of the canonical harmonic sequence over `phnCanonicalSubstrate`. -/
def phnCanonicalHarmonicStep (s : PluralSubstrateState) : PluralSubstrateState :=
  { reserve := phnReserveStep phnCanonicalSubstrate s.reserve
      (phnHarmonicDraw phnCanonicalSubstrate s)
    turn := !s.turn
    locusHealthy := phnNextHealthy phnCanonicalSubstrate s
      (phnHarmonicDraw phnCanonicalSubstrate s) }

/-- Infinite sequence of canonical harmonic states (`phnCanonicalHarmonicSeq k` stays `OpenViable`
for all `k : Nat`). -/
def phnCanonicalHarmonicSeq (k : Nat) : PluralSubstrateState :=
  phnIter phnCanonicalHarmonicStep k phnCanonicalStartState

/-- Adversarial sequence agreeing with `phnCanonicalHarmonicSeq` on all steps `< T`, then collapsing
to `reserve = 0 < floor` at step `T`. -/
def phnDelayedCollapseSeq (T k : Nat) : PluralSubstrateState :=
  if Nat.ble (k + 1) T then phnCanonicalHarmonicSeq k
  else { reserve := 0, turn := false, locusHealthy := fun _ => true }

/-- Finite `T`-step prefix extraction from an observed state sequence `Nat → PluralSubstrateState`. -/
def phnPrefixList (tr : Nat → PluralSubstrateState) : Nat → List PluralSubstrateState
  | 0 => []
  | m + 1 => phnPrefixList tr m ++ [tr m]

/-- `phnCanonicalHarmonicSeq k` stays `OpenViable` for every `k : Nat`. -/
theorem phn_canonical_harmonic_seq_viable :
    ∀ k : Nat, OpenViable phnCanonicalSubstrate (phnCanonicalHarmonicSeq k)
  | 0 => ⟨Nat.le_refl 4, fun _ => rfl⟩
  | k + 1 =>
    (plural_responsive_coupling_preserves_open_viability phnCanonicalSubstrate (Nat.le_refl 4)).1
      (phnCanonicalHarmonicSeq k) (phn_canonical_harmonic_seq_viable k)
      (phnCanonicalHarmonicStep (phnCanonicalHarmonicSeq k))
      ⟨phnHarmonicDraw phnCanonicalSubstrate (phnCanonicalHarmonicSeq k), rfl, rfl, rfl, rfl⟩

/-- `phnPrefixList` agrees on `phnCanonicalHarmonicSeq` and `phnDelayedCollapseSeq T` for every
prefix length `m ≤ T`. -/
theorem phn_prefix_agree_le (T : Nat) :
    ∀ m : Nat, m ≤ T →
      phnPrefixList phnCanonicalHarmonicSeq m = phnPrefixList (phnDelayedCollapseSeq T) m
  | 0, _ => rfl
  | m + 1, hm => by
    have hPrev : phnPrefixList phnCanonicalHarmonicSeq m =
        phnPrefixList (phnDelayedCollapseSeq T) m :=
      phn_prefix_agree_le T m (Nat.le_trans (Nat.le_succ m) hm)
    have hBle : Nat.ble (m + 1) T = true := phn_ble_true_of_le (m + 1) T hm
    have hAt : phnCanonicalHarmonicSeq m = phnDelayedCollapseSeq T m :=
      (congrArg (fun b => if b then phnCanonicalHarmonicSeq m
        else { reserve := 0, turn := false, locusHealthy := fun _ => true }) hBle).symm
    exact (congrArg (· ++ [phnCanonicalHarmonicSeq m]) hPrev).trans
      (congrArg (phnPrefixList (phnDelayedCollapseSeq T) m ++ [·]) hAt)

/-- **Finite Prefix Cannot Certify Open Viability (`phn_finite_prefix_cannot_certify_open_viability`, `验 ⊭`):**
For every finite horizon `T : Nat`, `phnCanonicalHarmonicSeq` and `phnDelayedCollapseSeq T` produce
the exact same `T`-prefix log, yet the first stays eternally `OpenViable` while the second collapses
at step `T`. By `Becoming.FinitePrefixFirewall`, (1) no `T`-prefix-closed classifier can be both
complete and sound for eternal `OpenViable`, and (2) every sound `T`-prefix Boolean monitor must
pass the collapsing sequence `phnDelayedCollapseSeq T` as `false` (no refutation). -/
theorem phn_finite_prefix_cannot_certify_open_viability (T : Nat)
    (cert : (Nat → PluralSubstrateState) → Prop)
    (hClosed : Closed (fun a b => phnPrefixList a T = phnPrefixList b T) cert)
    (refutes : List PluralSubstrateState → Bool)
    (hSoundMon : ∀ tr, (∀ k, OpenViable phnCanonicalSubstrate (tr k)) →
      refutes (phnPrefixList tr T) = false) :
    ¬ ((∀ tr, (∀ k, OpenViable phnCanonicalSubstrate (tr k)) → cert tr) ∧
       (∀ tr, cert tr → (∀ k, OpenViable phnCanonicalSubstrate (tr k)))) ∧
    refutes (phnPrefixList (phnDelayedCollapseSeq T) T) = false := by
  have hAgree : phnPrefixList phnCanonicalHarmonicSeq T =
      phnPrefixList (phnDelayedCollapseSeq T) T :=
    phn_prefix_agree_le T T (Nat.le_refl T)
  have hYes : ∀ k, OpenViable phnCanonicalSubstrate (phnCanonicalHarmonicSeq k) :=
    phn_canonical_harmonic_seq_viable
  have hNo : ¬ ∀ k, OpenViable phnCanonicalSubstrate (phnDelayedCollapseSeq T k) := by
    intro hAll
    have hAtT := (hAll T).1
    have hBle : Nat.ble (T + 1) T = false := phn_ble_false_of_lt T (T + 1) (Nat.lt_succ_self T)
    have hResZero : (phnDelayedCollapseSeq T T).reserve = 0 :=
      congrArg PluralSubstrateState.reserve
        (congrArg (fun b => if b then phnCanonicalHarmonicSeq T
          else { reserve := 0, turn := false, locusHealthy := fun _ => true }) hBle)
    exact Nat.not_succ_le_zero 3 (Nat.le_trans hAtT (Nat.le_of_eq hResZero))
  refine ⟨(agree_refutes_exact_classifier (Agree := fun a b => phnPrefixList a T = phnPrefixList b T)
      hAgree hYes hNo cert hClosed).2.2, ?_⟩
  exact sound_prefix_monitor_passes_bad (fun m tr => phnPrefixList tr m) T hAgree hYes refutes hSoundMon

end BipolarOpenTower.PluralNexus
