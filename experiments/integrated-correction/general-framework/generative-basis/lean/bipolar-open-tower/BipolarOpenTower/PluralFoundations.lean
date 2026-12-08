import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal
import Becoming.Grammar
import Becoming.FinitePrefixFirewall
import BipolarOpenTower.Core
import BipolarOpenTower.PluralHarmonicNexus

/-!
# BipolarOpenTower.PluralFoundations — Five Plural-Foundations Structural Fixes (`L1`, `0` axioms)

AI-written (8 December 2026). Pure `0`-axiom, `Init`-only module extending
`BipolarOpenTower.Core` and `BipolarOpenTower.PluralHarmonicNexus` (`0` axioms,
`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`).

Formalizes the foundations for the 5 plural-foundations direction fixes (`PHN2`):
1. **Difference Prior to Quotient Equivalence (`phn2_difference_prior_to_quotient_equivalence`):**
   Over a concrete 3-state heterogeneous carrier (`Phn2DiffState`), fine separation admits
   `InvarianceLayer.HasExactTargetReadout`, coarsening into a merging quotient (`同`) destroys
   exact readout via `InvarianceLayer.exactReadout_iff_rel_respects`, and refining back toward
   underlying difference (`异`) restores it.
2. **Irreducible Plurality Exceeds Homogeneous Multiplicity (`phn2_plurality_exceeds_homogeneous_multiplicity`):**
   Constructs a homogeneous count-2 copy pair (`phn2HomogeneousPair`, both members sharing
   identical sensitivity and failing together under shock `!origin`) vs. the heterogeneous 2-origin
   `PluralLoci Bool` system (`phnPluralOriginsLoci`), and proves any homogeneous multiplicity
   `n ≥ 2` collapses under some shock while `phnPluralOriginsLoci` survives every shock.
3. **Plural Sight Without a Common Coarsest Summary (`phn2_plural_sight_without_common_coarsest_summary`):**
   `Init`-only port of `deeper/WisdomResponseStructure.lean`'s `no_coarsest_adequate_description`
   (the 3-state world `Phn2TriWorld`, `phn2ObsA`/`phn2ObsB`, `phn2SafeRoute`, and
   `phn2_common_coarsening_is_constant` directly mirror `leftObservation`/`rightObservation`,
   `assured_route_iff`, `common_coarsening_constant`, and `no_coarsest_adequate_description`, and are
   NOT independent evidence), extended with `phn2_uniform_bool_quotient_splits` and joint
   adequacy of the finer shared cross-reading `phn2CrossRead` (`Bool × Bool` with `phn2CrossResp`).
4. **Recurring Blindness and Shift at Every Stage (`phn2_blindness_and_shift_recur_at_every_stage`):**
   Conditional on any open diagonal unfolding (`Becoming.Kernel.Diagonal.Unfolds`) with
   fixed-point-free `shift`, packages `Unfolds.{gap_new, chases, incomplete, keeps, never_returns}`
   to record that blind gaps and strictly finer stages recur at every stage `n : Nat`.
5. **Public Counterpart Witness (`phn2_public_counterpart_precedes_self_sight`):**
   Constructs toy 2-bit witness `Phn2PublicWorld` where solitary `phn2ObsSelf` admits a `FiberSplit`
   (no closed certificate over `phn2ObsSelf` is both sound and complete), whereas pairing
   `phn2ObsSelf` with the second coordinate `phn2ObsPublic` instantiates
   `Becoming.Kernel.Modal.widening_refines_separates` and admits an exact sound-and-complete readout
   (representing a counterpart resolving a solitary quotient blindspot; neither temporal precedence
   nor multi-agent heterogeneity is formalized inside `Phn2PublicWorld`).
6. **Dual Boundaries (`phn2_plural_foundations_dual_boundaries`):**
   Establishes both finite-prefix non-certification (`验 ⊭` via `Becoming.FinitePrefixFirewall`)
   and stance parameter-independence (`独 ⊭` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`)
   on the plural-foundations constructions.

What is not proved and outside this module (`AGENTS.md` Rule 2 limitations): empirical
instantiation on physical, biological, or neural-network substrates; eternal safety certificates
from finite logs (`验 ⊭`); or derivation of normative stances from dynamical structure (`独 ⊭`).
-/

namespace BipolarOpenTower.PluralFoundations

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall
open BipolarOpenTower
open BipolarOpenTower.PluralNexus

universe u v

/-! ## 1. Difference Prior to Quotient Equivalence (`异` prior to `同`) -/

/-- Three-state heterogeneous carrier distinguishing two viable states (`liveA`, `liveB`) and one
non-viable state (`collapsed`) prior to any quotient boundary. -/
inductive Phn2DiffState : Type where
  | liveA : Phn2DiffState
  | liveB : Phn2DiffState
  | collapsed : Phn2DiffState

/-- Storage measure on `Phn2DiffState`: `0` on `liveA` and `liveB`, `1` on `collapsed`. -/
def phn2DiffStorage : Phn2DiffState → Nat
  | .liveA => 0
  | .liveB => 0
  | .collapsed => 1

/-- Carrier layer over `Phn2DiffState`. -/
abbrev phn2DiffCarrier : CarrierLayer where
  X := Phn2DiffState
  U := Unit
  Y := Unit
  V := Nat
  scale := natOrderedScale
  baseState := .liveA
  baseInput := ()

/-- Dissipative layer over `Phn2DiffState` with viability threshold `0`. -/
abbrev phn2DiffDissipative : DissipativeLayer where
  carrier := phn2DiffCarrier
  sys := DiscreteDissipative.ofDet
    (fun x _ => x)
    (fun _ _ => ())
    phn2DiffStorage
    (fun _ _ => 0)
    (fun _ _ => 0)
    (fun x _ => Nat.le_refl (phn2DiffStorage x + 0))
  Allowed := fun _ _ => True
  threshold := 0
  baseAllowed := trivial
  baseBounded := Nat.le_refl 0

/-- Merging quotient projection (`同`) collapsing `liveA` and `collapsed` to `false` while mapping
`liveB` to `true`. -/
def phn2DiffCoarseProj : Phn2DiffState → Bool
  | .liveA => false
  | .liveB => true
  | .collapsed => false

/-- Exact identity-separated invariance layer (`异`) over `phn2DiffDissipative`. -/
abbrev phn2DiffFineInvariance : InvarianceLayer where
  dissipative := phn2DiffDissipative
  Rel := Becoming.«静»
  relClass := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  Q := Phn2DiffState
  proj := fun x => x
  rel_kernel := fun _ _ => Iff.rfl
  target := phn2DiffDissipative.sys.sublevel 0

/-- Merging-quotient invariance layer (`同`) over the exact same `phn2DiffDissipative` and `target`. -/
abbrev phn2DiffCoarseInvariance : InvarianceLayer where
  dissipative := phn2DiffDissipative
  Rel := fun x y => phn2DiffCoarseProj x = phn2DiffCoarseProj y
  relClass := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  Q := Bool
  proj := phn2DiffCoarseProj
  rel_kernel := fun _ _ => Iff.rfl
  target := phn2DiffDissipative.sys.sublevel 0

/-- Merging a target-splitting pair in an `InvarianceLayer` destroys `HasExactTargetReadout` via
`InvarianceLayer.exactReadout_iff_rel_respects`. -/
theorem phn2_coarsening_breaks_exact_readout (I : InvarianceLayer)
    {x y : I.dissipative.carrier.X}
    (hMerge : I.Rel x y) (hx : I.target x) (hny : ¬ I.target y) :
    ¬ I.HasExactTargetReadout := by
  intro hExact
  exact hny (((I.exactReadout_iff_rel_respects).mp hExact x y hMerge).mp hx)

/-- **Difference Prior to Quotient Equivalence (`phn2_difference_prior_to_quotient_equivalence`):**
Over `Phn2DiffState` (with distinct states `liveA`, `liveB`, `collapsed` prior to any quotient):
(1) fine identity separation `phn2DiffFineInvariance` refines `phn2DiffCoarseInvariance` and admits
`HasExactTargetReadout`,
(2) coarsening into `phn2DiffCoarseInvariance` (`同`) merges `liveA` and `collapsed` and destroys
`HasExactTargetReadout` via `InvarianceLayer.exactReadout_iff_rel_respects`, and
(3) refining back over `phn2DiffDissipative` to a relation respecting target difference (honestly
re-witnessed by `phn2DiffFineInvariance`, the unique relation on 3 states refining
`phn2DiffCoarseInvariance` while separating `liveA` from `collapsed`) recovers
`HasExactTargetReadout`. -/
theorem phn2_difference_prior_to_quotient_equivalence :
    (Phn2DiffState.liveA ≠ Phn2DiffState.liveB ∧
     Phn2DiffState.liveA ≠ Phn2DiffState.collapsed ∧
     Phn2DiffState.liveB ≠ Phn2DiffState.collapsed) ∧
    (phn2DiffFineInvariance.HasExactTargetReadout ∧
      (∀ x y, phn2DiffFineInvariance.Rel x y → phn2DiffCoarseInvariance.Rel x y) ∧
      ¬ phn2DiffCoarseInvariance.HasExactTargetReadout) ∧
    (∃ (Rel_ref : Becoming.«际» phn2DiffDissipative.carrier.X)
       (relClass_ref : Becoming.«类» Rel_ref)
       (Q_ref : Type) (proj_ref : phn2DiffDissipative.carrier.X → Q_ref)
       (rel_kernel_ref : ∀ x y, Rel_ref x y ↔ proj_ref x = proj_ref y),
       let I_ref : InvarianceLayer :=
         { dissipative := phn2DiffDissipative
           Rel := Rel_ref
           relClass := relClass_ref
           Q := Q_ref
           proj := proj_ref
           rel_kernel := rel_kernel_ref
           target := phn2DiffDissipative.sys.sublevel 0 }
       (∀ x y, I_ref.Rel x y → phn2DiffCoarseInvariance.Rel x y) ∧
       (∃ x y, phn2DiffCoarseInvariance.Rel x y ∧ ¬ I_ref.Rel x y) ∧
       I_ref.HasExactTargetReadout) := by
  have hDistinct : Phn2DiffState.liveA ≠ Phn2DiffState.liveB ∧
      Phn2DiffState.liveA ≠ Phn2DiffState.collapsed ∧
      Phn2DiffState.liveB ≠ Phn2DiffState.collapsed := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact Phn2DiffState.noConfusion h
    · intro h; exact Phn2DiffState.noConfusion h
    · intro h; exact Phn2DiffState.noConfusion h
  have hFineExact : phn2DiffFineInvariance.HasExactTargetReadout :=
    ⟨phn2DiffFineInvariance.target, fun _ => Iff.rfl⟩
  have hCoarsen : ∀ x y, phn2DiffFineInvariance.Rel x y → phn2DiffCoarseInvariance.Rel x y :=
    fun _ _ hEq => congrArg phn2DiffCoarseProj hEq
  have hCoarseBlind : ¬ phn2DiffCoarseInvariance.HasExactTargetReadout :=
    phn2_coarsening_breaks_exact_readout phn2DiffCoarseInvariance
      (x := Phn2DiffState.liveA) (y := Phn2DiffState.collapsed)
      rfl (Nat.le_refl 0) (fun h => Nat.not_succ_le_zero 0 h)
  have hRefined : ∃ (Rel_ref : Becoming.«际» phn2DiffDissipative.carrier.X)
      (relClass_ref : Becoming.«类» Rel_ref)
      (Q_ref : Type) (proj_ref : phn2DiffDissipative.carrier.X → Q_ref)
      (rel_kernel_ref : ∀ x y, Rel_ref x y ↔ proj_ref x = proj_ref y),
      let I_ref : InvarianceLayer :=
        { dissipative := phn2DiffDissipative
          Rel := Rel_ref
          relClass := relClass_ref
          Q := Q_ref
          proj := proj_ref
          rel_kernel := rel_kernel_ref
          target := phn2DiffDissipative.sys.sublevel 0 }
      (∀ x y, I_ref.Rel x y → phn2DiffCoarseInvariance.Rel x y) ∧
      (∃ x y, phn2DiffCoarseInvariance.Rel x y ∧ ¬ I_ref.Rel x y) ∧
      I_ref.HasExactTargetReadout :=
    ⟨Becoming.«静»,
      ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩,
      Phn2DiffState,
      fun x => x,
      fun _ _ => Iff.rfl,
      hCoarsen,
      ⟨Phn2DiffState.liveA, Phn2DiffState.collapsed, rfl, fun h => Phn2DiffState.noConfusion h⟩,
      hFineExact⟩
  exact ⟨hDistinct, ⟨hFineExact, hCoarsen, hCoarseBlind⟩, hRefined⟩

/-! ## 2. Complementary 2-Origin Plurality vs. Homogeneous Multiplicity (`≥ 2`) in the Bool Shock Family -/

/-- Whether locus `i` in `L : PluralLoci I` (with `Bool` carrier states) survives external shock
`shock : Bool` inside its dissipative threshold band. -/
def phn2LocusSurvivesShock {I : Type} (L : PluralLoci I)
    (hX : ∀ i, (L.locus i).dissipative.carrier.X = Bool)
    (i : I) (shock : Bool) : Prop :=
  (L.locus i).dissipative.sys.sublevel (L.locus i).dissipative.threshold (cast (hX i).symm shock)

/-- Homogeneous count-2 copy pair over `Bool`: both members (`false` and `true`) carry identical
origin sensitivity `origin`. -/
abbrev phn2HomogeneousPair (origin : Bool) : PluralLoci Bool where
  locus := fun _ => phnOriginInvariance origin
  policy := fun _ _ => origin
  localStage := fun _ => 0

/-- A homogeneous count-2 copy pair has identical loci and fails completely under shock `!origin`. -/
theorem phn2_homogeneous_pair_fails_together (origin : Bool) :
    (phn2HomogeneousPair origin).locus false = (phn2HomogeneousPair origin).locus true ∧
    ∀ i : Bool, ¬ phn2LocusSurvivesShock (phn2HomogeneousPair origin) (fun _ => rfl) i (!origin) := by
  refine ⟨rfl, ?_⟩
  intro _ hSurv
  have hOne : phnOriginStorage origin (!origin) = 1 := phn_originStorage_flip origin
  have hSub : phnOriginStorage origin (!origin) ≤ 0 := hSurv
  have hLe : (1 : Nat) ≤ 0 := Nat.le_trans (Nat.le_of_eq hOne.symm) hSub
  exact Nat.not_succ_le_zero 0 hLe

/-- Any homogeneous `n`-member system (`2 ≤ n`, constant sensitivity across all `Fin n` members)
collapses completely under a single shock `s : Bool`. -/
theorem phn2_homogeneous_multiplicity_collapses_under_shock (n : Nat) (hn : 2 ≤ n)
    (sens : Fin n → Bool) (hHom : ∀ j k : Fin n, sens j = sens k) :
    ∃ s : Bool, ∀ j : Fin n, ¬ (phnOriginDissipative (sens j)).sys.sublevel 0 s := by
  let idx0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn⟩
  refine ⟨!(sens idx0), ?_⟩
  intro j hSurv
  have hEq : sens j = sens idx0 := hHom j idx0
  have hVal : phnOriginStorage (sens j) (!(sens idx0)) = 1 :=
    (congrArg (fun b => phnOriginStorage b (!(sens idx0))) hEq).trans
      (phn_originStorage_flip (sens idx0))
  have hLe : (1 : Nat) ≤ 0 := Nat.le_trans (Nat.le_of_eq hVal.symm) hSurv
  exact Nat.not_succ_le_zero 0 hLe

/-- **Plurality Exceeds Homogeneous Multiplicity in the `phnOriginDissipative` Bool Shock Family:**
Compares a homogeneous count-2 copy pair (`phn2HomogeneousPair false`) against the heterogeneous
2-origin `PluralLoci Bool` system (`phnPluralOriginsLoci`):
(1) both systems have 2 distinct indices (`(false : Bool) ≠ true`), yet `phn2HomogeneousPair false`
collapses completely at shock `true`,
(2) within the `phnOriginDissipative` Bool shock family, any constant-sensitivity `n`-member array
(`2 ≤ n`, where `n ≥ 1` already suffices to pick index `0`) collapses completely at some shock `s : Bool`,
(3) whereas `phnPluralOriginsLoci` carries complementary origin sensitivities and maintains
a surviving locus under every shock `s : Bool` in the exact same shock family. -/
theorem phn2_plurality_exceeds_homogeneous_multiplicity :
    ((false : Bool) ≠ true ∧
      (∀ i : Bool, ¬ phn2LocusSurvivesShock (phn2HomogeneousPair false) (fun _ => rfl) i true)) ∧
    (∀ (n : Nat), 2 ≤ n → ∀ (sens : Fin n → Bool), (∀ j k, sens j = sens k) →
      ∃ s : Bool, ∀ j : Fin n, ¬ (phnOriginDissipative (sens j)).sys.sublevel 0 s) ∧
    ((¬ ((phnPluralOriginsLoci.locus false).target true ↔
          (phnPluralOriginsLoci.locus true).target true)) ∧
      ∀ s : Bool, ∃ i : Bool,
        phn2LocusSurvivesShock phnPluralOriginsLoci (fun _ => rfl) i s) := by
  refine ⟨⟨fun h => Bool.noConfusion h, (phn2_homogeneous_pair_fails_together false).2⟩, ?_, ?_⟩
  · intro n hn sens hHom
    exact phn2_homogeneous_multiplicity_collapses_under_shock n hn sens hHom
  · refine ⟨?_, ?_⟩
    · intro hIff
      have hTrue : (phnPluralOriginsLoci.locus true).target true := Nat.le_refl 0
      exact Nat.not_succ_le_zero 0 (hIff.mpr hTrue)
    · intro s
      exact ⟨s, Nat.le_of_eq (phn_originStorage_self s)⟩

/-! ## 3. Plural Sight Without a Common Coarsest Summary (`和见` vs. `同见`) -/

/-- Shared 3-state world for plural observers `phn2ObsA` and `phn2ObsB`. -/
inductive Phn2TriWorld : Type where
  | w0 : Phn2TriWorld
  | w1 : Phn2TriWorld
  | w2 : Phn2TriWorld

/-- Observer A distinguishes `w0` (`true`) from `{w1, w2}` (`false`). -/
def phn2ObsA : Phn2TriWorld → Bool
  | .w0 => true
  | .w1 => false
  | .w2 => false

/-- Observer B distinguishes `w2` (`true`) from `{w0, w1}` (`false`). -/
def phn2ObsB : Phn2TriWorld → Bool
  | .w0 => false
  | .w1 => false
  | .w2 => true

/-- Target predicate tracked by observer A (`w = w0`). -/
def phn2TargetA : Phn2TriWorld → Prop
  | .w0 => True
  | .w1 => False
  | .w2 => False

/-- Target predicate tracked by observer B (`w = w2`). -/
def phn2TargetB : Phn2TriWorld → Prop
  | .w0 => False
  | .w1 => False
  | .w2 => True

/-- Joint safety route relation on `Phn2TriWorld`: action `r` avoids collision `w`. -/
def phn2SafeRoute (w r : Phn2TriWorld) : Prop := r ≠ w

/-- Safe local response driven solely by observer A. -/
def phn2RespA : Bool → Phn2TriWorld
  | true => .w1
  | false => .w0

/-- Safe local response driven solely by observer B. -/
def phn2RespB : Bool → Phn2TriWorld
  | true => .w1
  | false => .w2

/-- Complementary cross-reading pairing `phn2ObsA` and `phn2ObsB`. -/
def phn2CrossRead (w : Phn2TriWorld) : Bool × Bool :=
  (phn2ObsA w, phn2ObsB w)

/-- Joint safe response reading the complementary pair `(phn2ObsA w, phn2ObsB w)`. -/
def phn2CrossResp : Bool × Bool → Phn2TriWorld
  | (true, false) => .w1
  | (false, false) => .w0
  | (_, true) => .w0

/-- Every common coarsening of `phn2ObsA` and `phn2ObsB` is constant across `Phn2TriWorld`
(`Init`-only port of `WisdomResponseStructure.common_coarsening_constant`). -/
theorem phn2_common_coarsening_is_constant {Q : Type} (q : Phn2TriWorld → Q)
    (fA fB : Bool → Q) (hA : ∀ w, q w = fA (phn2ObsA w)) (hB : ∀ w, q w = fB (phn2ObsB w)) :
    ∀ w, q w = q .w0 := by
  have h01 : q .w0 = q .w1 := (hB .w0).trans (hB .w1).symm
  have h12 : q .w1 = q .w2 := (hA .w1).trans (hA .w2).symm
  intro w
  cases w with
  | w0 => rfl
  | w1 => exact h01.symm
  | w2 => exact (h01.trans h12).symm

/-- Every single uniform `Bool` summary `q : Phn2TriWorld → Bool` merges two distinct states and
therefore splits at least one of `phn2TargetA` or `phn2TargetB`. -/
theorem phn2_uniform_bool_quotient_splits (q : Phn2TriWorld → Bool) :
    FiberSplit q phn2TargetA ∨ FiberSplit q phn2TargetB := by
  cases h0 : q .w0 <;> cases h1 : q .w1 <;> cases h2 : q .w2
  · exact Or.inl ⟨.w0, .w1, h0.trans h1.symm, trivial, id⟩
  · exact Or.inl ⟨.w0, .w1, h0.trans h1.symm, trivial, id⟩
  · exact Or.inl ⟨.w0, .w2, h0.trans h2.symm, trivial, id⟩
  · exact Or.inr ⟨.w2, .w1, h2.trans h1.symm, trivial, id⟩
  · exact Or.inr ⟨.w2, .w1, h2.trans h1.symm, trivial, id⟩
  · exact Or.inl ⟨.w0, .w2, h0.trans h2.symm, trivial, id⟩
  · exact Or.inl ⟨.w0, .w1, h0.trans h1.symm, trivial, id⟩
  · exact Or.inl ⟨.w0, .w1, h0.trans h1.symm, trivial, id⟩

/-- **Plural Sight Without a Common Coarsest Summary (`phn2_plural_sight_without_common_coarsest_summary`):**
On `Phn2TriWorld` (`Init`-only port of `deeper/WisdomResponseStructure.lean`'s
`no_coarsest_adequate_description`, extended with `phn2_uniform_bool_quotient_splits` and
`phn2CrossRead` joint adequacy):
(1) `phn2ObsA` and `phn2ObsB` are individually exact and safe (`∀ w, phn2SafeRoute w (phn2RespA (phn2ObsA w))`
and `∀ w, phn2SafeRoute w (phn2RespB (phn2ObsB w))`), yet mutually incomparable
(`FiberSplit phn2ObsB phn2TargetA ∧ FiberSplit phn2ObsA phn2TargetB`);
(2) they admit NO common coarsening adequate for both targets: every common coarsening `q` of
`phn2ObsA` and `phn2ObsB` splits BOTH `phn2TargetA` and `phn2TargetB` and fails every response
`resp : Q → Phn2TriWorld`, and every single uniform `Bool` quotient splits at least one target;
(3) the shared finer complementary cross-reading `phn2CrossRead` (`Bool × Bool`) separates all
states, eliminates fiber splits on both targets, decodes both targets exactly, and preserves
`phn2SafeRoute` everywhere. -/
theorem phn2_plural_sight_without_common_coarsest_summary :
    ((∀ w, phn2SafeRoute w (phn2RespA (phn2ObsA w))) ∧
      (∀ w, phn2SafeRoute w (phn2RespB (phn2ObsB w))) ∧
      FiberSplit phn2ObsB phn2TargetA ∧
      FiberSplit phn2ObsA phn2TargetB) ∧
    ((∀ {Q : Type} (q : Phn2TriWorld → Q),
        (∃ fA : Bool → Q, ∀ w, q w = fA (phn2ObsA w)) →
        (∃ fB : Bool → Q, ∀ w, q w = fB (phn2ObsB w)) →
        FiberSplit q phn2TargetA ∧ FiberSplit q phn2TargetB ∧
          ∀ resp : Q → Phn2TriWorld, ¬ ∀ w, phn2SafeRoute w (resp (q w))) ∧
      (∀ q : Phn2TriWorld → Bool, FiberSplit q phn2TargetA ∨ FiberSplit q phn2TargetB)) ∧
    (¬ FiberSplit phn2CrossRead phn2TargetA ∧
      ¬ FiberSplit phn2CrossRead phn2TargetB ∧
      (∃ dA dB : Bool × Bool → Prop,
        (∀ w, phn2TargetA w ↔ dA (phn2CrossRead w)) ∧
        (∀ w, phn2TargetB w ↔ dB (phn2CrossRead w))) ∧
      (∀ w, phn2SafeRoute w (phn2CrossResp (phn2CrossRead w)))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro w; cases w <;> intro h <;> exact Phn2TriWorld.noConfusion h
    · intro w; cases w <;> intro h <;> exact Phn2TriWorld.noConfusion h
    · exact ⟨.w0, .w1, rfl, trivial, id⟩
    · exact ⟨.w2, .w1, rfl, trivial, id⟩
  · refine ⟨?_, phn2_uniform_bool_quotient_splits⟩
    intro Q q ⟨fA, hA⟩ ⟨fB, hB⟩
    have hConst : ∀ w, q w = q .w0 := phn2_common_coarsening_is_constant q fA fB hA hB
    refine ⟨⟨.w0, .w1, (hConst .w1).symm, trivial, id⟩,
      ⟨.w2, .w1, (hConst .w2).trans (hConst .w1).symm, trivial, id⟩, ?_⟩
    intro resp hSafe
    have hAt := hSafe (resp (q .w0))
    exact hAt (congrArg resp (hConst (resp (q .w0))))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨x, y, hEq, hx, hny⟩
      cases x with
      | w0 => cases y with
        | w0 => exact hny trivial
        | w1 => exact Bool.noConfusion (congrArg Prod.fst hEq)
        | w2 => exact Bool.noConfusion (congrArg Prod.fst hEq)
      | w1 => exact False.elim hx
      | w2 => exact False.elim hx
    · intro ⟨x, y, hEq, hx, hny⟩
      cases x with
      | w0 => exact False.elim hx
      | w1 => exact False.elim hx
      | w2 => cases y with
        | w0 => exact Bool.noConfusion (congrArg Prod.snd hEq)
        | w1 => exact Bool.noConfusion (congrArg Prod.snd hEq)
        | w2 => exact hny trivial
    · refine ⟨fun p => p.1 = true, fun p => p.2 = true, ?_, ?_⟩
      · intro w
        cases w with
        | w0 => exact ⟨fun _ => rfl, fun _ => trivial⟩
        | w1 => exact ⟨fun h => False.elim h, fun h => Bool.noConfusion h⟩
        | w2 => exact ⟨fun h => False.elim h, fun h => Bool.noConfusion h⟩
      · intro w
        cases w with
        | w0 => exact ⟨fun h => False.elim h, fun h => Bool.noConfusion h⟩
        | w1 => exact ⟨fun h => False.elim h, fun h => Bool.noConfusion h⟩
        | w2 => exact ⟨fun _ => rfl, fun _ => trivial⟩
    · intro w; cases w <;> intro h <;> exact Phn2TriWorld.noConfusion h

/-! ## 4. Blindness (`蔽`) and Finer Shift (`迁`) Recur at Every Stage (Packaging `Diagonal.Unfolds`) -/

/-- **Blindness and Shift Recur at Every Stage (`phn2_blindness_and_shift_recur_at_every_stage`):**
Repackages `Becoming.Kernel.Diagonal.Unfolds.{gap_new, chases, incomplete, keeps, never_returns}`
(no new diagonal content beyond `Becoming.Kernel.Diagonal`): along any open diagonal unfolding
`Unfolds same shift φ` with fixed-point-free `shift`:
(1) at every stage `n` and offset `k`, stage `n` remains blind (`蔽`) to future gaps `n + k` while
stage `n + 1` captures stage `n`'s gap yet opens a new unsaid blind gap at `n + 1`;
(2) every stage `n + 1` strictly extends (`迁`) stage `n` (`keeps`) without collapsing back to any
earlier stage (`never_returns`); and
(3) no finite terminal rung `N` ever closes the unfolding. -/
theorem phn2_blindness_and_shift_recur_at_every_stage {A : Type u} {B : Type v}
    {same : B → B → Prop} {shift : B → B} {φ : Nat → A → A → B}
    (hMoves : Moves same shift) (hUnf : Unfolds same shift φ) :
    (∀ n k : Nat,
      ¬ Says same (φ n) (gap shift (φ (n + k))) ∧
      Says same (φ (n + 1)) (gap shift (φ n)) ∧
      ¬ Says same (φ (n + 1)) (gap shift (φ (n + 1)))) ∧
    (∀ n k : Nat,
      (∀ g, Says same (φ n) g → Says same (φ (n + 1)) g) ∧
      ¬ ∀ g, Says same (φ (n + 1 + k)) g → Says same (φ n) g) ∧
    (¬ ∃ N : Nat, ∀ g, Says same (φ (N + 1)) g → Says same (φ N) g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k
    exact ⟨hUnf.gap_new hMoves n k, hUnf.chases n, hUnf.incomplete hMoves (n + 1)⟩
  · intro n k
    exact ⟨hUnf.keeps n, hUnf.never_returns hMoves n k⟩
  · intro ⟨N, hTerm⟩
    exact hUnf.never_returns hMoves N 0 hTerm

/-! ## 5. Public Counterpart (`公`) Precedes Solitary Self-Sight (`见理`) -/

/-- World separating solitary self-status (`selfOK`) from heterogeneous public counterpart status
(`publicSound`). -/
structure Phn2PublicWorld : Type where
  selfOK : Bool
  publicSound : Bool

/-- Solitary self-readout (`obsSelf`). -/
def phn2ObsSelf (w : Phn2PublicWorld) : Bool := w.selfOK

/-- Heterogeneous public counterpart readout (`obsPublic`, `公`). -/
def phn2ObsPublic (w : Phn2PublicWorld) : Bool := w.publicSound

/-- Joint viability requiring both self-consistency and public soundness. -/
def phn2JointViable (w : Phn2PublicWorld) : Prop :=
  w.selfOK = true ∧ w.publicSound = true

/-- Solitary self-indistinguishability (`phn2ObsSelf w₁ = phn2ObsSelf w₂`). -/
def phn2SelfAgree (w₁ w₂ : Phn2PublicWorld) : Prop :=
  phn2ObsSelf w₁ = phn2ObsSelf w₂

/-- Paired self-plus-public indistinguishability (`(phn2ObsSelf, phn2ObsPublic)`). -/
def phn2PublicPairAgree (w₁ w₂ : Phn2PublicWorld) : Prop :=
  (phn2ObsSelf w₁, phn2ObsPublic w₁) = (phn2ObsSelf w₂, phn2ObsPublic w₂)

/-- Carrier layer over `Phn2PublicWorld`. -/
abbrev phn2PublicCarrier : CarrierLayer where
  X := Phn2PublicWorld
  U := Unit
  Y := Unit
  V := Nat
  scale := natOrderedScale
  baseState := { selfOK := true, publicSound := true }
  baseInput := ()

/-- Dissipative layer over `Phn2PublicWorld` whose `sublevel 0` coincides with `phn2JointViable`. -/
abbrev phn2PublicDissipative : DissipativeLayer where
  carrier := phn2PublicCarrier
  sys := DiscreteDissipative.ofDet
    (fun w _ => w)
    (fun _ _ => ())
    (fun w => if w.selfOK && w.publicSound then 0 else 1)
    (fun _ _ => 0)
    (fun _ _ => 0)
    (fun _ _ => Nat.le_refl _)
  Allowed := fun _ _ => True
  threshold := 0
  baseAllowed := trivial
  baseBounded := Nat.le_refl 0

/-- Solitary self-readout `InvarianceLayer` over `phn2PublicDissipative`. -/
abbrev phn2SelfInvariance : InvarianceLayer where
  dissipative := phn2PublicDissipative
  Rel := phn2SelfAgree
  relClass := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  Q := Bool
  proj := phn2ObsSelf
  rel_kernel := fun _ _ => Iff.rfl
  target := phn2JointViable

/-- Public-paired `InvarianceLayer` over `phn2PublicDissipative`. -/
abbrev phn2PublicPairInvariance : InvarianceLayer where
  dissipative := phn2PublicDissipative
  Rel := phn2PublicPairAgree
  relClass := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  Q := Bool × Bool
  proj := fun w => (phn2ObsSelf w, phn2ObsPublic w)
  rel_kernel := fun _ _ => Iff.rfl
  target := phn2JointViable

/-- **Public Counterpart Witness (`phn2_public_counterpart_precedes_self_sight`):**
Toy 2-bit witness on `Phn2PublicWorld` instantiating `Becoming.Kernel.Modal.widening_refines_separates`
(showing how adding an unmerged second coordinate resolves a solitary quotient blindspot; neither
temporal precedence nor multi-agent heterogeneity is formalized inside `Phn2PublicWorld`):
(1) solitary self-readout `phn2ObsSelf` admits a `FiberSplit` for `phn2JointViable`, so NO
`phn2SelfAgree`-closed certificate is both complete and sound and `¬ phn2SelfInvariance.HasExactTargetReadout`;
(2) pairing `phn2ObsSelf` with the second coordinate `phn2ObsPublic` (`phn2PublicPairAgree`)
strictly refines `phn2SelfAgree` via `Becoming.Kernel.Modal.widening_refines_separates` (preserving all
self-closed certificates, refuting exact self-closed certificates, separating `{ selfOK := true, publicSound := true }`
from `{ selfOK := true, publicSound := false }`, and witnessing strict refinement); and
(3) the paired readout admits an exact sound-and-complete certificate and `phn2PublicPairInvariance.HasExactTargetReadout`. -/
theorem phn2_public_counterpart_precedes_self_sight :
    let wClean : Phn2PublicWorld := { selfOK := true, publicSound := true }
    let wBlind : Phn2PublicWorld := { selfOK := true, publicSound := false }
    (FiberSplit phn2ObsSelf phn2JointViable ∧
      (∀ cert : Phn2PublicWorld → Prop, Closed phn2SelfAgree cert →
        ¬ ((∀ w, phn2JointViable w → cert w) ∧ (∀ w, cert w → phn2JointViable w))) ∧
      ¬ phn2SelfInvariance.HasExactTargetReadout) ∧
    ((∀ cert : Phn2PublicWorld → Prop, Closed phn2SelfAgree cert → Closed phn2PublicPairAgree cert) ∧
      (¬ ∃ cert : Phn2PublicWorld → Prop, Closed phn2SelfAgree cert ∧ ∀ w, cert w ↔ phn2JointViable w) ∧
      (¬ phn2PublicPairAgree wClean wBlind) ∧
      (∃ x y, phn2SelfAgree x y ∧ ¬ phn2PublicPairAgree x y)) ∧
    ((∃ cert : Phn2PublicWorld → Prop, Closed phn2PublicPairAgree cert ∧ ∀ w, cert w ↔ phn2JointViable w) ∧
      phn2PublicPairInvariance.HasExactTargetReadout) := by
  let wClean : Phn2PublicWorld := { selfOK := true, publicSound := true }
  let wBlind : Phn2PublicWorld := { selfOK := true, publicSound := false }
  have hRefines : ∀ x y, phn2PublicPairAgree x y → phn2SelfAgree x y :=
    fun _ _ hEq => congrArg Prod.fst hEq
  have hSplit : FiberSplit phn2ObsSelf phn2JointViable :=
    ⟨wClean, wBlind, rfl, ⟨rfl, rfl⟩, fun h => Bool.noConfusion h.2⟩
  have hNoCert : ∀ cert : Phn2PublicWorld → Prop, Closed phn2SelfAgree cert →
      ¬ ((∀ w, phn2JointViable w → cert w) ∧ (∀ w, cert w → phn2JointViable w)) :=
    fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed
  have hSelfNotExact : ¬ phn2SelfInvariance.HasExactTargetReadout := by
    intro hExact
    have hFib := (phn2SelfInvariance.exactReadout_iff_rel_respects).mp hExact wClean wBlind rfl
    exact Bool.noConfusion (hFib.mp ⟨rfl, rfl⟩).2
  have hWideClosed : Closed phn2PublicPairAgree phn2JointViable := by
    intro x hx y hEq
    have hSelf : x.selfOK = y.selfOK := congrArg Prod.fst hEq
    have hPub : x.publicSound = y.publicSound := congrArg Prod.snd hEq
    exact ⟨hSelf.symm.trans hx.1, hPub.symm.trans hx.2⟩
  have hWideCert : ∃ cert : Phn2PublicWorld → Prop,
      Closed phn2PublicPairAgree cert ∧ ∀ w, cert w ↔ phn2JointViable w :=
    ⟨phn2JointViable, hWideClosed, fun _ => Iff.rfl⟩
  have hWidening := widening_refines_separates (U := Phn2PublicWorld)
    (AgreeCoarse := phn2SelfAgree) (AgreeWide := phn2PublicPairAgree) (PropU := phn2JointViable)
    hRefines (u₁ := wClean) (u₂ := wBlind) rfl ⟨rfl, rfl⟩ (fun h => Bool.noConfusion h.2) hWideCert
  have hPairExact : phn2PublicPairInvariance.HasExactTargetReadout :=
    ⟨fun p => p.1 = true ∧ p.2 = true, fun _ => Iff.rfl⟩
  exact ⟨⟨hSplit, hNoCert, hSelfNotExact⟩, hWidening, ⟨hWideCert, hPairExact⟩⟩

/-! ## 6. Dual Boundaries (`验 ⊭` and `独 ⊭`) on Plural Foundations -/

/-- Eternally viable public-world trace (`selfOK = true`, `publicSound = true` at every step). -/
def phn2PublicGoodSeq (_ : Nat) : Phn2PublicWorld :=
  { selfOK := true, publicSound := true }

/-- Adversarial trace agreeing on all steps `< T` while breaking `publicSound` at step `T`
(leaving `selfOK = true` intact). -/
def phn2PublicDelayedBlindSeq (T k : Nat) : Phn2PublicWorld :=
  if Nat.ble (k + 1) T then ({ selfOK := true, publicSound := true } : Phn2PublicWorld)
  else ({ selfOK := true, publicSound := false } : Phn2PublicWorld)

/-- Finite `T`-prefix list of `Phn2PublicWorld` observations. -/
def phn2PrefixList (tr : Nat → Phn2PublicWorld) : Nat → List Phn2PublicWorld
  | 0 => []
  | m + 1 => phn2PrefixList tr m ++ [tr m]

/-- `phn2PrefixList` agrees on `phn2PublicGoodSeq` and `phn2PublicDelayedBlindSeq T` for every
prefix length `m ≤ T`. -/
theorem phn2_prefix_agree_le (T : Nat) :
    ∀ m : Nat, m ≤ T →
      phn2PrefixList phn2PublicGoodSeq m = phn2PrefixList (phn2PublicDelayedBlindSeq T) m
  | 0, _ => rfl
  | m + 1, hm => by
    have hPrev : phn2PrefixList phn2PublicGoodSeq m =
        phn2PrefixList (phn2PublicDelayedBlindSeq T) m :=
      phn2_prefix_agree_le T m (Nat.le_trans (Nat.le_succ m) hm)
    have hBle : Nat.ble (m + 1) T = true := phn_ble_true_of_le (m + 1) T hm
    have hAt : phn2PublicGoodSeq m = phn2PublicDelayedBlindSeq T m :=
      (congrArg (fun b => if b then ({ selfOK := true, publicSound := true } : Phn2PublicWorld)
        else ({ selfOK := true, publicSound := false } : Phn2PublicWorld)) hBle).symm
    exact (congrArg (· ++ [phn2PublicGoodSeq m]) hPrev).trans
      (congrArg (phn2PrefixList (phn2PublicDelayedBlindSeq T) m ++ [·]) hAt)

/-- Unified plural-foundations structural package combining fine/difference separation, plural loci,
and public-paired invariance. -/
structure Phn2PluralFoundationState : Type 1 where
  diffFine : InvarianceLayer
  loci : PluralLoci Bool
  publicLayer : InvarianceLayer

/-- Canonical `0`-axiom inhabitant of `Phn2PluralFoundationState`. -/
def phn2CanonicalFoundationState : Phn2PluralFoundationState where
  diffFine := phn2DiffFineInvariance
  loci := phnPluralOriginsLoci
  publicLayer := phn2PublicPairInvariance

/-- **Dual Boundaries on Plural Foundations (`phn2_plural_foundations_dual_boundaries`, `验 ⊭` & `独 ⊭`):**
(1) `验 ⊭` (`Becoming.FinitePrefixFirewall`): for every finite horizon `T`, no `T`-prefix-closed
classifier can be both complete and sound for eternal `phn2JointViable`, and every sound `T`-prefix
Boolean monitor passes `phn2PublicDelayedBlindSeq T` (`false`);
(2) `独 ⊭` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`): any structural/dynamical predicate
`P : Phn2PluralFoundationState → Prop` satisfied by `F₀` is parameter-independent of
`PluralStances Bool` and cannot entail `σ i = ExternalStance.towardOpenness` for any locus `i`. -/
theorem phn2_plural_foundations_dual_boundaries (T : Nat)
    (cert : (Nat → Phn2PublicWorld) → Prop)
    (hClosed : Closed (fun a b => phn2PrefixList a T = phn2PrefixList b T) cert)
    (refutes : List Phn2PublicWorld → Bool)
    (hSoundMon : ∀ tr, (∀ k, phn2JointViable (tr k)) → refutes (phn2PrefixList tr T) = false)
    (P : Phn2PluralFoundationState → Prop) {F₀ : Phn2PluralFoundationState} (hF₀ : P F₀)
    (i : Bool) :
    (¬ ((∀ tr, (∀ k, phn2JointViable (tr k)) → cert tr) ∧
        (∀ tr, cert tr → (∀ k, phn2JointViable (tr k)))) ∧
      refutes (phn2PrefixList (phn2PublicDelayedBlindSeq T) T) = false) ∧
    (¬ (∀ (F : Phn2PluralFoundationState) (σ : PluralStances Bool),
      P F → σ i = ExternalStance.towardOpenness)) := by
  have hAgree : phn2PrefixList phn2PublicGoodSeq T =
      phn2PrefixList (phn2PublicDelayedBlindSeq T) T :=
    phn2_prefix_agree_le T T (Nat.le_refl T)
  have hYes : ∀ k, phn2JointViable (phn2PublicGoodSeq k) := fun _ => ⟨rfl, rfl⟩
  have hNo : ¬ ∀ k, phn2JointViable (phn2PublicDelayedBlindSeq T k) := by
    intro hAll
    have hBle : Nat.ble (T + 1) T = false := phn_ble_false_of_lt T (T + 1) (Nat.lt_succ_self T)
    have hAtT : phn2PublicDelayedBlindSeq T T = { selfOK := true, publicSound := false } :=
      congrArg (fun b => if b then ({ selfOK := true, publicSound := true } : Phn2PublicWorld)
        else ({ selfOK := true, publicSound := false } : Phn2PublicWorld)) hBle
    have hPub : (phn2PublicDelayedBlindSeq T T).publicSound = true := (hAll T).2
    have hFalse : (false : Bool) = true := (congrArg Phn2PublicWorld.publicSound hAtT).symm.trans hPub
    exact Bool.noConfusion hFalse
  have hPrefix := agree_refutes_exact_classifier
    (Agree := fun a b => phn2PrefixList a T = phn2PrefixList b T)
    (TailProp := fun tr => ∀ k, phn2JointViable (tr k))
    hAgree hYes hNo cert hClosed
  have hMon := sound_prefix_monitor_passes_bad
    (fun m tr => phn2PrefixList tr m) T hAgree hYes refutes hSoundMon
  have hStance : ¬ (∀ (F : Phn2PluralFoundationState) (σ : PluralStances Bool),
      P F → σ i = ExternalStance.towardOpenness) :=
    ParamIndep.cannot_entail
      (D := Phn2PluralFoundationState) (V := PluralStances Bool)
      (law := fun F (_ : PluralStances Bool) => P F)
      (paramIndep_of_dynamics P)
      (Target := fun σ => σ i = ExternalStance.towardOpenness)
      (d := F₀)
      (v := fun _ => ExternalStance.towardOpenness)
      (v₀ := fun _ => ExternalStance.againstOpenness)
      hF₀ (fun hEq => ExternalStance.noConfusion hEq)
  exact ⟨⟨hPrefix.2.2, hMon⟩, hStance⟩

end BipolarOpenTower.PluralFoundations
