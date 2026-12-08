import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal
import Becoming.Grammar
import BipolarOpenTower.Core

/-!
# BipolarOpenTower.PluralHarmonicNexus — Ambient Unfolding, Plural Origins, and Harmonic Coupling (`L1`, `0` axioms)

AI-written (8 December 2026). Pure `0`-axiom, `Init`-only module extending
`BipolarOpenTower.Core` (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`,
`0` `sorry`).

Corrects four directional inversions in single-ladder tower readings:
1. **Ambient Unfolding (`神`, `AmbientUnfolding`):** `Becoming.Kernel.Diagonal.Unfolds` sits
   ambiently across indexed embodied loci (`PluralLoci I`, each carrying `InvarianceLayer` =
   `物↔子 · 动↔生 · 位↔命`), never as a Layer-4 apex owned by one locus
   (`ambient_unfolding_transcends_every_locus`, `no_monistic_apex_exhausts_unfolding`).
2. **Irreducible Plurality (`元`) vs. Monistic Collapse (`同`):** Distinct irreducible origins
   carry distinct target/viability fibers; collapsing them to `Unit` creates a fiber split
   refuting exact readout via `InvarianceLayer.exactReadout_iff_rel_respects`
   (`monistic_collapse_creates_fiber_split`), and any uniform policy over the collapsed quotient
   breaks admissibility/viability on at least one locus while plural non-collapsed policies
   preserve every locus (`monistic_collapse_breaks_plural_viability`).
3. **Three-Way Separation (`乱` Solipsistic Drain vs. `同` Collusive Uniformity vs. `和` Plural
   Responsive Coupling):** On a shared `Nat` regenerative substrate with `floor`, `replenish`, and
   `extResidual`, solipsistic agency drains the substrate (`solipsistic_agency_drains_shared_substrate`),
   uniform consensus ignoring external residual and locus asymmetry drains or starves
   (`uniform_consensus_without_residual_drains`), while plural responsive coupling (`灵`) preserves
   `Modal.Gfp` viability across all loci and the shared substrate
   (`plural_responsive_coupling_preserves_open_viability`, `plural_harmony_three_way_separation`).
4. **Plural External Orientations (`多元之愿`, `PluralStances`) across `独 ⊭` + Conditional Bridge:**
   Defines `PluralStances (I : Type) := I → ExternalStance`; proves every locus's stance stays
   open via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`
   (`plural_nexus_leaves_each_stance_open`), while harmonic coexistence conditionally refutes
   one-way drain at the viability floor (`harmonic_coexistence_refutes_one_way_drain`).

What is not proved and outside this module (`AGENTS.md` Rule 2 limitations): empirical
instantiation on physical, biological, or neural-network substrates; eternal safety certificates
from finite logs (`NEVER_CERTIFIED_BY_FINITE_LOGS`); or derivation of normative stances from
dynamical structure.
-/

namespace BipolarOpenTower.PluralNexus

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Diagonal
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

/-- Monistic collapsed invariance layer over `phnOriginDissipative false`, collapsing `Bool`
origins into a single `Unit` quotient (`Becoming.«一»`). -/
abbrev phnCollapsedMonisticInvariance : InvarianceLayer where
  dissipative := phnOriginDissipative false
  Rel := Becoming.«一»
  relClass := Becoming.«一为类»
  Q := Unit
  proj := fun _ => ()
  rel_kernel := fun _ _ => ⟨fun _ => rfl, fun _ => trivial⟩
  target := (phnOriginDissipative false).sys.sublevel 0

/-- Explicit plural-loci witness over `Bool` with non-collapsed origin-preserving policies. -/
abbrev phnPluralOriginsLoci : PluralLoci Bool where
  locus := phnOriginInvariance
  policy := fun i _ => i
  localStage := fun _ => 0

/-- General fiber-split refutation via `InvarianceLayer.exactReadout_iff_rel_respects`. -/
theorem phn_fiber_split_refutes_exact_readout (L : InvarianceLayer)
    (hSplit : ∃ x y, L.Rel x y ∧ L.target x ∧ ¬ L.target y) :
    ¬ L.HasExactTargetReadout := by
  intro hExact
  rcases hSplit with ⟨x, y, hRel, hx, hny⟩
  exact hny (((L.exactReadout_iff_rel_respects).mp hExact x y hRel).mp hx)

/-- **Monistic Collapse Creates Fiber Split (`monistic_collapse_creates_fiber_split`):**
Distinct irreducible origins (`false` and `true`) carry opposite target/viability fibers, so the
plural non-collapsed invariance layer admits exact target readout (`HasExactTargetReadout`), whereas
collapsing both origins to `Unit` (`Becoming.«一»`) over the exact same dissipative layer and
target creates a `Rel`-fiber split refuting `HasExactTargetReadout` via
`InvarianceLayer.exactReadout_iff_rel_respects`. -/
theorem monistic_collapse_creates_fiber_split :
    (phnOriginInvariance false).dissipative = phnCollapsedMonisticInvariance.dissipative ∧
    (phnOriginInvariance false).target = phnCollapsedMonisticInvariance.target ∧
    ((phnOriginInvariance false).HasExactTargetReadout ∧
      (phnOriginInvariance false).target false ∧
      ¬ (phnOriginInvariance false).target true ∧
      (phnOriginInvariance true).target true ∧
      ¬ (phnOriginInvariance true).target false) ∧
    ((∃ x y, phnCollapsedMonisticInvariance.Rel x y ∧
        phnCollapsedMonisticInvariance.target x ∧
        ¬ phnCollapsedMonisticInvariance.target y) ∧
      ¬ phnCollapsedMonisticInvariance.HasExactTargetReadout) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · refine ⟨⟨(phnOriginInvariance false).target, fun _ => Iff.rfl⟩,
      Nat.le_refl 0, ?_, Nat.le_refl 0, ?_⟩
    · intro hFalse
      exact Nat.not_succ_le_zero 0 hFalse
    · intro hTrue
      exact Nat.not_succ_le_zero 0 hTrue
  · have hSplit : ∃ x y, phnCollapsedMonisticInvariance.Rel x y ∧
        phnCollapsedMonisticInvariance.target x ∧
        ¬ phnCollapsedMonisticInvariance.target y :=
      ⟨false, true, trivial, Nat.le_refl 0, fun h => Nat.not_succ_le_zero 0 h⟩
    exact ⟨hSplit, phn_fiber_split_refutes_exact_readout phnCollapsedMonisticInvariance hSplit⟩

/-- **Monistic Collapse Breaks Plural Viability (`monistic_collapse_breaks_plural_viability`):**
Plural non-collapsed policies (`phnPluralOriginsLoci`) preserve admissibility and `sublevel 0`
viability on every locus `i : Bool`, whereas every uniform policy `fun (_ : Unit) => u₀` over the
collapsed monistic quotient fails both admissibility and viability on locus `!u₀`. -/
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

/-! ## 3. Three-Way Separation (`乱` Solipsistic vs. `同` Collusive Uniform vs. `和` Plural Coupling) -/

/-- Shared regenerative substrate over `Nat` with viability `floor`, per-step external
replenishment `replenish`, and ambient external residual burden `extResidual`. -/
structure RegenerativeSubstrate where
  floor : Nat
  replenish : Nat
  extResidual : Nat
  floor_pos : 0 < floor

/-- Canonical open substrate used by the three-way separation witnesses: `floor = 4`,
`replenish = 4`, `extResidual = 2` (leaving net open headroom `4 - 2 = 2` for coupled loci). -/
def phnCanonicalSubstrate : RegenerativeSubstrate where
  floor := 4
  replenish := 4
  extResidual := 2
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

/-- Single-step locus health update: active locus `st.turn` requires `2 ≤ draw i` (`Nat.ble 2`),
while yielding locus `!st.turn` preserves its health cleanly. -/
def phnNextHealthy (st : PluralSubstrateState) (draw : Bool → Nat) (i : Bool) : Bool :=
  st.locusHealthy i && (if i == st.turn then Nat.ble 2 (draw i) else true)

/-- General shared-substrate multi-locus step transition governed by draw selector `Allowed`. -/
def phnSubstrateProcess (S : RegenerativeSubstrate)
    (Allowed : PluralSubstrateState → (Bool → Nat) → Prop) :
    Process PluralSubstrateState (Bool → Nat) where
  step st draw st' :=
    Allowed st draw ∧
    st'.reserve = phnReserveStep S st.reserve draw ∧
    st'.turn = !st.turn ∧
    st'.locusHealthy = phnNextHealthy st draw

/-- `Nat.ble 2 2 = true` constructively (`0` axioms). -/
theorem phn_ble_two_two : Nat.ble 2 2 = true := rfl

/-- `Nat.ble 2 c = false` whenever `c ≤ 1`. -/
theorem phn_ble_two_le_one : ∀ c : Nat, c ≤ 1 → Nat.ble 2 c = false
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero n)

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

/-- Regime 1 (`乱`): Solipsistic greedy draw `(fun _ => 3)` ignoring co-loci and external residual. -/
def phnSolipsisticProcess (S : RegenerativeSubstrate) :
    Process PluralSubstrateState (Bool → Nat) :=
  phnSubstrateProcess S (fun _ draw => draw = fun _ => 3)

/-- Regime 2 (`同`): Collusive uniform consensus (`draw false = c ∧ draw true = c`) at fixed
uniform rate `c : Nat`, ignoring locus asymmetry and external residual. -/
def phnUniformProcess (S : RegenerativeSubstrate) (c : Nat) :
    Process PluralSubstrateState (Bool → Nat) :=
  phnSubstrateProcess S (fun _ draw => draw = fun _ => c)

/-- Regime 3 (`和` / `灵`): Plural responsive coupling, anchored in each locus's `元` and
responding reciprocally to the active turn and external residual (`2` to active, `0` to yielding). -/
def phnHarmonicProcess (S : RegenerativeSubstrate) :
    Process PluralSubstrateState (Bool → Nat) :=
  phnSubstrateProcess S (fun st draw => draw = fun i => if i == st.turn then 2 else 0)

/-- **Solipsistic Agency Drains Shared Substrate (`solipsistic_agency_drains_shared_substrate`):**
Under `phnCanonicalSubstrate`, solipsistic agency (`乱`) starting from any initial state `st₀`
reaches a drained state (`st'.reserve < floor`) in finitely many steps, so `OpenViable` fails and
`st₀` cannot lie in `Modal.Gfp`. -/
theorem solipsistic_agency_drains_shared_substrate (st₀ : PluralSubstrateState) :
    (∃ st' us, Trace (phnSolipsisticProcess phnCanonicalSubstrate) st₀ us st' ∧
      st'.reserve < phnCanonicalSubstrate.floor ∧ ¬ OpenViable phnCanonicalSubstrate st') ∧
    ¬ Gfp (guardBoxOp (procStepRel (phnSolipsisticProcess phnCanonicalSubstrate))
      (OpenViable phnCanonicalSubstrate)) st₀ := by
  let act : PluralSubstrateState → (Bool → Nat) := fun _ _ => 3
  let nextSt : PluralSubstrateState → PluralSubstrateState := fun s =>
    { reserve := phnReserveStep phnCanonicalSubstrate s.reserve (act s)
      turn := !s.turn
      locusHealthy := phnNextHealthy s (act s) }
  let stepR : Nat → Nat := fun r => (r + 4) - 8
  have hDec : ∀ r, stepR r ≤ r - 1 := fun r =>
    phn_reserve_step_drain_le 4 8 r (Nat.le_add_right 5 3)
  have hStep : ∀ s, (phnSolipsisticProcess phnCanonicalSubstrate).step s (act s) (nextSt s) :=
    fun _ => ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨us, hTr⟩ := phn_det_trace_of_steps (phnSolipsisticProcess phnCanonicalSubstrate)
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
  exact hNotViable ((gfp_step_viability (phnSolipsisticProcess phnCanonicalSubstrate)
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
      locusHealthy := phnNextHealthy s (act s) }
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
On any substrate `S` whose replenishment covers active draw + external residual (`2 + S.extResidual ≤ S.replenish`),
the plural responsive coupling process `phnHarmonicProcess S` (`和` / `灵`) renders `OpenViable S`
`Modal.Closed`, certifies eternal `Modal.Gfp` viability across all loci and the shared substrate,
and preserves `OpenViable S` along every finite `Generative.Trace`. -/
theorem plural_responsive_coupling_preserves_open_viability (S : RegenerativeSubstrate)
    (hHeadroom : 2 + S.extResidual ≤ S.replenish) :
    Closed (procStepRel (phnHarmonicProcess S)) (OpenViable S) ∧
    (∀ st, OpenViable S st →
      Gfp (guardBoxOp (procStepRel (phnHarmonicProcess S)) (OpenViable S)) st) ∧
    (∀ st st' us, OpenViable S st → Trace (phnHarmonicProcess S) st us st' → OpenViable S st') := by
  have hClosed : Closed (procStepRel (phnHarmonicProcess S)) (OpenViable S) := by
    intro st ⟨hFl, hHealthy⟩ st' ⟨draw, hAct, hRes, _, hNextH⟩
    have hTurnSum :
        (if false == st.turn then 2 else 0) + (if true == st.turn then 2 else 0) = 2 := by
      cases st.turn <;> rfl
    have hDrawSum : draw false + draw true = 2 :=
      (congrArg (fun f => f false + f true) hAct).trans hTurnSum
    have hTotal : draw false + draw true + S.extResidual ≤ S.replenish :=
      Nat.le_trans (Nat.le_of_eq (congrArg (· + S.extResidual) hDrawSum)) hHeadroom
    have hAdd : draw false + draw true + S.extResidual + S.floor ≤ st.reserve + S.replenish :=
      Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_le_add hFl hTotal)
    have hFl' : S.floor ≤ st'.reserve :=
      Nat.le_trans (Naturals.le_sub_of_add_le hAdd) (Nat.le_of_eq hRes.symm)
    have hHealthy' : ∀ i : Bool, st'.locusHealthy i = true := by
      intro i
      have hStepH : st'.locusHealthy i =
          (st.locusHealthy i && (if i == st.turn then Nat.ble 2 (draw i) else true)) :=
        congrFun hNextH i
      have hCond : (if i == st.turn then Nat.ble 2 (draw i) else true) = true := by
        have hArg : (if i == st.turn then Nat.ble 2 (draw i) else true) =
            (if i == st.turn then Nat.ble 2 (if i == st.turn then 2 else 0) else true) :=
          congrArg (fun f => if i == st.turn then Nat.ble 2 (f i) else true) hAct
        have hBool : (if i == st.turn then Nat.ble 2 (if i == st.turn then 2 else 0) else true) = true := by
          cases i <;> cases st.turn <;> rfl
        exact hArg.trans hBool
      have hRHS : (st.locusHealthy i && (if i == st.turn then Nat.ble 2 (draw i) else true)) = true :=
        (congrArg (fun b => st.locusHealthy i && b) hCond).trans
          ((congrArg (· && true) (hHealthy i)))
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

/-- **Three-Way Separation (`plural_harmony_three_way_separation`):**
On the exact same canonical open substrate `phnCanonicalSubstrate` and viable start state
`phnCanonicalStartState`, (1) solipsistic agency (`乱`) fails `Modal.Gfp` viability by draining
the shared substrate, (2) collusive uniform consensus without residual (`同`, at every uniform rate
`c : Nat`) fails `Modal.Gfp` viability, and (3) plural responsive coupling (`和` / `灵`) certifies
eternal `Modal.Gfp` viability across all loci and the shared substrate. -/
theorem plural_harmony_three_way_separation :
    ¬ Gfp (guardBoxOp (procStepRel (phnSolipsisticProcess phnCanonicalSubstrate))
      (OpenViable phnCanonicalSubstrate)) phnCanonicalStartState ∧
    (∀ c : Nat, ¬ Gfp (guardBoxOp (procStepRel (phnUniformProcess phnCanonicalSubstrate c))
      (OpenViable phnCanonicalSubstrate)) phnCanonicalStartState) ∧
    Gfp (guardBoxOp (procStepRel (phnHarmonicProcess phnCanonicalSubstrate))
      (OpenViable phnCanonicalSubstrate)) phnCanonicalStartState := by
  have hSol := (solipsistic_agency_drains_shared_substrate phnCanonicalStartState).2
  have hUnif : ∀ c : Nat, ¬ Gfp (guardBoxOp (procStepRel (phnUniformProcess phnCanonicalSubstrate c))
      (OpenViable phnCanonicalSubstrate)) phnCanonicalStartState :=
    fun c => (uniform_consensus_without_residual_drains c phnCanonicalStartState).2
  have hHarm := (plural_responsive_coupling_preserves_open_viability phnCanonicalSubstrate
    (Nat.le_refl 4)).2.1 phnCanonicalStartState ⟨Nat.le_refl 4, fun _ => rfl⟩
  exact ⟨hSol, hUnif, hHarm⟩

/-! ## 4. Plural External Orientations (`多元之愿`) across `独 ⊭` + Conditional Non-Drain Bridge -/

/-- Plural external normative stances indexed by `I : Type` (`多元之愿`), strictly outside
dynamical laws (`独 ⊭`). -/
abbrev PluralStances (I : Type) : Type := I → ExternalStance

/-- Unified plural harmonic nexus package joining an ambient unfolding `unfolding` over
`PluralLoci I` with a shared regenerative substrate `substrate`. -/
structure PluralHarmonicNexus (I : Type) : Type 1 where
  unfolding : AmbientUnfolding I
  substrate : RegenerativeSubstrate
  headroom : 2 + substrate.extResidual ≤ substrate.replenish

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

/-- **Conditional Non-Drain Bridge (`harmonic_coexistence_refutes_one_way_drain`):**
Whenever a shared-substrate process `P` maintains `Modal.Gfp` harmonic coexistence (`OpenViable S`)
from `st₀`, (1) every reachable state preserves `S.floor ≤ st'.reserve` and all loci remain
healthy, and (2) at every reachable floor-boundary state (`st.reserve = S.floor`), no step can
exert one-way net drain exceeding replenishment (`draw false + draw true + S.extResidual ≤ S.replenish`). -/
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

end BipolarOpenTower.PluralNexus
