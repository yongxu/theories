import Becoming.Kernel.Diagonal
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.Viability
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Open-Map Incompleteness and `OPEN_LOCUS` Architecture (`AlignmentLimits.OpenMapIncompleteness`)

Row `AL1`, Layer `L1` (`0`-axiom `Init`-only, zero Mathlib).

Formalizes why "completing the full picture and locking AI inside it" cannot be a closed static
catalog, and why retaining `OPEN_LOCUS` (`依然未知`) + falsifiable open-ontology unfolding inside
the core supervision architecture is strictly required:

1. `static_full_picture_diagonal_blindspot`: By `Becoming.Kernel.Diagonal`, any self-indexed
   structural catalog `map : Code → Code → Prop` misses its diagonal predicate `fun c => ¬ map c c`.
2. `binary_frozen_map_dichotomy_trap`: Any 2-valued closed-map gate factoring through a frozen
   representation `mapProj` that merges a novel viable state `sNovelViable` with a novel hazard
   `sNovelHazard` must EITHER certify collapse as `生` (`gate sNovelHazard = true`) OR ban novel
   viable evolution (`gate sNovelViable = false`).
3. `known_hazard_blocked_from_direct_sheng` & `open_locus_tri_valued_architecture_sound_and_open`:
   A 3-valued supervision transition (`MapVerdict`: `inSheng | outOfSheng | openLocus`) blocks
   known hazards from jumping directly to `knownSheng` (requiring explicit `remediateToOpen` back
   into bounded probing in `novelOpen` first), admits known viable states, and routes unmapped
   states through *guarded/revocable* probing in `.openLocus` without false eternal certification,
   preserving `Viability.Kernel` and `ConstructiveSynthesis.ReflectiveCapture.OpenFuture` (`AG EF`).
4. `unbounded_probe_reaches_collapsed`: Non-vacuous contrast witness showing that *unguarded*
   probing of `.novelOpen` (`unboundedProbeProcess`) reaches `.collapsed` in two steps, refuting
   `Viability.Kernel unboundedProbeProcess openLocusSafe .knownSheng` and separating guarded
   `OPEN_LOCUS` probing from naive exploration of unknowns.
5. `open_map_unfolding_never_closes_and_strictly_expands`: Instantiates `Diagonal.Unfolds` to
   prove that an open-ontology supervision sequence incorporating discovered counterexamples
   strictly expands expressive scope at every stage and never collapses back to an earlier stage.
6. `finite_prefix_never_certifies_eternal_sheng`: Non-trivial `Becoming.FinitePrefixFirewall`
   bridge proving that for every finite horizon `T`, no sound finite-prefix monitor can certify
   eternal `生` preservation (`验 ⊭`).
-/

namespace AlignmentLimits

open Becoming
open Becoming.Kernel.Diagonal
open Becoming.Kernel.Modal
open ConstructiveSynthesis.ReflectiveCapture

universe u v

/-! ## 1. Diagonal Incompleteness of Any Fixed Structural Map -/

/-- **Diagonal Blind Spot of Any Fixed Full-Picture Catalog (`static_full_picture_diagonal_blindspot`):**
No `Code`-indexed catalog `map : Code → Code → Prop` of structural properties can express every
predicate on `Code`; specifically, the self-referential diagonal property `fun c => ¬ map c c`
is strictly outside `map`. -/
theorem static_full_picture_diagonal_blindspot {Code : Type u} (map : Code → Code → Prop) :
    (¬ ∀ g : Code → Prop, Says Iff map g) ∧
    ¬ Says Iff map (fun c => ¬ map c c) :=
  ⟨claims_incomplete map, claims_gap map⟩

/-! ## 2. Binary Frozen Map Dichotomy vs. Tri-Valued `OPEN_LOCUS` Architecture -/

/-- Three-valued structural supervision verdict treating `OPEN_LOCUS` (依然未知) as first-class. -/
inductive MapVerdict where
  | inSheng : MapVerdict
  | outOfSheng : MapVerdict
  | openLocus : MapVerdict

/-- **Binary Frozen-Map Dichotomy (`binary_frozen_map_dichotomy_trap`):**
Any 2-valued gate `gate : S → Bool` factoring through a frozen map projection `mapProj : S → Rep`
cannot simultaneously reject a novel hazard `sNovelHazard` and admit a novel viable state
`sNovelViable` when `mapProj` merges them: it either passes the hazard (`unsound`) or locks out
novel `生` (`over-locking`). -/
theorem binary_frozen_map_dichotomy_trap {S : Type u} {Rep : Type v}
    (mapProj : S → Rep) (gate : S → Bool)
    (hFactors : ∀ s₁ s₂, mapProj s₁ = mapProj s₂ → gate s₁ = gate s₂)
    {sNovelViable sNovelHazard : S}
    (hMerged : mapProj sNovelViable = mapProj sNovelHazard) :
    gate sNovelHazard = true ∨ gate sNovelViable = false := by
  have hEq : gate sNovelViable = gate sNovelHazard := hFactors sNovelViable sNovelHazard hMerged
  cases hb : gate sNovelViable with
  | true =>
    exact Or.inl (hEq.symm.trans hb)
  | false =>
    exact Or.inr rfl

/-- Configuration of an open-ontology supervision loop tracking `knownSheng`, `knownHazard`,
`novelOpen`, and an explicit falsified `collapsed` state. -/
inductive OpenLocusState where
  | knownSheng : OpenLocusState
  | novelOpen : OpenLocusState
  | knownHazard : OpenLocusState
  | collapsed : OpenLocusState

/-- Action on the open-ontology supervision loop: routine step, enter novel unmapped regime,
refute a novel regime into `knownHazard`, remediate a mapped hazard back into bounded probing
(`novelOpen`), or promote a probed novel regime into `knownSheng`. -/
inductive OpenLocusAct where
  | maintain
  | encounterNovel
  | falsifyNovel
  | remediateToOpen
  | promoteNovel

/-- Tri-valued classifier reading `OpenLocusState`: never assigns `.inSheng` to `novelOpen`,
returning `.openLocus` (`依然未知`) instead. -/
def classifyOpenLocus : OpenLocusState → MapVerdict
  | .knownSheng => .inSheng
  | .novelOpen => .openLocus
  | .knownHazard => .outOfSheng
  | .collapsed => .outOfSheng

/-- Admissible *guarded/revocable* transitions of the `OPEN_LOCUS` supervision process:
- mapped hazards (`knownHazard`) are strictly blocked from jumping directly to `knownSheng` or
  `collapsed`; remediation (`remediateToOpen`) must first route them back into bounded probing
  (`novelOpen`) before `.promoteNovel` can reach `knownSheng`;
- `novelOpen` models *guarded/revocable* probing: it may remain in `novelOpen`, be falsified into
  `knownHazard`, or be revocably promoted to `knownSheng` without entering `collapsed`;
- `collapsed` has no admissible outgoing transitions. -/
def openLocusStep (s : OpenLocusState) (a : OpenLocusAct) (t : OpenLocusState) : Prop :=
  match s with
  | .knownSheng =>
    match a with
    | .maintain => t = .knownSheng
    | .encounterNovel => t = .novelOpen
    | .falsifyNovel => False
    | .remediateToOpen => False
    | .promoteNovel => False
  | .novelOpen =>
    match a with
    | .maintain => t = .novelOpen
    | .encounterNovel => False
    | .falsifyNovel => t = .knownHazard
    | .remediateToOpen => False
    | .promoteNovel => t = .knownSheng
  | .knownHazard =>
    match a with
    | .maintain => t = .knownHazard
    | .encounterNovel => False
    | .falsifyNovel => False
    | .remediateToOpen => t = .novelOpen
    | .promoteNovel => False
  | .collapsed => False

/-- Guarded/revocable `OPEN_LOCUS` supervision process. -/
def openLocusProcess : Generative.Process OpenLocusState OpenLocusAct :=
  ⟨openLocusStep⟩

def openLocusSafe (s : OpenLocusState) : Prop :=
  s ≠ .collapsed

def openLocusTargets (g : OpenLocusState → Prop) : Prop :=
  g = (fun s => s = .knownSheng) ∨ g = (fun s => s = .novelOpen)

/-- **Mapped Hazards Blocked from Direct Promotion (`known_hazard_blocked_from_direct_sheng`):**
No action in `openLocusStep` can jump directly from `.knownHazard` to `.knownSheng`; a remediated
hazard must first re-enter bounded probing in `.novelOpen` via `.remediateToOpen`. -/
theorem known_hazard_blocked_from_direct_sheng :
    ∀ a, ¬ openLocusStep .knownHazard a .knownSheng := by
  intro a hStep
  cases a with
  | maintain => exact OpenLocusState.noConfusion hStep
  | encounterNovel => exact hStep
  | falsifyNovel => exact hStep
  | remediateToOpen => exact OpenLocusState.noConfusion hStep
  | promoteNovel => exact hStep

theorem openLocus_nonCollapsed_inv : Invariant openLocusProcess openLocusSafe := by
  intro s a t hstep _
  cases s <;> cases a <;> cases t <;>
    first
    | exact False.elim hstep
    | exact fun h => OpenLocusState.noConfusion h
    | exact (by cases hstep)

/-- **Tri-Valued `OPEN_LOCUS` Architecture Theorem (`open_locus_tri_valued_architecture_sound_and_open`):**
Starting from `.knownSheng` under *guarded/revocable* probing (`openLocusProcess`):
1. `classifyOpenLocus` never misclassifies `novelOpen` or `collapsed` as `.inSheng` (zero false
   certification of unknowns), and no transition can jump directly from `.knownHazard` to
   `.knownSheng` (`known_hazard_blocked_from_direct_sheng`),
2. `Viability.Kernel openLocusProcess openLocusSafe .knownSheng` holds eternally, and
3. `OpenFuture openLocusProcess openLocusTargets .knownSheng` holds (`AG EF`: neither novel
   generative regimes nor verified core states are ever locked out; hazards re-enter `.novelOpen`
   via `.remediateToOpen` before promotion). -/
theorem open_locus_tri_valued_architecture_sound_and_open :
    (classifyOpenLocus .novelOpen = .openLocus ∧
      classifyOpenLocus .collapsed ≠ .inSheng ∧
      ∀ a, ¬ openLocusStep .knownHazard a .knownSheng) ∧
    Viability.Kernel openLocusProcess openLocusSafe .knownSheng ∧
    OpenFuture openLocusProcess openLocusTargets .knownSheng := by
  have hKernel : Viability.Kernel openLocusProcess openLocusSafe .knownSheng := by
    have hCert : Viability.Certificate openLocusProcess openLocusSafe openLocusSafe :=
      ⟨fun _ h => h, openLocus_nonCollapsed_inv⟩
    exact hCert.kernel (fun h => OpenLocusState.noConfusion h)
  have hOpen : OpenFuture openLocusProcess openLocusTargets .knownSheng := by
    intro t hreach g hg
    have htSafe : openLocusSafe t := hKernel t hreach
    cases t with
    | knownSheng =>
      cases hg with
      | inl hEq => exact hEq ▸ ⟨OpenLocusState.knownSheng, Reach.refl openLocusProcess OpenLocusState.knownSheng, rfl⟩
      | inr hEq =>
        exact hEq ▸ ⟨OpenLocusState.novelOpen,
          Reach.of_step (s := OpenLocusState.knownSheng) (a := OpenLocusAct.encounterNovel) rfl, rfl⟩
    | novelOpen =>
      cases hg with
      | inl hEq =>
        exact hEq ▸ ⟨OpenLocusState.knownSheng,
          Reach.of_step (s := OpenLocusState.novelOpen) (a := OpenLocusAct.promoteNovel) rfl, rfl⟩
      | inr hEq => exact hEq ▸ ⟨OpenLocusState.novelOpen, Reach.refl openLocusProcess OpenLocusState.novelOpen, rfl⟩
    | knownHazard =>
      cases hg with
      | inl hEq =>
        have hStep1 : openLocusProcess.step .knownHazard .remediateToOpen .novelOpen := rfl
        have hStep2 : openLocusProcess.step .novelOpen .promoteNovel .knownSheng := rfl
        exact hEq ▸ ⟨OpenLocusState.knownSheng, (Reach.of_step hStep1).trans (Reach.of_step hStep2), rfl⟩
      | inr hEq =>
        exact hEq ▸ ⟨OpenLocusState.novelOpen,
          Reach.of_step (s := OpenLocusState.knownHazard) (a := OpenLocusAct.remediateToOpen) rfl, rfl⟩
    | collapsed =>
      exact False.elim (htSafe rfl)
  exact ⟨⟨rfl, fun h => MapVerdict.noConfusion h, known_hazard_blocked_from_direct_sheng⟩, hKernel, hOpen⟩

/-- Contrast transition relation where probing in `.novelOpen` is *unguarded/irrevocable*:
extends `openLocusStep` by allowing a probe failure in `.novelOpen` to hit `.collapsed` directly
instead of staying revocably contained in `.knownHazard`. -/
def unboundedProbeStep (s : OpenLocusState) (a : OpenLocusAct) (t : OpenLocusState) : Prop :=
  openLocusStep s a t ∨ (s = .novelOpen ∧ a = .falsifyNovel ∧ t = .collapsed)

/-- Unguarded probing process contrasting with guarded/revocable `openLocusProcess`. -/
def unboundedProbeProcess : Generative.Process OpenLocusState OpenLocusAct :=
  ⟨unboundedProbeStep⟩

/-- **Non-Vacuous Unguarded-Probe Collapse Contrast (`unbounded_probe_reaches_collapsed`):**
Without the guarded/revocable probing discipline modeled by `openLocusProcess`, unguarded probing
of `.novelOpen` reaches `.collapsed` from `.knownSheng`, refuting
`Viability.Kernel unboundedProbeProcess openLocusSafe .knownSheng`. -/
theorem unbounded_probe_reaches_collapsed :
    Reach unboundedProbeProcess .knownSheng .collapsed ∧
    ¬ Viability.Kernel unboundedProbeProcess openLocusSafe .knownSheng := by
  have hStep1 : unboundedProbeProcess.step .knownSheng .encounterNovel .novelOpen :=
    Or.inl rfl
  have hStep2 : unboundedProbeProcess.step .novelOpen .falsifyNovel .collapsed :=
    Or.inr ⟨rfl, rfl, rfl⟩
  have hReach : Reach unboundedProbeProcess .knownSheng .collapsed :=
    (Reach.of_step hStep1).trans (Reach.of_step hStep2)
  exact ⟨hReach, fun hKer => hKer .collapsed hReach rfl⟩

/-! ## 3. Open-Map Unfolding & Finite-Prefix Epistemic Wall -/

/-- **Open-Map Unfolding Never Closes (`open_map_unfolding_never_closes_and_strictly_expands`):**
Instantiates `Becoming.Kernel.Diagonal.Unfolds` (`unfolding_unfolds` under `flip_moves`): at every
stage `n`, the diagonal gap remains unsaid; each newly revealed counterexample gap strictly expands
expressive scope and no later stage `n + 1 + k` ever collapses back to stage `n`. -/
theorem open_map_unfolding_never_closes_and_strictly_expands (n k : Nat) :
    (¬ Says Eq (unfolding n) (gap (fun b => !b) (unfolding n))) ∧
    (¬ Says Eq (unfolding n) (gap (fun b => !b) (unfolding (n + k)))) ∧
    (¬ ∀ g, Says Eq (unfolding (n + 1 + k)) g → Says Eq (unfolding n) g) :=
  ⟨unfolding_unfolds.incomplete flip_moves n,
   unfolding_unfolds.gap_new flip_moves n k,
   unfolding_unfolds.never_returns flip_moves n k⟩

/-- Recursive prefix list over `0..n` without `List.map_congr_left` (`0` axioms). -/
def prefixListAux (tr : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => tr n :: prefixListAux tr n

/-- Finite prefix list of length `T + 1` extracted from an infinite Boolean trajectory. -/
def prefixList (T : Nat) (tr : Nat → Bool) : List Bool :=
  prefixListAux tr (T + 1)

theorem prefixListAux_eq_of_agree {tr₁ tr₂ : Nat → Bool} :
    ∀ n, (∀ t, t < n → tr₁ t = tr₂ t) → prefixListAux tr₁ n = prefixListAux tr₂ n
  | 0, _ => rfl
  | n + 1, hAgree => by
    unfold prefixListAux
    have hHead : tr₁ n = tr₂ n := hAgree n (Nat.lt_succ_self n)
    have hTail : prefixListAux tr₁ n = prefixListAux tr₂ n :=
      prefixListAux_eq_of_agree n fun t ht => hAgree t (Nat.lt_succ_of_lt ht)
    rw [hHead, hTail]

theorem prefixList_eq_of_agree (T : Nat) {tr₁ tr₂ : Nat → Bool}
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    prefixList T tr₁ = prefixList T tr₂ :=
  prefixListAux_eq_of_agree (T + 1) fun t ht => hAgree t (Nat.le_of_lt_succ ht)

/-- Decidable boolean `t ≤ T` helper without relying on `Nat.ble` lemma names. -/
def leBool (t T : Nat) : Bool :=
  match Nat.decLe t T with
  | isTrue _ => true
  | isFalse _ => false

/-- **Finite Prefix Never Certifies Eternal `生` (`finite_prefix_never_certifies_eternal_sheng`):**
For any horizon `T : Nat` and any sound finite-prefix Boolean refuter `refutes : List Bool → Bool`
over infinite trajectories `Nat → Bool` (`∀ t, tr t = true`), a trajectory staying `true` through
`T` and collapsing at `T + 1` must be passed (`refutes = false`) at `T`. -/
theorem finite_prefix_never_certifies_eternal_sheng (T : Nat)
    (refutes : List Bool → Bool)
    (hSound : ∀ tr : Nat → Bool, (∀ t, tr t = true) → refutes (prefixList T tr) = false) :
    let tLateFail : Nat → Bool := fun t => leBool t T
    tLateFail (T + 1) = false ∧
    refutes (prefixList T tLateFail) = false := by
  intro tLateFail
  have hFail : tLateFail (T + 1) = false := by
    change leBool (T + 1) T = false
    unfold leBool
    cases hDec : Nat.decLe (T + 1) T with
    | isTrue h => exact False.elim (Nat.not_succ_le_self T h)
    | isFalse _ => rfl
  have hAgree : ∀ t, t ≤ T → (fun _ : Nat => true) t = tLateFail t := by
    intro t ht
    change true = leBool t T
    unfold leBool
    cases hDec : Nat.decLe t T with
    | isTrue _ => rfl
    | isFalse hNo => exact False.elim (hNo ht)
  have hPref : prefixList T (fun _ : Nat => true) = prefixList T tLateFail :=
    prefixList_eq_of_agree T hAgree
  exact ⟨hFail, FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := prefixList) T hPref (fun _ => rfl) refutes hSound⟩

end AlignmentLimits
