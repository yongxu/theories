import CorpusCoevolution.RenewalAndCollapse

/-!
# `OPEN_LOCUS` Stratum Isolation & Model-World / Is-Ought Boundaries (`CorpusCoevolution.Boundaries`)

Zero-axiom (`import Init`, `[]` axiom profile, `0` `sorry`) formalization of:
1. **`OPEN_LOCUS` promotion invariant (`PRC11` alignment):**
   - Unverified candidate words live strictly in `pendingS2` and never mutate `anchoredS1` carrier entries
     (`unverified_candidate_stays_isolated`).
   - Normative offers (`normOfferS3`) carry zero dynamical anchors (`norm_offer_never_gains_anchor`).
   - Only receipt-verified candidates promote cleanly from `pendingS2` to `anchoredS1` while keeping all
     three locus strata separated (`receipt_verified_promotion_preserves_consistency`).
2. **Model-World limit (`finite_gen_prefix_undecided`):**
   - No sound finite-horizon monitor on multi-generation co-evolution trajectories can rule out a
     silent post-horizon collapse (`Finite ⊭ Eternal`).
3. **Evaluative independence (`coevolution_dynamics_eval_indep`):**
   - A non-vacuous viable co-evolution configuration (`CoevViableConfig`) leaves external normative
     commitments (`Bool → Prop`) completely open (`Dynamics ⊭ Orientation`).

Not proved (Rule 2): real-world LLM semantic truthfulness without an external verifier, or
ethical choice over which concepts a civilization ought to preserve.
-/

namespace CorpusCoevolution.Boundaries

open CorpusCoevolution.Threshold

/-! ## Part 1: `OPEN_LOCUS` Stratum & Provenance Isolation Invariant -/

inductive LocusStratum where
  | pendingS2
  | anchoredS1
  | normOfferS3

structure LocusEntry where
  tokenId : Nat
  stratum : LocusStratum
  anchorIds : List Nat
  worldReceipt : Bool

def LocusInvariant (e : LocusEntry) : Prop :=
  (e.stratum = LocusStratum.anchoredS1 → e.worldReceipt = true) ∧
  (e.stratum = LocusStratum.normOfferS3 → e.anchorIds = [])

/-- Promoting a locus entry is permitted only when `worldReceipt = true` and `stratum = pendingS2`. -/
def promoteLocus (e : LocusEntry) (newAnchor : Nat) : LocusEntry :=
  match e.stratum with
  | LocusStratum.pendingS2 =>
    match e.worldReceipt with
    | true =>
      { tokenId := e.tokenId, stratum := LocusStratum.anchoredS1, anchorIds := [newAnchor], worldReceipt := true }
    | false => e
  | LocusStratum.anchoredS1 => e
  | LocusStratum.normOfferS3 => e

/-- **Unverified candidate isolation (`unverified_candidate_stays_isolated`):**
a candidate without a world receipt (`worldReceipt = false`) cannot be promoted into `anchoredS1`. -/
theorem unverified_candidate_stays_isolated (e : LocusEntry) (newAnchor : Nat)
    (hUnver : e.worldReceipt = false) (hNotS1 : e.stratum ≠ LocusStratum.anchoredS1) :
    (promoteLocus e newAnchor).stratum ≠ LocusStratum.anchoredS1 := by
  unfold promoteLocus
  rw [hUnver]
  cases hSt : e.stratum with
  | pendingS2 => exact hNotS1
  | anchoredS1 => exact hNotS1
  | normOfferS3 => exact hNotS1

/-- **Normative offer anchor emptiness (`norm_offer_never_gains_anchor`):**
`normOfferS3` entries retain zero dynamical anchors across any promotion attempt. -/
theorem norm_offer_never_gains_anchor (e : LocusEntry) (newAnchor : Nat)
    (hInv : LocusInvariant e) (hS3 : e.stratum = LocusStratum.normOfferS3) :
    (promoteLocus e newAnchor).anchorIds = [] := by
  unfold promoteLocus
  rw [hS3]
  exact hInv.2 hS3

/-- **Promotion preserves invariant (`receipt_verified_promotion_preserves_consistency`):** -/
theorem receipt_verified_promotion_preserves_consistency (e : LocusEntry) (newAnchor : Nat)
    (hInv : LocusInvariant e) :
    LocusInvariant (promoteLocus e newAnchor) := by
  unfold promoteLocus
  cases hSt : e.stratum with
  | pendingS2 =>
    cases hRec : e.worldReceipt with
    | false => exact hInv
    | true =>
      exact ⟨fun _ => rfl, fun h => by cases h⟩
  | anchoredS1 => exact hInv
  | normOfferS3 => exact hInv

/-! ## Part 2: Finite-Horizon Non-Certification (`验 ⊭`) & Evaluative Independence (`独 ⊭`) -/

structure CoevRun where
  errorTrace : Nat → Nat
  viableAt : Nat → Prop

def CoevSoundMonitor (mon : (Nat → Nat) → Nat → Bool) : Prop :=
  ∀ r : CoevRun, ∀ T : Nat, mon r.errorTrace T = true → ∀ n : Nat, r.viableAt n

theorem agrees_on_prefix_indist (mon : (Nat → Nat) → Nat → Bool) (T : Nat)
    (hLocal : ∀ f g : Nat → Nat, (∀ t, t ≤ T → f t = g t) → mon f T = mon g T)
    (r₁ r₂ : CoevRun) (hPrefix : ∀ t, t ≤ T → r₁.errorTrace t = r₂.errorTrace t) :
    mon r₁.errorTrace T = mon r₂.errorTrace T :=
  hLocal r₁.errorTrace r₂.errorTrace hPrefix

/-- **Finite-horizon non-certification (`finite_gen_prefix_undecided`):**
for any sound prefix monitor reading only `0..T`, a run that collapses at generation `T + 1`
cannot be certified at generation `T`, and any genuinely viable run sharing the prefix `0..T`
must likewise be left undecided (`mon exactCrit25Error T = false`). -/
theorem finite_gen_prefix_undecided (mon : (Nat → Nat) → Nat → Bool) (T : Nat)
    (hSound : CoevSoundMonitor mon)
    (hLocal : ∀ f g : Nat → Nat, (∀ t, t ≤ T → f t = g t) → mon f T = mon g T) :
    ∃ rBad : CoevRun,
      (∀ t, t ≤ T → rBad.errorTrace t = exactCrit25Error t) ∧
      ¬ rBad.viableAt (T + 1) ∧
      mon rBad.errorTrace T = false ∧
      mon exactCrit25Error T = false := by
  let rBad : CoevRun :=
    { errorTrace := fun t => cond (Nat.ble t T) (exactCrit25Error t) 999
      viableAt := fun n => n ≤ T }
  have hPref : ∀ t, t ≤ T → rBad.errorTrace t = exactCrit25Error t := by
    intro t ht
    have hBle : Nat.ble t T = true := by
      clear hSound hLocal
      induction t generalizing T with
      | zero => cases T <;> rfl
      | succ t' ih =>
        cases T with
        | zero => exact absurd ht (Nat.not_succ_le_zero t')
        | succ T' => exact ih T' (Nat.le_of_succ_le_succ ht)
    change cond (Nat.ble t T) (exactCrit25Error t) 999 = exactCrit25Error t
    rw [hBle]
    rfl
  have hNotViable : ¬ rBad.viableAt (T + 1) := by
    change ¬ (T + 1 ≤ T)
    exact Nat.not_succ_le_self T
  have hMonFalse : mon rBad.errorTrace T = false := by
    cases hVal : mon rBad.errorTrace T with
    | false => rfl
    | true => exact False.elim (hNotViable (hSound rBad T hVal (T + 1)))
  have hEqGood : mon exactCrit25Error T = mon rBad.errorTrace T :=
    hLocal exactCrit25Error rBad.errorTrace (fun t ht => (hPref t ht).symm)
  exact ⟨rBad, hPref, hNotViable, hMonFalse, Eq.trans hEqGood hMonFalse⟩

/-- Dynamical viability structure for multi-generation co-evolution (independent of any normative
orientation parameter `sig : Bool → Prop`). -/
structure CoevViableConfig where
  params : TrackingParams
  errorTrace : Nat → Nat
  hasWorldProvenance : Bool
  crit_ok : MeetsCriticalBandwidth params
  step_ok : SublinearDriftStep params errorTrace
  init_ok : errorTrace 0 ≤ params.delta
  prov_ok : hasWorldProvenance = true

def CoevConfigHolds (cfg : CoevViableConfig) : Prop :=
  ∀ n : Nat, cfg.errorTrace n ≤ cfg.params.delta

def UnrestrictedNorm (sig : Bool → Prop) : Prop :=
  ∀ b : Bool, sig b

def boundedRivalNorm (b : Bool) : Prop := b = true

theorem inhabited_coev_config_holds :
    ∃ cfg : CoevViableConfig, CoevConfigHolds cfg := by
  refine ⟨{
    params := critParams25
    errorTrace := exactCrit25Error
    hasWorldProvenance := true
    crit_ok := crit25_meets_bandwidth
    step_ok := exactCrit25_sublinear
    init_ok := Nat.le_of_ble_eq_true (by rfl)
    prov_ok := rfl
  }, ?_⟩
  exact exactCrit25_stays_viable

/-- **Evaluative independence (`coevolution_dynamics_eval_indep`):**
no dynamical law over `CoevViableConfig` (reading no evaluative parameter `sig : Bool → Prop`)
can entail `UnrestrictedNorm sig`, witnessed by `inhabited_coev_config_holds` and `boundedRivalNorm`. -/
theorem coevolution_dynamics_eval_indep (dynLaw : CoevViableConfig → Prop)
    (hWit : ∃ cfg : CoevViableConfig, dynLaw cfg) :
    ¬ (∀ (cfg : CoevViableConfig) (sig : Bool → Prop), dynLaw cfg → UnrestrictedNorm sig) := by
  intro hEnt
  rcases hWit with ⟨cfg, hDyn⟩
  have hUnr : UnrestrictedNorm boundedRivalNorm := hEnt cfg boundedRivalNorm hDyn
  have hFalse : boundedRivalNorm false := hUnr false
  cases hFalse

theorem coev_holds_eval_indep :
    ¬ (∀ (cfg : CoevViableConfig) (sig : Bool → Prop), CoevConfigHolds cfg → UnrestrictedNorm sig) :=
  coevolution_dynamics_eval_indep CoevConfigHolds inhabited_coev_config_holds

end CorpusCoevolution.Boundaries
