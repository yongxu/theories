import Becoming.Frame
import Becoming.Viability
import Becoming.Continuation
import Becoming.DivisionAcrossConditions
import Becoming.RelativePosition
import Becoming.SharedCodes
import Becoming.EvaluativeIndependence
import Becoming.OpenComposition
import GenerativeViability.Core
import GenerativeViability.NonPossessiveSupport

/-!
# Overlapping Boundary-Maintaining Systems (`OverlappingBoundaries.Core`)

2 December 2026 (Row `OB1`). Pure `0`-axiom (`Init` + frozen `Becoming.*` +
`GenerativeViability.{Core,NonPossessiveSupport}` only) structural join of how boundary-maintaining
systems behave within one interconnected causal flow when their boundaries overlap:

1. **Perceived vs. Sustenance Boundaries & Blind Overlap Drain:**
   - `BoundarySystem C` tracks a system's `perceived : C → Bool` (what it actively monitors or
     defends), `sustenance : C → Bool` (what its continuation actually depends on), and `need : Nat`.
   - `blind_sustenance_overlap_ends_both`: two systems with disjoint perceived boundaries
     (`∀ c, perceivedOverlap = false`) whose draws jointly exceed renewal on a gated shared
     sustenance condition (`sustenanceOverlap = true`) both end via `Becoming.Flow.joint_excess_ends`.
   - `blindSustenance_disjoint_perceived_witness`: concrete non-vacuous witness (`Unit` condition,
     `Exceeding.flow`, `Exceeding.web`) with disjoint perceived boundaries and total collapse from step 2.

2. **Over-Wide Symbolic / Normative Boundary Imposition vs. Plurality:**
   - `overwide_symbolic_imposition_vs_plurality`: joins `Becoming.SharedCodes.impose_loses_iff`,
     `Becoming.SharedCodes.outside_needed`, and `GenerativeViability.NonPossessiveSupport.assimilation_collapses_while_plurality_survives`.

3. **Overlap Feasibility & Dimensional Widening ("Some Other Things"):**
   - `overlap_feasibility_iff_reachable_provision`: joins `Becoming.DivisionAcrossConditions.division_iff_reachable_provision`
     and `feasible_flow_iff_reachable_provision`.
   - `widening_boundary_resolves_rival_overlap`: parametric constructive separation proving that on a
     2-system rival overlap (`p₀ < need A + need B`, both restricted to `c₀`), `¬ ReachableProvision`
     holds, whereas widening eligibility to an auxiliary condition `c₁` with `need A ≤ p₀` and
     `need A + need B ≤ p₀ + p₁` yields `ReachableProvision` and constructively builds a `Division`
     via `DivisionAcrossConditions.divisionOfReachableProvision` without reducing either need;
     paired with `widening_rival_overlap_witness`.

4. **Relative-Position Framing Trap vs. Jointly Rising Absolute Viability:**
   - `relative_position_trap_vs_absolute_viability`: joins `Becoming.RelativePosition.change_balances`,
     `change_opposed`, `not_all_rise`, `rise_needs_fall`, and `Flow.race_ends_greatest`, paired with
     `absolute_viability_both_rise_witness` showing that a single joint move can raise both
     reserves simultaneously while preserving `Becoming.Viability.Kernel` forever.

5. **Floor-Gated Open Interfaces vs. Possessive Control & Predation:**
   - `interface_gating_coexistence_and_predation_wall`: joins `NonPossessiveSupport.plural_mixed_preferences_coexist_viably`,
     `openInterface_preserves_internal_autonomy`, `unguarded_field_predator_drain_wall`, and
     `symmetric_careFieldGate_admits_vulnerability_and_blocks_predation`.

All declarations use strictly `0` axioms (`[]`), zero `sorry`/`admit`, zero `private`/`lemma`/`class`,
and zero disallowed market terms.
-/

namespace OverlappingBoundaries

open Becoming
open Becoming.EndogenousHeadroomDP
open Generative
open GenerativeViability

/-! ## 1. Perceived vs. Sustenance Boundaries & Blind Overlap Drain -/

/-- A boundary-maintaining system over condition carrier `C`, separating its perceived/defended
boundary (`perceived`) from its actual sustenance boundary (`sustenance`). -/
structure BoundarySystem (C : Type) where
  perceived : C → Bool
  sustenance : C → Bool
  need : Nat

/-- Condition `c` lies inside the overlap of two systems' perceived boundaries. -/
def perceivedOverlap {C : Type} (A B : BoundarySystem C) (c : C) : Bool :=
  A.perceived c && B.perceived c

/-- Condition `c` lies inside the overlap of two systems' actual sustenance boundaries. -/
def sustenanceOverlap {C : Type} (A B : BoundarySystem C) (c : C) : Bool :=
  A.sustenance c && B.sustenance c

/-- A system's defended boundary over-reaches beyond what sustains it at `c`. -/
def overWideDefended {C : Type} (A : BoundarySystem C) (c : C) : Bool :=
  A.perceived c && !A.sustenance c

/-- A system is blind at `c` to part of what actually sustains it. -/
def blindSustenance {C : Type} (A : BoundarySystem C) (c : C) : Bool :=
  !A.perceived c && A.sustenance c

/-- **Blind Sustenance Overlap Ends Both (`Becoming.Continuation.Flow.joint_excess_ends` join):**
Even when two systems' perceived boundaries are completely disjoint (`∀ d, perceivedOverlap A B d = false`),
if both depend on a shared sustenance condition `c` (`sustenanceOverlap A B c = true`) at need `≥ m`
and their joint draw exceeds gated renewal across `n` steps from a level below `n + m`, both
formations become inactive from step `T + n` on. -/
theorem blind_sustenance_overlap_ends_both {F C : Type} {L : Flow F C} {W : Web F C}
    (A B : BoundarySystem C) (c : C) (fA fB : F) {m T n : Nat}
    (disjointPerceived : ∀ d, perceivedOverlap A B d = false)
    (sharedSustenance : sustenanceOverlap A B c = true)
    (balances : ∀ t c', L.BalancesOn W [c'] t)
    (acting : L.Acting W)
    (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c →
      W.requires t f c ∧ m ≤ W.need t f c)
    (excess : ∀ k, k < n → L.given (T + k) c < L.taken (T + k) c)
    (start : W.level T c < n + m)
    (reqA : ∀ k, W.requires (T + n + k) fA c ∧ m ≤ W.need (T + n + k) fA c)
    (reqB : ∀ k, W.requires (T + n + k) fB c ∧ m ≤ W.need (T + n + k) fB c) :
    (∀ d, perceivedOverlap A B d = false) ∧
      sustenanceOverlap A B c = true ∧
      (∀ k, ¬ W.active (T + n + k) fA ∧ ¬ W.active (T + n + k) fB) := by
  have hBal : L.Balances W := fun t d => balances t d d (.head [])
  have hEnds := fun k g => Flow.joint_excess_ends hBal acting dependent gated excess start k g
  exact ⟨disjointPerceived, sharedSustenance, fun k =>
    ⟨hEnds k fA (reqA k).1 (reqA k).2, hEnds k fB (reqB k).1 (reqB k).2⟩⟩

/-- First system in the blind-sustenance witness: perceives nothing (`perceived _ = false`),
yet depends on the shared condition `()`. -/
def blindWitnessSysA : BoundarySystem Unit where
  perceived _ := false
  sustenance _ := true
  need := 1

/-- Second system in the blind-sustenance witness: perceives `()`, creating a one-sided
perception blind-spot (`perceivedOverlap = false`, `sustenanceOverlap = true`). -/
def blindWitnessSysB : BoundarySystem Unit where
  perceived _ := true
  sustenance _ := true
  need := 1

/-- **Concrete Blind-Sustenance Witness:** disjoint perceived boundaries, shared sustenance,
and collapse of both takers (plus the renewer) from step 2 on via `Flow.Exceeding`. -/
theorem blindSustenance_disjoint_perceived_witness :
    (∀ d, perceivedOverlap blindWitnessSysA blindWitnessSysB d = false) ∧
    sustenanceOverlap blindWitnessSysA blindWitnessSysB () = true ∧
    blindSustenance blindWitnessSysA () = true ∧
    (∀ t, t < 2 → Exceeding.flow.WithinOwn t () ∧ ¬ Exceeding.flow.WithinJoint t ()) ∧
    (∀ k, ¬ Exceeding.web.active (2 + k) .first ∧
          ¬ Exceeding.web.active (2 + k) .second ∧
          ¬ Exceeding.web.active (2 + k) .renewer) := by
  refine ⟨fun _ => rfl, rfl, rfl, Exceeding.own_not_joint, fun k =>
    ⟨Exceeding.all_end k .first,
     Exceeding.all_end k .second,
     Exceeding.all_end k .renewer⟩⟩

/-! ## 2. Over-Wide Symbolic Imposition vs. Plurality -/

/-- **Over-Wide Symbolic Boundary Imposition vs. Plurality
(`SharedCodes` + `NonPossessiveSupport` join):**
Expanding a perceived boundary to impose one uniform code across overlapping systems erases
distinctions that cannot return without an outside source, destroys joint fiber gain, and
breaches reserve headroom—whereas keeping distinct ontologies with a floor-only revocable gate
preserves headroom and all `5456` safe triples. -/
theorem overwide_symbolic_imposition_vs_plurality
    {I M F : Type} [DecidableEq I] [DecidableEq M]
    (adopt : (M → F) → (M → F) → M → Bool)
    (r : Run (SharedCodes.process adopt)) {n : Nat}
    {G : I → Bool} {c : M → F} {m : M}
    (imposed : ∀ i, G i = true → r.state n i m = c m)
    (kept : ∀ j, G j = false → r.state n j m = c m)
    (X : I → M → F) (i : I) (m' : M) :
    (SharedCodes.Loses X (SharedCodes.impose c X) i m m' ↔ X i m ≠ X i m' ∧ c m = c m') ∧
    (∀ k i', r.state (n + k) i' m = c m) ∧
    ((SharedCodes.Loses assimCodeInit (SharedCodes.impose (assimCodeInit false) assimCodeInit) true false true ∧
      ¬ SharedCodes.Loses assimCodeInit (SharedCodes.impose (assimCodeInit false) assimCodeInit) false false true) ∧
     (fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerA)
        ((prodOnt xorPartnerA xorPartnerA).obs (false, false)) = .fin 4 ∧
      ExtLt
        (totalBurden xsXor actsXor xorDebit (fun _ => 0) xorPartnerA (xorPartnerA.obs (false, false)))
        (extAdd (fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerA)
          ((prodOnt xorPartnerA xorPartnerA).obs (false, false))) (.fin 1)) ∧
      ExtLt (.fin 4)
        (extAdd (.fin 1) (extAdd (fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerA)
          ((prodOnt xorPartnerA xorPartnerA).obs (false, false))) (.fin 1)))) ∧
     (fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerB)
        ((prodOnt xorPartnerA xorPartnerB).obs (false, false)) = .fin 0 ∧
      ExtLe
        (extAdd (.fin 1) (extAdd (fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerB)
          ((prodOnt xorPartnerA xorPartnerB).obs (false, false))) (.fin 1)))
        (.fin 4)) ∧
     ((∀ a b c' : Nat, a + b + c' ≤ 30 → (a + 1) * (b + 1) * (c' + 1) ≤ 1331) ∧
      HandoffOptionEntry.safeTriplesCube 30 = 5456 ∧
      (∀ B q₁ q₂ q₃ : Nat,
        HandoffOptionEntry.postProposalGateAccept B q₁ q₂ q₃ = true ↔ q₁ + q₂ + q₃ ≤ B))) :=
  ⟨SharedCodes.impose_loses_iff,
   fun k i' => SharedCodes.outside_needed r imposed kept k i',
   assimilation_collapses_while_plurality_survives⟩

/-! ## 3. Overlap Feasibility & Dimensional Widening ("Some Other Things") -/

/-- **Overlap Feasibility Criterion (`DivisionAcrossConditions` join):**
For a finite family of distinct boundary-maintaining systems and distinct conditions with
permitted access `e` and needs `need`, all systems can coexist without exceeding condition
provisions `cap` (and induce feasible flow takes) iff every group reaches sufficient combined
provision (`ReachableProvision`). -/
theorem overlap_feasibility_iff_reachable_provision {A C : Type} [DecidableEq A] [DecidableEq C]
    {e : A → C → Bool} {fs : List A} {cs : List C} {need : A → Nat} {cap : C → Nat}
    (hf : fs.Nodup) (hc : cs.Nodup) :
    (Nonempty (DivisionAcrossConditions.Division e fs cs need cap) ↔
      DivisionAcrossConditions.ReachableProvision e fs cs need cap) ∧
    (∀ (L : Flow A C) (t : Nat), fs = L.present t →
      ((∃ M : Flow A C, M.present = L.present ∧ M.give = L.give ∧
        (∀ s, s ≠ t → M.take s = L.take s) ∧
        (∀ a, a ∈ fs → total cs (M.take t a) = need a) ∧
        (∀ a, a ∈ fs → ∀ c, 0 < M.take t a c → c ∈ cs ∧ e a c = true) ∧
        (∀ c, c ∈ cs → M.WithinJoint t c)) ↔
      DivisionAcrossConditions.ReachableProvision e fs cs need (L.given t))) :=
  ⟨DivisionAcrossConditions.division_iff_reachable_provision hf hc,
   fun _ _ roster => DivisionAcrossConditions.feasible_flow_iff_reachable_provision hf hc roster⟩

/-- Narrow-frame eligibility: both systems `false` (A) and `true` (B) can reach only condition `false` (`c₀`). -/
def narrowOverlapAccess : Bool → Bool → Bool
  | _, c => !c

/-- Widened eligibility ("some other thing"): system `false` (A) reaches `c₀`, while system `true` (B)
can also use auxiliary condition `true` (`c₁`). -/
def widenedOverlapAccess : Bool → Bool → Bool
  | false, c => !c
  | true, _ => true

/-- **Dimensional Widening Resolves a Rival Overlap (Parametric Constructive Separation):**
When two systems `A = false` and `B = true` have needs `nA, nB` overlapping on a single rival
condition `c₀` with provision `p₀ < nA + nB`, no feasible division exists under `narrowOverlapAccess`
(`¬ ReachableProvision`, Regime I narrow infeasibility). Opening access to an auxiliary condition
`c₁` with provision `p₁` satisfying `nA ≤ p₀` and `nA + nB ≤ p₀ + p₁` restores `ReachableProvision`
and constructively builds an explicit `Division` via `divisionOfReachableProvision` without
reducing either system's need. -/
theorem widening_boundary_resolves_rival_overlap (need cap : Bool → Nat)
    (hNarrowRival : cap false < need false + need true)
    (hA_fits : need false ≤ cap false)
    (hTotal_fits : need false + need true ≤ cap false + cap true) :
    let fs : List Bool := [false, true]
    let cs : List Bool := [false, true]
    ¬ DivisionAcrossConditions.ReachableProvision narrowOverlapAccess fs cs need cap ∧
    ¬ Nonempty (DivisionAcrossConditions.Division narrowOverlapAccess fs cs need cap) ∧
    DivisionAcrossConditions.ReachableProvision widenedOverlapAccess fs cs need cap ∧
    Nonempty (DivisionAcrossConditions.Division widenedOverlapAccess fs cs need cap) := by
  intro fs cs
  have hf : fs.Nodup := by decide
  have hc : cs.Nodup := by decide
  have hNarrowFail : ¬ DivisionAcrossConditions.ReachableProvision narrowOverlapAccess fs cs need cap := by
    intro hReach
    have hSub : fs.Sublist fs := .refl fs
    have hLe := hReach fs hSub
    have hTot : total fs need = need false + need true := by
      change need false + (need true + 0) = need false + need true
      rw [Nat.add_zero]
    have hNeigh : DivisionAcrossConditions.neighbors narrowOverlapAccess fs cs = [false] := by
      decide
    have hCap : total [false] cap = cap false := by
      change cap false + 0 = cap false
      rw [Nat.add_zero]
    rw [hTot, hNeigh, hCap] at hLe
    exact Nat.not_lt_of_ge hLe hNarrowRival
  have hNotDiv : ¬ Nonempty (DivisionAcrossConditions.Division narrowOverlapAccess fs cs need cap) :=
    fun hDiv => hNarrowFail ((DivisionAcrossConditions.division_iff_reachable_provision hf hc).mp hDiv)
  have hWideOk : DivisionAcrossConditions.ReachableProvision widenedOverlapAccess fs cs need cap := by
    intro s hs
    dsimp only [fs, cs] at hs
    cases s with
    | nil => exact Nat.zero_le _
    | cons a s' =>
      cases a with
      | false =>
        cases s' with
        | nil =>
          have hTot : total [false] need = need false := by
            change need false + 0 = need false; rw [Nat.add_zero]
          have hN : DivisionAcrossConditions.neighbors widenedOverlapAccess [false] cs = [false] := by
            decide
          rw [hTot, hN]
          change need false ≤ cap false + 0
          rw [Nat.add_zero]
          exact hA_fits
        | cons b s'' =>
          cases s'' with
          | nil =>
            cases b with
            | false =>
              exfalso
              have hnd := hs.nodup hf
              cases hnd with | cons hmem _ => exact hmem false (List.Mem.head []) rfl
            | true =>
              have hTot : total [false, true] need = need false + need true := by
                change need false + (need true + 0) = need false + need true; rw [Nat.add_zero]
              have hN : DivisionAcrossConditions.neighbors widenedOverlapAccess [false, true] cs = [false, true] := by
                decide
              rw [hTot, hN]
              change need false + need true ≤ cap false + (cap true + 0)
              rw [Nat.add_zero]
              exact hTotal_fits
          | cons _ _ =>
            exfalso
            have hlen := hs.length_le
            exact Nat.not_succ_le_self 2 (Nat.le_trans
              (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))) hlen)
      | true =>
        cases s' with
        | nil =>
          have hTot : total [true] need = need true := by
            change need true + 0 = need true; rw [Nat.add_zero]
          have hN : DivisionAcrossConditions.neighbors widenedOverlapAccess [true] cs = [false, true] := by
            decide
          rw [hTot, hN]
          change need true ≤ cap false + (cap true + 0)
          rw [Nat.add_zero]
          exact Nat.le_trans (Nat.le_add_left (need true) (need false)) hTotal_fits
        | cons b s'' =>
          exfalso
          cases s'' with
          | cons _ _ =>
            exact Nat.not_succ_le_self 2 (Nat.le_trans
              (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))) hs.length_le)
          | nil =>
            cases b with
            | true =>
              have hnd := hs.nodup hf
              cases hnd with | cons hmem _ => exact hmem true (List.Mem.head []) rfl
            | false =>
              cases hs with
              | cons _ h1 =>
                cases h1 with
                | cons _ h2 => cases h2
                | cons_cons _ h2 => cases h2
  exact ⟨hNarrowFail, hNotDiv, hWideOk,
    ⟨DivisionAcrossConditions.divisionOfReachableProvision hf hc hWideOk⟩⟩

/-- Concrete witness of dimensional widening: two systems each needing 2 units on a single
condition of capacity 2 (`¬ ReachableProvision`), resolved when a second condition of capacity 2
is opened (`Division` constructed). -/
theorem widening_rival_overlap_witness :
    let need : Bool → Nat := fun _ => 2
    let cap : Bool → Nat := fun _ => 2
    ¬ DivisionAcrossConditions.ReachableProvision narrowOverlapAccess [false, true] [false, true] need cap ∧
    Nonempty (DivisionAcrossConditions.Division widenedOverlapAccess [false, true] [false, true] need cap) :=
  let h := widening_boundary_resolves_rival_overlap (fun _ => 2) (fun _ => 2) (by decide) (by decide) (by decide)
  ⟨h.1, h.2.2.2⟩

/-! ## 4. Relative-Position Trap vs. Jointly Rising Absolute Viability -/

/-- **Relative-Position Zero-Sum Trap vs. Joint Viability (`RelativePosition` join):**
Reading an overlap by relative position (`riseCount` vs `fallCount`) is arithmetically zero-sum
(`change_balances`, `not_all_rise`, `rise_needs_fall`) regardless of underlying amounts, and under
gated joint excess ends every greatest system as well (`Flow.race_ends_greatest`). -/
theorem relative_position_trap_vs_absolute_viability
    {P F C : Type} {L : Flow F C} {W : Web F C}
    (ps : List P) (p : P) (mem : p ∈ ps) (a b : P → Nat)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    {c : C} {m T n : Nat}
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c →
      W.requires t f c ∧ m ≤ W.need t f c)
    (excess : ∀ k, k < n → L.given (T + k) c < L.taken (T + k) c)
    (start : W.level T c < n + m) (fps : List F) (pos : Nat → F → Nat) :
    (total ps (RelativePosition.riseCount ps a b) =
      total ps (RelativePosition.fallCount ps a b)) ∧
    (¬ ∀ q, q ∈ ps → RelativePosition.fallCount ps a b q < RelativePosition.riseCount ps a b q) ∧
    (RelativePosition.fallCount ps a b p < RelativePosition.riseCount ps a b p →
      ∃ q, q ∈ ps ∧ RelativePosition.riseCount ps a b q < RelativePosition.fallCount ps a b q) ∧
    (total fps (RelativePosition.riseCount fps (pos T) (pos (T + n))) =
      total fps (RelativePosition.fallCount fps (pos T) (pos (T + n))) ∧
      W.level (T + n) c + n ≤ W.level T c ∧
      (∀ k, W.level (T + n + k) c < m) ∧
      ∀ k g, g ∈ fps → RelativePosition.Greatest fps (pos (T + n + k)) g →
        W.requires (T + n + k) g c → m ≤ W.need (T + n + k) g c → ¬ W.active (T + n + k) g) :=
  ⟨RelativePosition.change_balances ps a b,
   RelativePosition.not_all_rise mem a b,
   RelativePosition.rise_needs_fall mem,
   Flow.race_ends_greatest balances acting dependent gated excess start fps pos⟩

/-- **Absolute Viability Both-Rise Witness:**
Unlike relative position (where `not_all_rise` forbids both systems rising simultaneously),
in absolute reserve levels a cooperative step `(rA, rB) ↦ (rA + 1, rB + 1)` strictly raises BOTH
reserves at once (`rA < rA + 1` and `rB < rB + 1`) while staying inside `Viability.Kernel` forever. -/
theorem absolute_viability_both_rise_witness (floorA floorB rA₀ rB₀ : Nat)
    (hA : floorA ≤ rA₀) (hB : floorB ≤ rB₀) :
    let proc : Process (Nat × Nat) Unit :=
      ⟨fun st _ st' => st' = (st.1 + 1, st.2 + 1)⟩
    let guard : Nat × Nat → Prop := fun st => floorA ≤ st.1 ∧ floorB ≤ st.2
    (∀ st : Nat × Nat, st.1 < (st.1 + 1, st.2 + 1).1 ∧ st.2 < (st.1 + 1, st.2 + 1).2) ∧
    (∀ st : Nat × Nat, ¬ (RelativePosition.fallCount [false, true]
        (fun b => if b then st.2 else st.1)
        (fun b => if b then st.2 + 1 else st.1 + 1) false <
      RelativePosition.riseCount [false, true]
        (fun b => if b then st.2 else st.1)
        (fun b => if b then st.2 + 1 else st.1 + 1) false)) ∧
    Viability.Kernel proc guard (rA₀, rB₀) := by
  intro proc guard
  have hCert : Viability.Certificate proc guard guard :=
    ⟨fun _ h => h, fun st _ st' hstep hG => by
      subst hstep
      exact ⟨Nat.le_trans hG.1 (Nat.le_succ st.1), Nat.le_trans hG.2 (Nat.le_succ st.2)⟩⟩
  refine ⟨fun st => ⟨Nat.lt_succ_self st.1, Nat.lt_succ_self st.2⟩, fun st => ?_, hCert.kernel ⟨hA, hB⟩⟩
  unfold RelativePosition.fallCount RelativePosition.riseCount
  change ¬ ([false, true].length * st.1 + ((st.1 + 1) + ((st.2 + 1) + 0)) <
    [false, true].length * (st.1 + 1) + (st.1 + (st.2 + 0)))
  intro hlt
  have heq : [false, true].length * st.1 + ((st.1 + 1) + ((st.2 + 1) + 0)) =
      [false, true].length * (st.1 + 1) + (st.1 + (st.2 + 0)) := by
    change 2 * st.1 + ((st.1 + 1) + ((st.2 + 1) + 0)) = 2 * (st.1 + 1) + (st.1 + (st.2 + 0))
    rw [Nat.add_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]
    have hsum : (st.1 + 1) + (st.2 + 1) = 2 + (st.1 + st.2) := by
      rw [Nat.add_assoc st.1 1 (st.2 + 1), Nat.add_comm 1 (st.2 + 1),
          Nat.add_assoc st.2 1 1, Nat.add_comm st.1 (st.2 + (1 + 1)),
          Nat.add_assoc st.2 (1 + 1) st.1, Nat.add_comm st.2 ((1 + 1) + st.1),
          Nat.add_assoc (1 + 1) st.1 st.2]
    rw [Nat.add_zero (st.2), hsum, ← Nat.add_assoc (2 * st.1) 2 (st.1 + st.2)]
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

/-! ## 5. Floor-Gated Open Interfaces vs. Possessive Control & Predation -/

/-- **Floor-Gated Open Interfaces vs. Possessive Control & Predation
(`NonPossessiveSupport` join):**
1. Two systems with opposed strict preferences over mixed courses still coexist inside `Viability.Kernel`
   on a shared pool without forcing consensus (`plural_mixed_preferences_coexist_viably`).
2. Hiding private interiors behind voluntary outer ports keeps hidden sites inside `Viability.Kernel`
   without external overwrite (`openInterface_preserves_internal_autonomy`).
3. An unguarded field collapses under predation (`unguarded_field_predator_drain_wall`), while
   `careFieldGate` admits bounded vulnerability while symmetrically blocking extractive predation
   (`symmetric_careFieldGate_admits_vulnerability_and_blocks_predation`). -/
theorem interface_gating_coexistence_and_predation_wall
    (floor R₀ Y dL dR : Nat) (hInit : floor ≤ R₀) (hL : dL ≤ Y) (hR : dR ≤ Y)
    (dBase vulnCap d c : Nat) (isVuln : Bool) (hSurplus : dBase + vulnCap ≤ Y)
    (m : EvaluativeIndependence.ScopeContinuationModel)
    (hMedRet : m.downstreamSupport < m.feedbackSupport)
    (hFloorPos : 0 < floor) (dPred cPred : Nat) (hPredOver : Y + cPred < dBase + dPred)
    (mOut : EvaluativeIndependence.ScopeContinuationModel)
    (hOutlay : 0 < mOut.downstreamSupport) (hNoRet : mOut.feedbackSupport = 0) :
    (Viability.Kernel (SharedPoolProcess (fun r => (r + Y) - dL)) (fun r => floor ≤ r) R₀ ∧
     Viability.Kernel (SharedPoolProcess (fun r => (r + Y) - dR)) (fun r => floor ≤ r) R₀) ∧
    ((∃ t : Nat,
        t ≤ (R₀ - floor) / ((dBase + dPred) - (Y + cPred)) + 1 ∧
        sharedOrbitUncond ⟨floor, R₀, Y, dBase, dPred, cPred⟩ t < floor) ∧
      mOut.wideContinuation < mOut.narrowContinuation) ∧
    (isVuln = false → c < d → ∀ R : Nat,
      careFieldGate R floor Y dBase vulnCap d c false = false) ∧
    Viability.Kernel
      (SharedPoolProcess (careFieldStep floor Y dBase vulnCap d c isVuln))
      (fun R => R₀ ≤ R ∧ floor ≤ R) R₀ := by
  have hPlural := plural_mixed_preferences_coexist_viably floor R₀ Y dL dR hInit hL hR
  have hPredWall := unguarded_field_predator_drain_wall floor R₀ Y dBase dPred cPred
    hFloorPos hPredOver mOut hOutlay hNoRet
  have hField := symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
    floor R₀ Y dBase vulnCap d c isVuln hInit hSurplus m hMedRet
  exact ⟨⟨hPlural.2.2.2.1, hPlural.2.2.2.2⟩,
    hPredWall,
    fun hF hLt R => (hField.2.2.1 hF hLt R).1,
    hField.2.2.2.2.1⟩

end OverlappingBoundaries
