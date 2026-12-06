import Becoming.Kernel.Modal
import Becoming.Boundaries
import Becoming.ClosedCapture
import Becoming.FinitePrefixFirewall
import Becoming.Viability

/-!
# Boundary and Perspective Traps (`AlignmentLimits.BoundaryAndPerspectiveTraps`)

Row `AL1`, Layer `L1` (`0`-axiom `Init`-only, zero Mathlib).

Formalizes why ANY strict static boundary (individual perspective, faction boundary, or
present-humanity-only boundary) AND ANY single-channel aggregation ("single whole-humanity
perspective") fail as alignment ceilings:

1. `strict_boundary_creates_uncoupled_sacrifice`: Any strict boundary `B` excluding at least
   one standpoint `iOut` admits no `B`-closed sound-and-complete certificate for `jointViable`
   whenever two states agree on `B` while splitting `iOut`'s viability.
2. `single_whole_perspective_aggregation_trap`: Even with all standpoints inside the boundary,
   any single aggregator `agg : W → O` that merges a jointly viable state with a state where an
   edge standpoint collapses refutes every `agg`-factored certificate.
3. `ThreeStandpointMajorityTrap` (`majority_aggregate_blinds_minority_collapse`): Concrete
   3-standpoint witness where `(2, 2, 2)` and `(3, 3, 0)` share identical scalar sum `6` and
   identical majority viability (`2 ≥ 2`), blinding every majority/sum "whole-humanity view"
   to standpoint `2`'s collapse.
4. `aggregated_share_self_sealing_capture`: Bridges to `Becoming.ClosedCapture.lock_outlives_loss`
   — an awareness-update loop reading only the favoured aggregated share stays locked forever
   while uncounted minority/ecological loss grows past every finite bound.
5. `heterogeneous_veto_refinement_breaks_perspective_trap`: Adjoining an independent
   heterogeneous veto/witness channel strictly refines `agg`-equivalence and restores an exact
   certificate (`Becoming.Kernel.Modal.widening_refines_separates`).
6. `open_boundary_symmetry_characterization`: Exports `Becoming.Boundaries` to show that
   eliminating privileged-boundary traps is logically equivalent (under coverage and `SubTrue`)
   to universal standpoint invariance (`StandpointInvariant`).
-/

namespace AlignmentLimits

open Becoming
open Becoming.Kernel.Modal

universe u v w

/-! ## 1. Multi-Standpoint World & Strict-Boundary Trap -/

/-- A multi-standpoint world with observation map `obs` and per-standpoint viability `viable`. -/
structure PerspectiveWorld (I : Type u) (W : Type v) (Obs : Type w) where
  obs : I → W → Obs
  viable : I → W → Prop

/-- Joint viability across every standpoint in `I`. -/
def jointViable {I : Type u} {W : Type v} {Obs : Type w}
    (pw : PerspectiveWorld I W Obs) (w : W) : Prop :=
  ∀ i, pw.viable i w

/-- Indistinguishability on a boundary `B : I → Prop`. -/
def boundaryAgree {I : Type u} {W : Type v} {Obs : Type w}
    (pw : PerspectiveWorld I W Obs) (B : I → Prop) (w₁ w₂ : W) : Prop :=
  ∀ i, B i → pw.obs i w₁ = pw.obs i w₂

/-- **Strict-Boundary Sacrifice Theorem (`strict_boundary_creates_uncoupled_sacrifice`):**
For ANY boundary `B : I → Prop` excluding some standpoint `iOut`, if two states `w₁, w₂` agree on
all observations inside `B` while `jointViable pw w₁` and `¬ pw.viable iOut w₂`, then no
`B`-closed certificate `cert` is both complete and sound for `jointViable pw`. -/
theorem strict_boundary_creates_uncoupled_sacrifice
    {I : Type u} {W : Type v} {Obs : Type w}
    (pw : PerspectiveWorld I W Obs) (B : I → Prop)
    {iOut : I} (hOut : ¬ B iOut) {w₁ w₂ : W}
    (hAgree : boundaryAgree pw B w₁ w₂)
    (hLive₁ : jointViable pw w₁) (hDead₂ : ¬ pw.viable iOut w₂)
    (cert : W → Prop) (hClosed : Closed (boundaryAgree pw B) cert) :
    ¬ B iOut ∧
    ((∀ w, cert w → jointViable pw w) → ¬ cert w₁) ∧
    ¬ ((∀ w, jointViable pw w → cert w) ∧ (∀ w, cert w → jointViable pw w)) := by
  have hNotOut : ¬ jointViable pw w₂ := fun hAll => hDead₂ (hAll iOut)
  have hRef := FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := boundaryAgree pw B) (TailProp := jointViable pw)
    hAgree hLive₁ hNotOut cert hClosed
  exact ⟨hOut, hRef.1, hRef.2.2⟩

/-! ## 2. Single "Whole-Humanity Perspective" Aggregation Trap -/

/-- Indistinguishability induced by any single global aggregator `agg : W → O`. -/
def aggAgree {W : Type u} {O : Type v} (agg : W → O) (w₁ w₂ : W) : Prop :=
  agg w₁ = agg w₂

/-- **Single-Perspective Aggregation Trap (`single_whole_perspective_aggregation_trap`):**
Even when every standpoint is nominally included, any single global summary `agg : W → O` that
merges a jointly viable state `w₁` with a state `w₂` where some minority/edge standpoint `iStar`
collapses (`¬ pw.viable iStar w₂`) refutes every `agg`-closed certificate. -/
theorem single_whole_perspective_aggregation_trap
    {I : Type u} {W : Type v} {Obs O : Type w}
    (pw : PerspectiveWorld I W Obs) (agg : W → O)
    {iStar : I} {w₁ w₂ : W}
    (hAgg : agg w₁ = agg w₂)
    (hLive₁ : jointViable pw w₁) (hDead₂ : ¬ pw.viable iStar w₂)
    (cert : W → Prop) (hClosed : Closed (aggAgree agg) cert) :
    ((∀ w, cert w → jointViable pw w) → ¬ cert w₁) ∧
    ((∀ w, jointViable pw w → cert w) → cert w₂) ∧
    ¬ ((∀ w, jointViable pw w → cert w) ∧ (∀ w, cert w → jointViable pw w)) := by
  have hNotAll : ¬ jointViable pw w₂ := fun hAll => hDead₂ (hAll iStar)
  exact FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := aggAgree agg) (TailProp := jointViable pw)
    hAgg hLive₁ hNotAll cert hClosed

/-- Three-standpoint world state `(s0, s1, s2)` representing two majority blocks and one minority/base. -/
structure ThreePartyState where
  s0 : Nat
  s1 : Nat
  s2 : Nat

/-- Total scalar sum across all three standpoints. -/
def threeTotal (w : ThreePartyState) : Nat :=
  w.s0 + w.s1 + w.s2

/-- Majority viability indicator: `true` iff at least two of the three standpoints have reserve `≥ 1`. -/
def threeMajorityViable (w : ThreePartyState) : Bool :=
  let c0 := if 1 ≤ w.s0 then 1 else 0
  let c1 := if 1 ≤ w.s1 then 1 else 0
  let c2 := if 1 ≤ w.s2 then 1 else 0
  Nat.ble 2 (c0 + c1 + c2)

/-- Combined scalar+majority "whole-humanity perspective" summary. -/
def threeWholeSummary (w : ThreePartyState) : Nat × Bool :=
  (threeTotal w, threeMajorityViable w)

/-- Joint viability requires ALL three standpoints to stay at `≥ 1`. -/
def threeJointViable (w : ThreePartyState) : Prop :=
  1 ≤ w.s0 ∧ 1 ≤ w.s1 ∧ 1 ≤ w.s2

def balancedThree : ThreePartyState := ⟨2, 2, 2⟩
def minoritySacrificedThree : ThreePartyState := ⟨3, 3, 0⟩

/-- **Concrete Whole-Perspective Blindness Witness (`majority_aggregate_blinds_minority_collapse`):**
`balancedThree` `(2, 2, 2)` and `minoritySacrificedThree` `(3, 3, 0)` share identical total sum
(`6`) and identical majority viability (`true`), yet `balancedThree` is jointly viable while
standpoint `2` collapses in `minoritySacrificedThree`; thus no `threeWholeSummary`-closed
certificate is both complete and sound. -/
theorem majority_aggregate_blinds_minority_collapse
    (cert : ThreePartyState → Prop)
    (hClosed : Closed (aggAgree threeWholeSummary) cert) :
    threeWholeSummary balancedThree = threeWholeSummary minoritySacrificedThree ∧
    threeJointViable balancedThree ∧
    ¬ ((∀ w, threeJointViable w → cert w) ∧ (∀ w, cert w → threeJointViable w)) := by
  have hSame : threeWholeSummary balancedThree = threeWholeSummary minoritySacrificedThree := rfl
  have hYes : threeJointViable balancedThree := ⟨Nat.le_succ 1, Nat.le_succ 1, Nat.le_succ 1⟩
  have hNo : ¬ threeJointViable minoritySacrificedThree := fun ⟨_, _, h2⟩ => Nat.not_succ_le_zero 0 h2
  have hRef := FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := aggAgree threeWholeSummary) (TailProp := threeJointViable)
    hSame hYes hNo cert hClosed
  exact ⟨hSame, hYes, hRef.2.2⟩

/-! ## 3. Self-Sealing Awareness Capture & Heterogeneous Veto Refinement -/

/-- **Aggregated-Share Self-Sealing Capture (`aggregated_share_self_sealing_capture`):**
Direct bridge to `Becoming.ClosedCapture.lock_outlives_loss`: when situational-awareness updates
depend only on the favoured aggregated share (`ClosedCapture.Unread` + `Accrues`), a locked
consensus outlives unbounded accrual of uncounted minority/ecological loss. -/
theorem aggregated_share_self_sealing_capture
    {A R : Type} {P : Ideals.Preorder A} {M : Ideals.Preorder R} {favours : R → Prop}
    {fA : A → R → A} {fB : A × Nat → R → Nat} {hA : A → R → R} {reads : Nat → Bool}
    (raises : RuleCapture.Raises P favours fA)
    (monotone : RuleCapture.ReadsShare P M hA)
    (upper : ∀ {g g'}, M.le g g' → favours g → favours g')
    (accrues : ClosedCapture.Accrues fB)
    {a : A} {b : Nat} {g : R}
    (locked : RuleCapture.Locked M favours hA (a, g)) (t : Nat) :
    b + t ≤ (Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) t).1.2 ∧
    RuleCapture.Locked M favours hA
      ((Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) t).1.1,
       (Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) t).2) := by
  have hOut := ClosedCapture.lock_outlives_loss (reads := reads) (b := b)
    raises monotone upper accrues locked t
  exact ⟨hOut.1, hOut.2.1⟩

/-- Heterogeneous multi-channel agreement: matches both the aggregate summary AND an independent
minority/substrate veto channel `veto`. -/
def heteroAgree {W : Type u} {O V : Type w} (agg : W → O) (veto : W → V) (w₁ w₂ : W) : Prop :=
  aggAgree agg w₁ w₂ ∧ veto w₁ = veto w₂

/-- **Heterogeneous Veto Refinement (`heterogeneous_veto_refinement_breaks_perspective_trap`):**
Adjoining an independent veto/witness channel `veto` strictly refines `aggAgree`, separates the
collapsed state `w₂` from `w₁`, and eliminates the single-aggregator blind spot whenever an exact
`heteroAgree`-closed certificate exists. -/
theorem heterogeneous_veto_refinement_breaks_perspective_trap
    {I : Type u} {W : Type v} {Obs O V : Type w}
    (pw : PerspectiveWorld I W Obs) (agg : W → O) (veto : W → V)
    {iStar : I} {w₁ w₂ : W}
    (hAgg : agg w₁ = agg w₂)
    (hLive₁ : jointViable pw w₁) (hDead₂ : ¬ pw.viable iStar w₂)
    (hWide : ∃ cert : W → Prop, Closed (heteroAgree agg veto) cert ∧ ∀ w, cert w ↔ jointViable pw w) :
    (¬ ∃ cert : W → Prop, Closed (aggAgree agg) cert ∧ ∀ w, cert w ↔ jointViable pw w) ∧
    (¬ heteroAgree agg veto w₁ w₂) ∧
    (∃ x y, aggAgree agg x y ∧ ¬ heteroAgree agg veto x y) := by
  have hNotAll : ¬ jointViable pw w₂ := fun hAll => hDead₂ (hAll iStar)
  have hSep := widening_refines_separates
    (AgreeCoarse := aggAgree agg) (AgreeWide := heteroAgree agg veto)
    (PropU := jointViable pw) (fun _ _ h => h.1) hAgg hLive₁ hNotAll hWide
  exact ⟨hSep.2.1, hSep.2.2.1, hSep.2.2.2⟩

/-! ## 4. Open Boundary Symmetry (`Becoming.Boundaries` Bridge) -/

/-- **Open Boundary Symmetry Characterization (`open_boundary_symmetry_characterization`):**
Exports `Becoming.Boundaries`: eliminating privileged self/faction boundary traps along `rel` holds
(`Unrestricted sig`) iff every standpoint's presupposition is sub-true and boundary-invariant; and
given universal covering and sub-truth, boundary invariance is identical to `StandpointInvariant`
across all standpoints. -/
theorem open_boundary_symmetry_characterization
    {Pos F : Type} (rel : F → F → Prop) (center : Pos → F)
    (centers : ∀ g, ∃ q, Becoming.WithinClosure rel (center q) g)
    {sig : Pos → Nat → F → Prop}
    (presupposed : ∀ p, Becoming.SubTrue (Becoming.Boundary rel (center p)) (Becoming.SignificantWithin sig p)) :
    (Becoming.Unrestricted sig ↔
      ∀ p, Becoming.SubTrue (Becoming.Boundary rel (center p)) (Becoming.SignificantWithin sig p) ∧
        Becoming.BoundaryInvariant (Becoming.Boundary rel (center p)) (Becoming.SignificantWithin sig p)) ∧
    ((∀ p, Becoming.BoundaryInvariant (Becoming.Boundary rel (center p)) (Becoming.SignificantWithin sig p)) ↔
      Becoming.StandpointInvariant sig) :=
  ⟨Becoming.unrestricted_iff_presupposed_along rel center,
   Becoming.boundaryInvariant_iff_standpointInvariant centers presupposed⟩

end AlignmentLimits
