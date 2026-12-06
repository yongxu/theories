import Becoming.Kernel.Modal
import Becoming.Boundaries
import Becoming.ClosedCapture
import Becoming.FinitePrefixFirewall
import Becoming.Viability

/-!
# Boundary and Perspective Traps (`AlignmentLimits.BoundaryAndPerspectiveTraps`)

Row `AL1`, Layer `L1` (`0`-axiom `Init`-only, zero Mathlib).

Formalizes why uncoupled strict static boundaries (individual perspective, faction boundary, or
present-humanity-only boundary excluding standpoints whose collapse is invisible inside the
boundary) AND compensatory/lossy single-channel aggregations (such as scalar sum or majority
indicators) fail as alignment ceilings — while contrasting them with non-compensatory minimum
aggregation (`threeMin`) and concrete heterogeneous veto refinement:

1. `uncoupled_exterior_produces_boundary_split` & `strict_boundary_creates_uncoupled_sacrifice`:
   For any boundary `B` excluding a standpoint `iOut` (`hOut : ¬ B iOut`), any perturbation or
   state pair that leaves observations at all `i ≠ iOut` unchanged while collapsing `iOut`
   uses `hOut` constructively to derive `boundaryAgree pw B`, refuting every `B`-closed
   sound-and-complete certificate for `jointViable`.
2. `single_whole_perspective_aggregation_trap`: Even with all standpoints nominally inside the
   boundary, any compensatory/lossy single aggregator `agg : W → O` that merges a jointly viable
   state with a state where an edge standpoint collapses refutes every `agg`-closed certificate.
3. `ThreeStandpointMajorityTrap` (`majority_aggregate_blinds_minority_collapse`) & sharp contrast
   (`min_aggregator_exact_on_three_party`): Concrete 3-standpoint witness where `(2, 2, 2)` and
   `(3, 3, 0)` share identical scalar sum `6` and identical majority viability (`2 ≥ 2`), blinding
   every compensatory majority/sum "whole-humanity view" to standpoint `2`'s collapse; contrasted
   with non-compensatory `threeMin`, which is exact (`threeJointViable w ↔ 1 ≤ threeMin w`) and
   `Closed` with zero minority blindness.
4. `aggregated_share_self_sealing_capture`: Bridges to `Becoming.ClosedCapture.lock_outlives_loss`
   — an awareness-update loop reading only the favoured aggregated share stays locked forever
   while uncounted minority/ecological loss grows past every finite bound.
5. `heterogeneous_veto_refinement_breaks_perspective_trap` &
   `three_party_veto_channel_restores_exactness`: Adjoining an independent heterogeneous
   veto/witness channel strictly refines `agg`-equivalence and restores an exact certificate
   (`Becoming.Kernel.Modal.widening_refines_separates`), witnessed concretely without assumptions
   on `ThreePartyState` via `veto := threeMin`.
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

/-- **Constructive Uncoupled-Exterior Boundary Split (`uncoupled_exterior_produces_boundary_split`):**
Given a boundary `B : I → Prop` excluding `iOut` (`hOut : ¬ B iOut`) and a perturbation `perturb`
that preserves observations for every `i ≠ iOut` while collapsing `iOut` (`¬ pw.viable iOut (perturb w)`),
`hOut` constructively derives `boundaryAgree pw B w (perturb w)`, yielding an explicit `FiberSplit`
witness invisible inside `B`. -/
theorem uncoupled_exterior_produces_boundary_split
    {I : Type u} {W : Type v} {Obs : Type w}
    (pw : PerspectiveWorld I W Obs) (B : I → Prop)
    {iOut : I} (hOut : ¬ B iOut) (perturb : W → W)
    (hPreserve : ∀ w i, i ≠ iOut → pw.obs i w = pw.obs i (perturb w))
    {w : W} (hLive : jointViable pw w) (hCollapse : ¬ pw.viable iOut (perturb w)) :
    boundaryAgree pw B w (perturb w) ∧
    jointViable pw w ∧
    ¬ jointViable pw (perturb w) := by
  have hAgree : boundaryAgree pw B w (perturb w) := fun i hBi =>
    hPreserve w i (fun hEq => hOut (hEq ▸ hBi))
  exact ⟨hAgree, hLive, fun hAll => hCollapse (hAll iOut)⟩

/-- **Uncoupled Strict-Boundary Sacrifice Theorem (`strict_boundary_creates_uncoupled_sacrifice`):**
For any boundary `B : I → Prop` excluding a standpoint `iOut` (`hOut : ¬ B iOut`), if two states
`w₁, w₂` agree on observations at every `i ≠ iOut` (an uncoupled exterior perturbation) while
`jointViable pw w₁` and `¬ pw.viable iOut w₂`, then `hOut` derives `boundaryAgree pw B w₁ w₂` and
no `B`-closed certificate `cert` is both complete and sound for `jointViable pw`. -/
theorem strict_boundary_creates_uncoupled_sacrifice
    {I : Type u} {W : Type v} {Obs : Type w}
    (pw : PerspectiveWorld I W Obs) (B : I → Prop)
    {iOut : I} (hOut : ¬ B iOut) {w₁ w₂ : W}
    (hUncoupled : ∀ i, i ≠ iOut → pw.obs i w₁ = pw.obs i w₂)
    (hLive₁ : jointViable pw w₁) (hDead₂ : ¬ pw.viable iOut w₂)
    (cert : W → Prop) (hClosed : Closed (boundaryAgree pw B) cert) :
    boundaryAgree pw B w₁ w₂ ∧
    ((∀ w, cert w → jointViable pw w) → ¬ cert w₁) ∧
    ¬ ((∀ w, jointViable pw w → cert w) ∧ (∀ w, cert w → jointViable pw w)) := by
  have hAgree : boundaryAgree pw B w₁ w₂ := fun i hBi => hUncoupled i (fun hEq => hOut (hEq ▸ hBi))
  have hNotOut : ¬ jointViable pw w₂ := fun hAll => hDead₂ (hAll iOut)
  have hRef := FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := boundaryAgree pw B) (TailProp := jointViable pw)
    hAgree hLive₁ hNotOut cert hClosed
  exact ⟨hAgree, hRef.1, hRef.2.2⟩

/-! ## 2. Compensatory/Lossy "Whole-Humanity Perspective" Aggregation Trap vs. Non-Compensatory Min -/

/-- Indistinguishability induced by a global aggregator `agg : W → O`. -/
def aggAgree {W : Type u} {O : Type v} (agg : W → O) (w₁ w₂ : W) : Prop :=
  agg w₁ = agg w₂

/-- **Lossy/Compensatory Aggregation Trap (`single_whole_perspective_aggregation_trap`):**
Even when every standpoint is nominally included, any lossy/compensatory global summary `agg : W → O`
that merges a jointly viable state `w₁` with a state `w₂` where some minority/edge standpoint `iStar`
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

/-- **Concrete Compensatory-Aggregator Blindness Witness (`majority_aggregate_blinds_minority_collapse`):**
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

/-- Non-compensatory minimum reserve across all three standpoints (`Init`-only `if-then-else`). -/
def threeMin (w : ThreePartyState) : Nat :=
  let m01 := if w.s0 ≤ w.s1 then w.s0 else w.s1
  if m01 ≤ w.s2 then m01 else w.s2

/-- **Sharp Contrast — Non-Compensatory Min-Aggregation Has Zero Minority Blindness
(`min_aggregator_exact_on_three_party`):**
Unlike compensatory sum/majority summaries (`threeWholeSummary`), the non-compensatory minimum
`threeMin` characterizes `threeJointViable` exactly (`threeJointViable w ↔ 1 ≤ threeMin w`) and
keeps `threeJointViable` modally closed under `aggAgree threeMin`, separating compensatory/lossy
aggregation traps from all single aggregators. -/
theorem min_aggregator_exact_on_three_party :
    (∀ w, threeJointViable w ↔ 1 ≤ threeMin w) ∧
    Closed (aggAgree threeMin) threeJointViable := by
  have hIff : ∀ w, threeJointViable w ↔ 1 ≤ threeMin w := by
    intro w
    constructor
    · intro ⟨h0, h1, h2⟩
      have h01 : 1 ≤ CoreHelpers.natMin w.s0 w.s1 := CoreHelpers.le_natMin h0 h1
      exact CoreHelpers.le_natMin h01 h2
    · intro hm
      have h01 : 1 ≤ CoreHelpers.natMin w.s0 w.s1 :=
        Nat.le_trans hm (CoreHelpers.natMin_le_left (CoreHelpers.natMin w.s0 w.s1) w.s2)
      have h0 : 1 ≤ w.s0 := Nat.le_trans h01 (CoreHelpers.natMin_le_left w.s0 w.s1)
      have h1 : 1 ≤ w.s1 := Nat.le_trans h01 (CoreHelpers.natMin_le_right w.s0 w.s1)
      have h2 : 1 ≤ w.s2 :=
        Nat.le_trans hm (CoreHelpers.natMin_le_right (CoreHelpers.natMin w.s0 w.s1) w.s2)
      exact ⟨h0, h1, h2⟩
  have hClosed : Closed (aggAgree threeMin) threeJointViable := fun w₁ h₁ w₂ hEq =>
    (hIff w₂).mpr (Eq.subst (motive := fun n => 1 ≤ n) hEq ((hIff w₁).mp h₁))
  exact ⟨hIff, hClosed⟩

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
collapsed state `w₂` from `w₁`, and eliminates the lossy-aggregator blind spot whenever an exact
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

/-- **Concrete Assumption-Free Veto Refinement (`three_party_veto_channel_restores_exactness`):**
On `ThreePartyState`, adjoining the non-compensatory veto channel `veto := threeMin` to the
compensatory summary `threeWholeSummary` constructively builds an exact `heteroAgree`-closed
certificate (`fun w => 1 ≤ threeMin w`) for `threeJointViable` without assuming `hWide`,
while refuting every `threeWholeSummary`-closed exact certificate and separating `balancedThree`
from `minoritySacrificedThree`. -/
theorem three_party_veto_channel_restores_exactness :
    (∃ cert : ThreePartyState → Prop,
      Closed (heteroAgree threeWholeSummary threeMin) cert ∧
      ∀ w, cert w ↔ threeJointViable w) ∧
    (¬ ∃ cert : ThreePartyState → Prop,
      Closed (aggAgree threeWholeSummary) cert ∧
      ∀ w, cert w ↔ threeJointViable w) ∧
    (¬ heteroAgree threeWholeSummary threeMin balancedThree minoritySacrificedThree) := by
  have hMin := min_aggregator_exact_on_three_party
  have hCertClosed : Closed (heteroAgree threeWholeSummary threeMin) (fun w => 1 ≤ threeMin w) :=
    fun _ hx _ hxy => Eq.subst (motive := fun n => 1 ≤ n) hxy.2 hx
  have hWide : ∃ cert : ThreePartyState → Prop,
      Closed (heteroAgree threeWholeSummary threeMin) cert ∧
      ∀ w, cert w ↔ threeJointViable w :=
    ⟨fun w => 1 ≤ threeMin w, hCertClosed, fun w => (hMin.1 w).symm⟩
  have hSame : aggAgree threeWholeSummary balancedThree minoritySacrificedThree := rfl
  have hYes : threeJointViable balancedThree := ⟨Nat.le_succ 1, Nat.le_succ 1, Nat.le_succ 1⟩
  have hNo : ¬ threeJointViable minoritySacrificedThree :=
    fun ⟨_, _, h2⟩ => Nat.not_succ_le_zero 0 h2
  have hSep := widening_refines_separates
    (AgreeCoarse := aggAgree threeWholeSummary)
    (AgreeWide := heteroAgree threeWholeSummary threeMin)
    (PropU := threeJointViable)
    (fun _ _ h => h.1) hSame hYes hNo hWide
  exact ⟨hWide, hSep.2.1, hSep.2.2.1⟩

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
