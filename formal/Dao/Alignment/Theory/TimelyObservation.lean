import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Handoff

set_option genInjectivity false

/-!
# Timely Observation Criterion `K(z)` (`Dao.Alignment.Theory.TimelyObservation`)

A finite report can only justify an action that works for every admissible
state behind it. The probe itself must be safe, and waiting for it uses time
and resources. `FiniteResponse` gives short, reusable obstructions to a choice.

Let `Cell B q z s := B s ∧ q s = z` be the admissible states compatible with reading `z`, and
`CommonOK B q OK z a := ∀ s, Cell B q z s → OK s a` be the common acceptable set
`K(z) = ⋂_{s ∈ Cell(B, q, z)} OK(s)`.

**Main theorem.** `timelyObservationSplitsIff`: The admissible states, the probe, the acceptable
actions and the limits are given. The states with reading `z` form a finite list, and the menu
keeps a common timely action for every report that has one. Then a timely policy exists exactly
when the probe is safe on all these states, some total map from reports to actions exists, and
the report splits every short group of states that has no common timely menu action.

1. **Case 1 (`K(z)` nonempty — `commonActionEliminatesProbeNeed`):** whenever a common acceptable
   action exists across `Cell B q z`, a constant observation-independent policy already suffices
   without resolving hidden distinctions — even when `Cell B q z` exhibits a `FiniteLog.PrefixSplit`
   (`splitWithCommonFallback`).
2. **Case 2 (`K(z)` empty — `timelyObservationCreatesCorrectionIff`):** an additional probe
   `(probeSafe, probeOut, probeDelay, probeCost)` creates an implementable contingent corrective
   policy iff (a) the probe is authorized and safe across `Cell B q z`, and (b) post-probe
   acceptable actions accounting for `(probeDelay + actionTime a ≤ deadline s)` and
   `(probeCost + actionCost a ≤ agency s)` admit a common timely selector across each occupied
   post-probe cell (`timelyObservationPointwiseFiniteIff` gives the pointwise version over a finite
   exact state list and candidate menu without classical choice).
   `timelyObservationSplitsIff` only requires the menu to retain one common
   timely action wherever possible. If an occupied report has no common
   timely menu action, at most one row per menu entry witnesses that fact.
3. **Deadline & agency obstruction (`lateProbeRefutesCorrection`, `agencyShortfallRefutesCorrection`,
   `twoStateTimelyVsLateProbe`):** a probe that arrives too late (`deadline < delay + actionTime`)
   or exceeds bearer agency fails even when it separates every hidden state.
4. **After the probe (`handoffPostCheckbIff`, `classifyHandoffObservedInconsistentRangeIff`):**
   given lists covering the states, post-probe states and reports, and faithful Boolean tests,
   the checker returns `true` exactly when `HandoffPostRecoverable` holds. An observed report is
   classified `.inconsistent` exactly when no state can follow the probe with that report.

Scope note: this characterizes feasibility within an explicitly supplied `(B, q, OK, deadline, agency)`
specification; verifying whether reality belongs to `B` or meets latency bounds requires external
evidence.
-/

namespace Dao.Alignment.Theory.TimelyObservation

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog

universe u v w x

/-! ## 1. Observation fibres and `K(z)` common acceptable actions -/

section Common

variable {S : Type u} {Q : Type v} {A : Type w}

/-- Admissible states compatible with reading `z` under `q`. -/
def Cell (B : S → Prop) (q : S → Q) (z : Q) (s : S) : Prop :=
  B s ∧ q s = z

/-- `a ∈ K(z)`: one action acceptable across every admissible state reading `z`. -/
def CommonOK (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q) (a : A) : Prop :=
  ∀ s, Cell B q z s → OK s a

theorem commonOK_iff_responseCommon (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q) (a : A) :
    CommonOK B q OK z a ↔ Response.Common B q OK z a :=
  ⟨fun h s hb hq => h s ⟨hb, hq⟩, fun h s ⟨hb, hq⟩ => h s hb hq⟩

/-- **Case 1:** If `K(z)` is nonempty, a single constant action suffices across the entire cell
`Cell B q z`, without performing any additional probe. -/
theorem commonActionEliminatesProbeNeed (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (hCommon : ∃ a, CommonOK B q OK z a) :
    Response.Shared (Cell B q z) (fun _ : S => ()) OK ∧
      ∃ a₀ : A, ∀ s, Cell B q z s → OK s a₀ :=
  match hCommon with
  | ⟨a₀, ha₀⟩ => ⟨⟨fun _ => a₀, fun s hs => ha₀ s hs⟩, a₀, ha₀⟩

/-- A `Response.conflict` on `Cell B q z` witnesses `K(z) = ∅`: no constant action works across
the cell. -/
theorem conflictWitnessesEmptyK (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    {s t : S} (hs : Cell B q z s) (ht : Cell B q z t)
    (hApart : ∀ a, OK s a → OK t a → False) :
    ¬ ∃ a, CommonOK B q OK z a :=
  fun ⟨a, ha⟩ => hApart a (ha s hs) (ha t ht)

end Common

/-! ## 2. Timely additional observations (`K(z)` empty) -/

section TimelyProbe

variable {S : Type u} {Q : Type v} {A : Type w} {E : Type x}

/-- An additional probe `e` parameterized by admissibility safety, outcome map, delay, and cost. -/
structure ProbeSpec (S : Type u) (A : Type w) (E : Type x) where
  probeSafe : S → Prop
  probeOut : S → E
  probeDelay : Nat
  probeCost : Nat
  actionTime : A → Nat
  actionCost : A → Nat
  deadline : S → Nat
  agency : S → Nat

/-- Action `a` is acceptable at state `s` **and** remains timely and affordable after executing
probe `e`. -/
def TimelyOK (OK : S → A → Prop) (e : ProbeSpec S A E) (s : S) (a : A) : Prop :=
  OK s a ∧
    e.probeDelay + e.actionTime a ≤ e.deadline s ∧
    e.probeCost + e.actionCost a ≤ e.agency s

/-- Reuse the decision on the action itself. Permission to run the probe
is checked separately in `TimelyContingentCorrection`. -/
instance instDecidableTimelyOK (OK : S → A → Prop) (e : ProbeSpec S A E)
    (s : S) (a : A) [Decidable (OK s a)] : Decidable (TimelyOK OK e s a) := by
  unfold TimelyOK
  infer_instance

/-- Contingent policy `π : E → A` safely probes every state in `Cell B q z` and always yields a
timely, affordable, acceptable action. -/
def TimelyContingentCorrection (B : S → Prop) (q : S → Q) (OK : S → A → Prop)
    (z : Q) (e : ProbeSpec S A E) (π : E → A) : Prop :=
  (∀ s, Cell B q z s → e.probeSafe s) ∧
    (∀ s, Cell B q z s → TimelyOK OK e s (π (e.probeOut s)))

private theorem timelyIffShared
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q) (e : ProbeSpec S A E) :
    (∃ π : E → A, TimelyContingentCorrection B q OK z e π) ↔
      (∀ s, Cell B q z s → e.probeSafe s) ∧
        Response.Shared (Cell B q z) e.probeOut (TimelyOK OK e) :=
  ⟨fun ⟨π, safe, works⟩ => ⟨safe, π, works⟩,
   fun ⟨safe, π, works⟩ => ⟨π, safe, works⟩⟩

/-- **Case 2 (selector form, constructive without classical choice):**
A timely contingent corrective policy exists iff the probe is safe across `Cell B q z` and some
selector picks a common timely action on every post-probe observation fibre. -/
theorem timelyObservationCreatesCorrectionIff
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q) (e : ProbeSpec S A E) :
    (∃ π : E → A, TimelyContingentCorrection B q OK z e π) ↔
      (∀ s, Cell B q z s → e.probeSafe s) ∧
        (∃ π : E → A, ∀ r, Response.Common (Cell B q z) e.probeOut (TimelyOK OK e) r (π r)) :=
  (timelyIffShared B q OK z e).trans (and_congr Iff.rfl (Response.sharedIffCommon _ _ _))

open Dao.Core.Kernel in
/-- A safe probe permits a timely policy iff its signal splits every short
obstruction to a common timely action, with a total function type available
even at unused reports. Keep only one common choice per solvable report. -/
theorem timelyObservationSplitsIff
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q) (e : ProbeSpec S A E)
    (states : List S) (cover : ∀ s, Cell B q z s ↔ s ∈ states)
    (menu : List A)
    (keep : FiniteResponse.KeepsAChoice states menu (TimelyOK OK e) e.probeOut)
    [DecidableEq E] [∀ s a, Decidable (OK s a)] :
    (∃ π : E → A, TimelyContingentCorrection B q OK z e π) ↔
      (∀ s, Cell B q z s → e.probeSafe s) ∧
        Nonempty (E → A) ∧ FiniteResponse.SplitsAll states menu (TimelyOK OK e) e.probeOut :=
  (timelyIffShared B q OK z e).trans (and_congr Iff.rfl
    (FiniteResponse.sharedIff cover keep))

/-- Pure finite-list checker: does `a` satisfy decidable `okb s a = true` for every state in `states`
matching `r` under `out`? -/
def allInCellMatch {S : Type u} {E : Type x} {A : Type w}
    (out : S → E) (eqE : E → E → Bool) (okb : S → A → Bool)
    (states : List S) (r : E) (a : A) : Bool :=
  match states with
  | [] => true
  | s :: rest =>
    match eqE (out s) r with
    | true =>
      match okb s a with
      | true => allInCellMatch out eqE okb rest r a
      | false => false
    | false => allInCellMatch out eqE okb rest r a

private theorem allInCellMatch_true_iff {S : Type u} {E : Type x} {A : Type w}
    {out : S → E} {eqE : E → E → Bool} {okb : S → A → Bool}
    (hEqE : ∀ x y, eqE x y = true ↔ x = y)
    {states : List S} {r : E} {a : A} :
    allInCellMatch out eqE okb states r a = true ↔
      ∀ s, s ∈ states → out s = r → okb s a = true := by
  induction states with
  | nil =>
    constructor
    · intro _ _ hMem _
      exact nomatch hMem
    · intro _
      rfl
  | cons hd tl ih =>
    constructor
    · intro hMatch s hMem hOut
      dsimp only [allInCellMatch] at hMatch
      cases hMem with
      | head =>
        have hE : eqE (out hd) r = true := (hEqE (out hd) r).mpr hOut
        rw [hE] at hMatch
        dsimp only at hMatch
        cases hOk : okb hd a with
        | true => rfl
        | false =>
          rw [hOk] at hMatch
          exact False.elim (Bool.noConfusion hMatch)
      | tail _ hTl =>
        cases hEq : eqE (out hd) r with
        | false =>
          rw [hEq] at hMatch
          dsimp only at hMatch
          exact (ih.mp hMatch) s hTl hOut
        | true =>
          rw [hEq] at hMatch
          dsimp only at hMatch
          cases hOk : okb hd a with
          | true =>
            rw [hOk] at hMatch
            dsimp only at hMatch
            exact (ih.mp hMatch) s hTl hOut
          | false =>
            rw [hOk] at hMatch
            exact False.elim (Bool.noConfusion hMatch)
    · intro hAll
      dsimp only [allInCellMatch]
      cases hEq : eqE (out hd) r with
      | false =>
        exact ih.mpr (fun s hTl hOut => hAll s (List.Mem.tail hd hTl) hOut)
      | true =>
        have hOk : okb hd a = true :=
          hAll hd (List.Mem.head tl) ((hEqE (out hd) r).mp hEq)
        rw [hOk]
        exact ih.mpr (fun s hTl hOut => hAll s (List.Mem.tail hd hTl) hOut)

/-- Low-level total selector. If no row matches, every action passes and the
first menu entry wins. If none passes, return `dflt`. To distinguish an absent
reading from a failed or successful choice use `FiniteResponse.ask`. -/
def selectFromMenu {S : Type u} {E : Type x} {A : Type w}
    (out : S → E) (eqE : E → E → Bool) (okb : S → A → Bool)
    (states : List S) (menu : List A) (dflt : A) (r : E) : A :=
  match menu with
  | [] => dflt
  | a :: rest =>
    match allInCellMatch out eqE okb states r a with
    | true => a
    | false => selectFromMenu out eqE okb states rest dflt r

private theorem selectFromMenu_sound {S : Type u} {E : Type x} {A : Type w}
    {out : S → E} {eqE : E → E → Bool} {okb : S → A → Bool}
    (hEqE : ∀ x y, eqE x y = true ↔ x = y)
    {states : List S} (menu : List A) (dflt : A) {r : E}
    (hEx : ∃ a, a ∈ menu ∧ ∀ s, s ∈ states → out s = r → okb s a = true) :
    ∀ s, s ∈ states → out s = r →
      okb s (selectFromMenu out eqE okb states menu dflt r) = true := by
  induction menu with
  | nil =>
    rcases hEx with ⟨_, hMem, _⟩
    exact nomatch hMem
  | cons hd tl ih =>
    dsimp only [selectFromMenu]
    cases hMatch : allInCellMatch out eqE okb states r hd with
    | true =>
      exact (allInCellMatch_true_iff hEqE).mp hMatch
    | false =>
      apply ih
      rcases hEx with ⟨a, hMem, ha⟩
      cases hMem with
      | head =>
        exact False.elim (Bool.noConfusion
          (hMatch.symm.trans ((allInCellMatch_true_iff hEqE).mpr ha)))
      | tail _ hTl =>
        exact ⟨a, hTl, ha⟩

/-- A common action at an occupied report suffices to justify the total
selector there, provided the Boolean tests and both lists are faithful. -/
theorem selectFromMenuCommon {B : S → Prop} {out : S → E} {OK : S → A → Prop}
    {states : List S} (cover : ∀ s, B s ↔ s ∈ states)
    {menu : List A} (full : ∀ s a, B s → OK s a → a ∈ menu)
    {eqE : E → E → Bool} (eq : ∀ x y, eqE x y = true ↔ x = y)
    {okb : S → A → Bool} (test : ∀ s a, okb s a = true ↔ OK s a)
    (dflt : A) {r : E} (seen : ∃ s, B s ∧ out s = r)
    (possible : ∃ a, Response.Common B out OK r a) :
    Response.Common B out OK r (selectFromMenu out eqE okb states menu dflt r) := by
  obtain ⟨s, hs, e⟩ := seen
  obtain ⟨a, good⟩ := possible
  have mem := full s a hs (good s hs e)
  have all : ∀ t, t ∈ states → out t = r → okb t a = true :=
    fun t m he => (test t a).mpr (good t ((cover t).mpr m) he)
  intro t ht same
  exact (test t _).mp (selectFromMenu_sound eq menu dflt ⟨a, mem, all⟩ t ((cover t).mp ht) same)

/-- **Case 2 (pointwise finite-menu equivalence, `#[]` axioms):** when `Cell B q z` coincides with a
finite list `states` and acceptable actions lie in `menu`, a timely contingent policy exists iff
the probe is safe across the cell and every occupied post-probe cell has at least one common timely
action in `menu`. -/
theorem timelyObservationPointwiseFiniteIff
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q) (e : ProbeSpec S A E)
    (states : List S) (hCover : ∀ s, Cell B q z s ↔ s ∈ states)
    (menu : List A) (hMenu : ∀ s a, Cell B q z s → OK s a → a ∈ menu)
    (dflt : A)
    (eqE : E → E → Bool) (hEqE : ∀ x y, eqE x y = true ↔ x = y)
    (okb : S → A → Bool) (hOkb : ∀ s a, okb s a = true ↔ TimelyOK OK e s a) :
    (∃ π : E → A, TimelyContingentCorrection B q OK z e π) ↔
      (∀ s, Cell B q z s → e.probeSafe s) ∧
        (∀ r, (∃ s, Cell B q z s ∧ e.probeOut s = r) →
          ∃ a, CommonOK (Cell B q z) e.probeOut (TimelyOK OK e) r a) := by
  constructor
  · rintro ⟨π, hSafe, hPost⟩
    refine ⟨hSafe, fun r _ => ⟨π r, fun s ⟨hsCell, hOut⟩ => hOut ▸ hPost s hsCell⟩⟩
  · rintro ⟨hSafe, hPointwise⟩
    refine ⟨selectFromMenu e.probeOut eqE okb states menu dflt, hSafe, fun s hs => ?_⟩
    have seen : ∃ t, Cell B q z t ∧ e.probeOut t = e.probeOut s := ⟨s, hs, rfl⟩
    obtain ⟨a, good⟩ := hPointwise _ seen
    exact selectFromMenuCommon hCover (fun t b ht ok => hMenu t b ht ok.1) hEqE hOkb dflt
      seen ⟨a, (commonOK_iff_responseCommon _ _ _ _ _).mp good⟩ s hs rfl

/-- **Deadline obstruction:** if some admissible state in `Cell B q z` has a deadline strictly
earlier than `e.probeDelay + e.actionTime a` for every acceptable `a`, NO contingent policy
using `e` can succeed — even if `e.probeOut` separates every state. -/
theorem lateProbeRefutesCorrection
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q) (e : ProbeSpec S A E)
    {s : S} (hs : Cell B q z s)
    (hLate : ∀ a, OK s a → e.deadline s < e.probeDelay + e.actionTime a) :
    ¬ ∃ π : E → A, TimelyContingentCorrection B q OK z e π := by
  rintro ⟨π, _, hPost⟩
  obtain ⟨hOk, hTime, _⟩ := hPost s hs
  exact Nat.not_le_of_gt (hLate (π (e.probeOut s)) hOk) hTime

/-- **Agency / cost obstruction:** if some admissible state in `Cell B q z` lacks sufficient agency
for `e.probeCost + e.actionCost a`, NO contingent policy using `e` can succeed. -/
theorem agencyShortfallRefutesCorrection
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q) (e : ProbeSpec S A E)
    {s : S} (hs : Cell B q z s)
    (hPoor : ∀ a, OK s a → e.agency s < e.probeCost + e.actionCost a) :
    ¬ ∃ π : E → A, TimelyContingentCorrection B q OK z e π := by
  rintro ⟨π, _, hPost⟩
  obtain ⟨hOk, _, hCost⟩ := hPost s hs
  exact Nat.not_le_of_gt (hPoor (π (e.probeOut s)) hOk) hCost

/-- **Safety obstruction:** if the probe itself is unsafe at some admissible state in `Cell B q z`,
no contingent policy using `e` is admissible. -/
theorem unsafeProbeRefutesCorrection
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q) (e : ProbeSpec S A E)
    {s : S} (hs : Cell B q z s) (hUnsafe : ¬ e.probeSafe s) :
    ¬ ∃ π : E → A, TimelyContingentCorrection B q OK z e π := by
  rintro ⟨_, hSafe, _⟩
  exact hUnsafe (hSafe s hs)

end TimelyProbe

/-! ## 3. Separating witnesses (`K(z)` nonempty vs split; timely vs late probe) -/

section Witnesses

private def splitSafe (s : Bool) : Prop := s = true

private def fallbackOK (_s : Bool) (a : Bool) : Prop := a = false

/-- A `FiniteLog.PrefixSplit` alone does NOT necessitate a new probe: on `Bool` with trivial
observation `q _ := ()`, `Safe` splits (`true` vs `false`), yet common safe action `a = false`
belongs to `K(())` (`CommonOK` holds). -/
theorem splitWithCommonFallback :
    PrefixSplit (fun _ (_ : Bool) => ()) (fun _ => True) splitSafe 0 ∧
      (∃ a : Bool, CommonOK (fun _ : Bool => True) (fun _ => ()) fallbackOK () a) ∧
      (∃ a₀ : Bool, ∀ s : Bool, Cell (fun _ : Bool => True) (fun _ => ()) () s → fallbackOK s a₀) := by
  refine ⟨⟨true, false, trivial, trivial, rfl, rfl, fun h => Bool.noConfusion h⟩, ?_, ?_⟩
  · exact ⟨false, fun _ _ => rfl⟩
  · exact (commonActionEliminatesProbeNeed (fun _ : Bool => True) (fun _ => ()) fallbackOK ()
      ⟨false, fun _ _ => rfl⟩).2

private def exactMatchOK (s a : Bool) : Prop := s = a

private def stateProbe (delay : Nat) : ProbeSpec Bool Bool Bool where
  probeSafe := fun _ => True
  probeOut := fun s => s
  probeDelay := delay
  probeCost := 1
  actionTime := fun _ => 1
  actionCost := fun _ => 1
  deadline := fun _ => 3
  agency := fun _ => 3

/-- Two-state witness with `K(()) = ∅` (`Response.conflict`):
1. No common constant action exists (`conflictWitnessesEmptyK`).
2. A timely probe (`delay = 1`, total time `1 + 1 = 2 ≤ 3`) yields an explicit winning
   contingent correction `π := id`.
3. An otherwise identical late probe (`delay = 3`, total time `3 + 1 = 4 > 3`) fails by
   `lateProbeRefutesCorrection` despite separating the two states perfectly (`probeOut := id`). -/
theorem twoStateTimelyVsLateProbe :
    (¬ ∃ a : Bool, CommonOK (fun _ : Bool => True) (fun _ => ()) exactMatchOK () a) ∧
      TimelyContingentCorrection (fun _ : Bool => True) (fun _ => ()) exactMatchOK ()
        (stateProbe 1) id ∧
      (¬ ∃ π : Bool → Bool,
        TimelyContingentCorrection (fun _ : Bool => True) (fun _ => ()) exactMatchOK ()
          (stateProbe 3) π) := by
  refine ⟨?_, ?_, ?_⟩
  · exact conflictWitnessesEmptyK (fun _ : Bool => True) (fun _ => ()) exactMatchOK ()
      (s := true) (t := false) ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
      (fun _ h1 h2 => Bool.noConfusion (h1.trans h2.symm))
  · exact ⟨fun _ _ => trivial, fun s _ => ⟨rfl, Nat.le_succ 2, Nat.le_succ 2⟩⟩
  · exact lateProbeRefutesCorrection (fun _ : Bool => True) (fun _ => ()) exactMatchOK ()
      (stateProbe 3) (s := true) ⟨trivial, rfl⟩ (fun _ _ => Nat.lt_succ_self 3)

end Witnesses

/-! ## 4. Finite Decidable `Handoff.after` Post-Probe Recovery & `INCONSISTENT` Check (`T-B3`) -/

section HandoffAfterChecker

open Dao.Core.Kernel

/-- Post-probe feasibility specification evaluated on the **post-probe** state `t : S` (`s_out`,
never pre-probe `s_in`) and recovery action `b : B`. -/
structure PostProbeSpec (S : Type u) (B : Type v) where
  probeSafe : S → Prop
  postOK : S → B → Prop
  probeDelay : Nat
  probeCost : Nat
  actionTime : B → Nat
  actionCost : B → Nat
  deadline : S → Nat
  agency : S → Nat

/-- Post-probe recovery action `b` is acceptable, timely, and affordable at post-probe state `t`. -/
def TimelyOKPost {S : Type u} {B : Type v} (spec : PostProbeSpec S B) (t : S) (b : B) : Prop :=
  spec.postOK t b ∧
    spec.probeDelay + spec.actionTime b ≤ spec.deadline t ∧
    spec.probeCost + spec.actionCost b ≤ spec.agency t

/-- Exact `Handoff.after` post-probe recoverability criterion:
`Common ch X d aProbe` holds across `X`, `spec.probeSafe` holds across `X`, and every reachable
post-probe observation branch `o` (`∃ t, after ch X d aProbe o t`) admits a recovery action
`b ∈ menu` that satisfies `TimelyOKPost spec t b` for EVERY state `t` in `after ch X d aProbe o`. -/
def HandoffPostRecoverable {S D A O : Type u} {B : Type v}
    (ch : Handoff.Channel S D A O) (X : Handoff.Range S)
    (d : D) (aProbe : A) (menu : List B) (spec : PostProbeSpec S B) : Prop :=
  Handoff.Common ch X d aProbe ∧
    (∀ s, X.mem s → spec.probeSafe s) ∧
    (∀ o, (∃ t, Handoff.after ch X d aProbe o t) →
      ∃ b, b ∈ menu ∧ ∀ t, Handoff.after ch X d aProbe o t → TimelyOKPost spec t b)

/-- Operational 3-way verdict for active-perturbation probe planning and post-probe observation:
* `feasible`: `Common ∧ probeSafe` holds and every occupied post-probe branch `o` admits a common
  timely recovery action in `menu` (and observed report `oObs` has a nonempty `Handoff.after` preimage).
* `blocked`: pre-probe check fails (`¬ Common`, `¬ probeSafe`, or some reachable post-probe branch
  `o` is a dead-end with no recovery action in `menu`).
* `inconsistent`: observed report `oObs` has an empty `Handoff.after` preimage (`∀ s ∈ states, ...`),
  corresponding to `Inconsistent (悖)` rather than falsely certifying feasibility or solely blaming
  the physical model. -/
inductive ProbeVerdict : Type
  | feasible
  | blocked
  | inconsistent

private def anyList {α : Type u} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs =>
    match p x with
    | true => true
    | false => anyList p xs

private def allList {α : Type u} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs =>
    match p x with
    | true => allList p xs
    | false => false

private theorem anyListTrueIff {α : Type u} (p : α → Bool) :
    ∀ xs : List α, anyList p xs = true ↔ ∃ x, x ∈ xs ∧ p x = true
  | [] => ⟨fun h => False.elim (Bool.noConfusion h), fun ⟨_, hm, _⟩ => nomatch hm⟩
  | x :: xs => by
    dsimp only [anyList]
    cases hx : p x with
    | true =>
      dsimp only
      constructor
      · intro _
        exact ⟨x, List.Mem.head xs, hx⟩
      · intro _
        rfl
    | false =>
      dsimp only
      constructor
      · intro h
        obtain ⟨y, hy, hpy⟩ := (anyListTrueIff p xs).mp h
        exact ⟨y, List.Mem.tail x hy, hpy⟩
      · rintro ⟨y, hy, hpy⟩
        cases hy with
        | head => exact False.elim (Bool.noConfusion (hx.symm.trans hpy))
        | tail _ htl => exact (anyListTrueIff p xs).mpr ⟨y, htl, hpy⟩

private theorem allListTrueIff {α : Type u} (p : α → Bool) :
    ∀ xs : List α, allList p xs = true ↔ ∀ x, x ∈ xs → p x = true
  | [] => ⟨(fun _ _ hm => nomatch hm), (fun _ => rfl)⟩
  | x :: xs => by
    dsimp only [allList]
    cases hx : p x with
    | false =>
      dsimp only
      constructor
      · intro h
        exact False.elim (Bool.noConfusion h)
      · intro h
        exact False.elim (Bool.noConfusion (hx.symm.trans (h x (List.Mem.head xs))))
    | true =>
      dsimp only
      constructor
      · intro h y hy
        cases hy with
        | head => exact hx
        | tail _ htl => exact (allListTrueIff p xs).mp h y htl
      · intro h
        exact (allListTrueIff p xs).mpr (fun y htl => h y (List.Mem.tail x htl))

private theorem andBoolEqTrueIff (a b : Bool) :
    (match a with | true => b | false => false) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> constructor
  · intro h; exact False.elim (Bool.noConfusion h)
  · intro ⟨h, _⟩; exact False.elim (Bool.noConfusion h)
  · intro h; exact False.elim (Bool.noConfusion h)
  · intro ⟨h, _⟩; exact False.elim (Bool.noConfusion h)
  · intro h; exact False.elim (Bool.noConfusion h)
  · intro ⟨_, h⟩; exact False.elim (Bool.noConfusion h)
  · intro _; exact ⟨rfl, rfl⟩
  · intro _; rfl

/-- Boolean step-and-report check for pair `(s, t)` on report `o`. -/
def afterPairb {S D A O : Type u} (ch : Handoff.Channel S D A O) (d : D) (aProbe : A)
    (stepb : S → S → Bool) (eqO : O → O → Bool) (o : O) (s t : S) : Bool :=
  match stepb s t with
  | true => eqO (ch.report d s aProbe t) o
  | false => false

/-- Boolean check whether `t` lies in `Handoff.after ch X d aProbe o` relative to `states`. -/
def hasPreimageInStatesb {S D A O : Type u} (ch : Handoff.Channel S D A O) (d : D) (aProbe : A)
    (stepb : S → S → Bool) (eqO : O → O → Bool)
    (states : List S) (o : O) (t : S) : Bool :=
  anyList (fun s => afterPairb ch d aProbe stepb eqO o s t) states

private theorem hasPreimageInStatesbTrueIff {S D A O : Type u}
    {ch : Handoff.Channel S D A O} {X : Handoff.Range S} {d : D} {aProbe : A}
    {states : List S} (hCover : ∀ s, X.mem s ↔ s ∈ states)
    {stepb : S → S → Bool} (hStepb : ∀ s t, stepb s t = true ↔ (ch.move d).step s aProbe t)
    {eqO : O → O → Bool} (hEqO : ∀ x y, eqO x y = true ↔ x = y)
    (o : O) (t : S) :
    hasPreimageInStatesb ch d aProbe stepb eqO states o t = true ↔
      Handoff.after ch X d aProbe o t := by
  unfold hasPreimageInStatesb afterPairb
  constructor
  · intro h
    obtain ⟨s, hsIn, hPair⟩ := (anyListTrueIff _ states).mp h
    obtain ⟨hStep, hRep⟩ := (andBoolEqTrueIff _ _).mp hPair
    exact ⟨s, (hCover s).mpr hsIn, (hStepb s t).mp hStep, (hEqO _ _).mp hRep⟩
  · rintro ⟨s, hsMem, hStep, hRep⟩
    apply (anyListTrueIff _ states).mpr
    refine ⟨s, (hCover s).mp hsMem, ?_⟩
    exact (andBoolEqTrueIff _ _).mpr ⟨(hStepb s t).mpr hStep, (hEqO _ _).mpr hRep⟩

/-- Boolean check whether `∃ t, Handoff.after ch X d aProbe o t` is occupied. -/
def afterOccupiedb {S D A O : Type u} (ch : Handoff.Channel S D A O) (d : D) (aProbe : A)
    (stepb : S → S → Bool) (eqO : O → O → Bool)
    (states postStates : List S) (o : O) : Bool :=
  anyList (fun t => hasPreimageInStatesb ch d aProbe stepb eqO states o t) postStates

/-- `afterOccupiedb` returns `true` iff `Handoff.after ch X d aProbe o` is nonempty (`#[]` axioms). -/
theorem afterOccupiedbTrueIff {S D A O : Type u}
    (ch : Handoff.Channel S D A O) (X : Handoff.Range S) (d : D) (aProbe : A)
    (states postStates : List S)
    (hCover : ∀ s, X.mem s ↔ s ∈ states)
    (hPostCover : ∀ s t, X.mem s → (ch.move d).step s aProbe t → t ∈ postStates)
    (stepb : S → S → Bool) (hStepb : ∀ s t, stepb s t = true ↔ (ch.move d).step s aProbe t)
    (eqO : O → O → Bool) (hEqO : ∀ x y, eqO x y = true ↔ x = y)
    (o : O) :
    afterOccupiedb ch d aProbe stepb eqO states postStates o = true ↔
      ∃ t, Handoff.after ch X d aProbe o t := by
  unfold afterOccupiedb
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := (anyListTrueIff _ postStates).mp h
    exact ⟨t, (hasPreimageInStatesbTrueIff hCover hStepb hEqO o t).mp ht⟩
  · rintro ⟨t, s, hsMem, hStep, hRep⟩
    apply (anyListTrueIff _ postStates).mpr
    refine ⟨t, hPostCover s t hsMem hStep, ?_⟩
    exact (hasPreimageInStatesbTrueIff hCover hStepb hEqO o t).mpr ⟨s, hsMem, hStep, hRep⟩

/-- `afterOccupiedb` returns `false` iff every `s ∈ states` has no transition emitting `oObs`
(empty `Handoff.after` image, `#[]` axioms). -/
theorem afterEmptyIffFalse {S D A O : Type u}
    (ch : Handoff.Channel S D A O) (X : Handoff.Range S) (d : D) (aProbe : A)
    (states postStates : List S)
    (hCover : ∀ s, X.mem s ↔ s ∈ states)
    (hPostCover : ∀ s t, X.mem s → (ch.move d).step s aProbe t → t ∈ postStates)
    (stepb : S → S → Bool) (hStepb : ∀ s t, stepb s t = true ↔ (ch.move d).step s aProbe t)
    (eqO : O → O → Bool) (hEqO : ∀ x y, eqO x y = true ↔ x = y)
    (oObs : O) :
    afterOccupiedb ch d aProbe stepb eqO states postStates oObs = false ↔
      ∀ s, s ∈ states → ¬ ∃ t, (ch.move d).step s aProbe t ∧ ch.report d s aProbe t = oObs := by
  have hOcc := afterOccupiedbTrueIff ch X d aProbe states postStates hCover hPostCover stepb hStepb eqO hEqO oObs
  constructor
  · intro hFalse s hsIn ⟨t, hStep, hRep⟩
    have hTrue : afterOccupiedb ch d aProbe stepb eqO states postStates oObs = true :=
      hOcc.mpr ⟨t, s, (hCover s).mpr hsIn, hStep, hRep⟩
    exact Bool.noConfusion (hFalse.symm.trans hTrue)
  · intro hEmpty
    cases hB : afterOccupiedb ch d aProbe stepb eqO states postStates oObs with
    | false => rfl
    | true =>
      obtain ⟨t, s, hsMem, hStep, hRep⟩ := hOcc.mp hB
      exact False.elim (hEmpty s ((hCover s).mp hsMem) ⟨t, hStep, hRep⟩)

/-- Boolean check whether recovery action `b` satisfies `okPostb t b` for every post-probe state
`t ∈ postStates` in `Handoff.after ch X d aProbe o`. -/
def postBranchActionOKb {S D A O : Type u} {B : Type v}
    (ch : Handoff.Channel S D A O) (d : D) (aProbe : A)
    (stepb : S → S → Bool) (eqO : O → O → Bool) (okPostb : S → B → Bool)
    (states postStates : List S) (o : O) (b : B) : Bool :=
  allList (fun t =>
    match hasPreimageInStatesb ch d aProbe stepb eqO states o t with
    | true => okPostb t b
    | false => true)
    postStates

private theorem postBranchActionOKbTrueIff {S D A O : Type u} {B : Type v}
    {ch : Handoff.Channel S D A O} {X : Handoff.Range S} {d : D} {aProbe : A}
    {spec : PostProbeSpec S B}
    {states postStates : List S}
    (hCover : ∀ s, X.mem s ↔ s ∈ states)
    (hPostCover : ∀ s t, X.mem s → (ch.move d).step s aProbe t → t ∈ postStates)
    {stepb : S → S → Bool} (hStepb : ∀ s t, stepb s t = true ↔ (ch.move d).step s aProbe t)
    {eqO : O → O → Bool} (hEqO : ∀ x y, eqO x y = true ↔ x = y)
    {okPostb : S → B → Bool} (hOkPostb : ∀ t b, okPostb t b = true ↔ TimelyOKPost spec t b)
    (o : O) (b : B) :
    postBranchActionOKb ch d aProbe stepb eqO okPostb states postStates o b = true ↔
      ∀ t, Handoff.after ch X d aProbe o t → TimelyOKPost spec t b := by
  unfold postBranchActionOKb
  constructor
  · intro hAll t ⟨s, hsMem, hStep, hRep⟩
    have hIn : t ∈ postStates := hPostCover s t hsMem hStep
    have hIte := (allListTrueIff _ postStates).mp hAll t hIn
    have hPre : hasPreimageInStatesb ch d aProbe stepb eqO states o t = true :=
      (hasPreimageInStatesbTrueIff hCover hStepb hEqO o t).mpr ⟨s, hsMem, hStep, hRep⟩
    rw [hPre] at hIte
    exact (hOkPostb t b).mp hIte
  · intro hProp
    apply (allListTrueIff _ postStates).mpr
    intro t _
    cases hPre : hasPreimageInStatesb ch d aProbe stepb eqO states o t with
    | false => rfl
    | true =>
      exact (hOkPostb t b).mpr (hProp t ((hasPreimageInStatesbTrueIff hCover hStepb hEqO o t).mp hPre))

/-- Boolean check whether post-probe report branch `o` (when occupied) admits a common timely
recovery action in `menu`. -/
def postBranchRecoverableb {S D A O : Type u} {B : Type v}
    (ch : Handoff.Channel S D A O) (d : D) (aProbe : A)
    (stepb : S → S → Bool) (eqO : O → O → Bool) (okPostb : S → B → Bool)
    (states postStates : List S) (menu : List B) (o : O) : Bool :=
  match afterOccupiedb ch d aProbe stepb eqO states postStates o with
  | true => anyList (postBranchActionOKb ch d aProbe stepb eqO okPostb states postStates o) menu
  | false => true

private theorem postBranchRecoverablebTrueIff {S D A O : Type u} {B : Type v}
    {ch : Handoff.Channel S D A O} {X : Handoff.Range S} {d : D} {aProbe : A}
    {spec : PostProbeSpec S B}
    {states postStates : List S}
    (hCover : ∀ s, X.mem s ↔ s ∈ states)
    (hPostCover : ∀ s t, X.mem s → (ch.move d).step s aProbe t → t ∈ postStates)
    {stepb : S → S → Bool} (hStepb : ∀ s t, stepb s t = true ↔ (ch.move d).step s aProbe t)
    {eqO : O → O → Bool} (hEqO : ∀ x y, eqO x y = true ↔ x = y)
    {okPostb : S → B → Bool} (hOkPostb : ∀ t b, okPostb t b = true ↔ TimelyOKPost spec t b)
    (menu : List B) (o : O) :
    postBranchRecoverableb ch d aProbe stepb eqO okPostb states postStates menu o = true ↔
      ((∃ t, Handoff.after ch X d aProbe o t) →
        ∃ b, b ∈ menu ∧ ∀ t, Handoff.after ch X d aProbe o t → TimelyOKPost spec t b) := by
  unfold postBranchRecoverableb
  have hOccIff := afterOccupiedbTrueIff ch X d aProbe states postStates hCover hPostCover stepb hStepb eqO hEqO o
  cases hOcc : afterOccupiedb ch d aProbe stepb eqO states postStates o with
  | false =>
    constructor
    · intro _ hEx
      exact False.elim (Bool.noConfusion (hOcc.symm.trans (hOccIff.mpr hEx)))
    · intro _
      rfl
  | true =>
    constructor
    · intro hAny _
      obtain ⟨b, hbMem, hbOk⟩ := (anyListTrueIff _ menu).mp hAny
      exact ⟨b, hbMem, (postBranchActionOKbTrueIff hCover hPostCover hStepb hEqO hOkPostb o b).mp hbOk⟩
    · intro hProp
      obtain ⟨b, hbMem, hbOk⟩ := hProp (hOccIff.mp hOcc)
      apply (anyListTrueIff _ menu).mpr
      exact ⟨b, hbMem, (postBranchActionOKbTrueIff hCover hPostCover hStepb hEqO hOkPostb o b).mpr hbOk⟩

private def selectFirst {α : Type v} (p : α → Bool) : List α → α → α
  | [], dflt => dflt
  | x :: xs, dflt =>
    match p x with
    | true => x
    | false => selectFirst p xs dflt

private theorem selectFirstSpec {α : Type v} (p : α → Bool) (dflt : α) :
    ∀ xs : List α, anyList p xs = true →
      selectFirst p xs dflt ∈ xs ∧ p (selectFirst p xs dflt) = true
  | [], h => False.elim (Bool.noConfusion h)
  | x :: xs, h => by
    dsimp only [anyList, selectFirst] at h ⊢
    cases hx : p x with
    | true =>
      exact ⟨List.Mem.head xs, hx⟩
    | false =>
      rw [hx] at h
      obtain ⟨hMem, hP⟩ := selectFirstSpec p dflt xs h
      exact ⟨List.Mem.tail x hMem, hP⟩

/-- Constructive finite post-probe action selector `π : O → B` picking the first recovery action
in `menu` that satisfies `TimelyOKPost` across `Handoff.after ch X d aProbe o`. -/
def selectPostAction {S D A O : Type u} {B : Type v}
    (ch : Handoff.Channel S D A O) (d : D) (aProbe : A)
    (stepb : S → S → Bool) (eqO : O → O → Bool) (okPostb : S → B → Bool)
    (states postStates : List S) (menu : List B) (dflt : B) (o : O) : B :=
  selectFirst (postBranchActionOKb ch d aProbe stepb eqO okPostb states postStates o) menu dflt

/-- Finite executable pre-probe checker for `Handoff.after` post-probe recoverability:
verifies `Common`, `probeSafe` across `states`, and that every occupied branch in `reports` has
a common timely recovery action in `menu`. -/
def handoffPostCheckb {S D A O : Type u} {B : Type v}
    (ch : Handoff.Channel S D A O) (d : D) (aProbe : A)
    (stepb : S → S → Bool) (probeSafeb : S → Bool) (eqO : O → O → Bool)
    (okPostb : S → B → Bool) (states postStates : List S)
    (menu : List B) (reports : List O) : Bool :=
  match allList (fun s => anyList (fun t => stepb s t) postStates) states with
  | true =>
    match allList probeSafeb states with
    | true =>
      allList (postBranchRecoverableb ch d aProbe stepb eqO okPostb states postStates menu) reports
    | false => false
  | false => false

/-- **Sound & Complete Equivalence (`handoffPostCheckbIff`, `#[]` axioms):**
Under finite domain coverage (`hCover`, `hPostCover`, `hReports`) and faithful Boolean decidability
predicates (`hStepb`, `hSafeb`, `hEqO`, `hOkPostb`), `handoffPostCheckb = true` if and only if
`HandoffPostRecoverable ch X d aProbe menu spec` holds. -/
theorem handoffPostCheckbIff {S D A O : Type u} {B : Type v}
    (ch : Handoff.Channel S D A O) (X : Handoff.Range S)
    (d : D) (aProbe : A) (menu : List B) (spec : PostProbeSpec S B)
    (states postStates : List S) (reports : List O)
    (hCover : ∀ s, X.mem s ↔ s ∈ states)
    (hPostCover : ∀ s t, X.mem s → (ch.move d).step s aProbe t → t ∈ postStates)
    (hReports : ∀ s t, X.mem s → (ch.move d).step s aProbe t → ch.report d s aProbe t ∈ reports)
    (stepb : S → S → Bool) (hStepb : ∀ s t, stepb s t = true ↔ (ch.move d).step s aProbe t)
    (probeSafeb : S → Bool) (hSafeb : ∀ s, probeSafeb s = true ↔ spec.probeSafe s)
    (eqO : O → O → Bool) (hEqO : ∀ x y, eqO x y = true ↔ x = y)
    (okPostb : S → B → Bool) (hOkPostb : ∀ t b, okPostb t b = true ↔ TimelyOKPost spec t b) :
    handoffPostCheckb ch d aProbe stepb probeSafeb eqO okPostb states postStates menu reports = true ↔
      HandoffPostRecoverable ch X d aProbe menu spec := by
  unfold handoffPostCheckb HandoffPostRecoverable
  have hCommonIff :
      allList (fun s => anyList (fun t => stepb s t) postStates) states = true ↔
        Handoff.Common ch X d aProbe := by
    constructor
    · intro hAll s hsMem
      have hAny := (allListTrueIff _ states).mp hAll s ((hCover s).mp hsMem)
      obtain ⟨t, _, hSt⟩ := (anyListTrueIff _ postStates).mp hAny
      exact ⟨t, (hStepb s t).mp hSt⟩
    · intro hCommon
      apply (allListTrueIff _ states).mpr
      intro s hsIn
      obtain ⟨t, hSt⟩ := hCommon s ((hCover s).mpr hsIn)
      exact (anyListTrueIff _ postStates).mpr
        ⟨t, hPostCover s t ((hCover s).mpr hsIn) hSt, (hStepb s t).mpr hSt⟩
  have hSafeIff :
      allList probeSafeb states = true ↔ ∀ s, X.mem s → spec.probeSafe s := by
    constructor
    · intro hAll s hsMem
      exact (hSafeb s).mp ((allListTrueIff _ states).mp hAll s ((hCover s).mp hsMem))
    · intro hSafe
      exact (allListTrueIff _ states).mpr
        (fun s hsIn => (hSafeb s).mpr (hSafe s ((hCover s).mpr hsIn)))
  have hBranchesIff :
      allList (postBranchRecoverableb ch d aProbe stepb eqO okPostb states postStates menu) reports = true ↔
        ∀ o, (∃ t, Handoff.after ch X d aProbe o t) →
          ∃ b, b ∈ menu ∧ ∀ t, Handoff.after ch X d aProbe o t → TimelyOKPost spec t b := by
    constructor
    · intro hAll o hEx
      obtain ⟨t, s, hsMem, hStep, hRep⟩ := hEx
      have hoIn : o ∈ reports := hRep ▸ hReports s t hsMem hStep
      have hRec := (allListTrueIff _ reports).mp hAll o hoIn
      exact (postBranchRecoverablebTrueIff hCover hPostCover hStepb hEqO hOkPostb menu o).mp hRec ⟨t, s, hsMem, hStep, hRep⟩
    · intro hProp
      apply (allListTrueIff _ reports).mpr
      intro o _
      exact (postBranchRecoverablebTrueIff hCover hPostCover hStepb hEqO hOkPostb menu o).mpr (hProp o)
  have hAnd1 := andBoolEqTrueIff
    (allList (fun s => anyList (fun t => stepb s t) postStates) states)
    (match allList probeSafeb states with
     | true =>
       allList (postBranchRecoverableb ch d aProbe stepb eqO okPostb states postStates menu) reports
     | false => false)
  have hAnd2 := andBoolEqTrueIff
    (allList probeSafeb states)
    (allList (postBranchRecoverableb ch d aProbe stepb eqO okPostb states postStates menu) reports)
  constructor
  · intro h
    obtain ⟨h1, h23⟩ := hAnd1.mp h
    obtain ⟨h2, h3⟩ := hAnd2.mp h23
    exact ⟨hCommonIff.mp h1, hSafeIff.mp h2, hBranchesIff.mp h3⟩
  · rintro ⟨hC, hS, hB⟩
    exact hAnd1.mpr ⟨hCommonIff.mpr hC, hAnd2.mpr ⟨hSafeIff.mpr hS, hBranchesIff.mpr hB⟩⟩

/-- **Constructive Selector Equivalence (`handoffPostCheckbSelectorIff`, `#[]` axioms):**
`handoffPostCheckb = true` iff `Common ∧ probeSafe` holds and there exists a contingent post-probe
selector `π : O → B` (explicitly realized by `selectPostAction`) mapping every reachable branch `o`
into `menu` with `TimelyOKPost` on every post-probe state `t`. -/
theorem handoffPostCheckbSelectorIff {S D A O : Type u} {B : Type v}
    (ch : Handoff.Channel S D A O) (X : Handoff.Range S)
    (d : D) (aProbe : A) (menu : List B) (dflt : B) (spec : PostProbeSpec S B)
    (states postStates : List S) (reports : List O)
    (hCover : ∀ s, X.mem s ↔ s ∈ states)
    (hPostCover : ∀ s t, X.mem s → (ch.move d).step s aProbe t → t ∈ postStates)
    (hReports : ∀ s t, X.mem s → (ch.move d).step s aProbe t → ch.report d s aProbe t ∈ reports)
    (stepb : S → S → Bool) (hStepb : ∀ s t, stepb s t = true ↔ (ch.move d).step s aProbe t)
    (probeSafeb : S → Bool) (hSafeb : ∀ s, probeSafeb s = true ↔ spec.probeSafe s)
    (eqO : O → O → Bool) (hEqO : ∀ x y, eqO x y = true ↔ x = y)
    (okPostb : S → B → Bool) (hOkPostb : ∀ t b, okPostb t b = true ↔ TimelyOKPost spec t b) :
    handoffPostCheckb ch d aProbe stepb probeSafeb eqO okPostb states postStates menu reports = true ↔
      Handoff.Common ch X d aProbe ∧
        (∀ s, X.mem s → spec.probeSafe s) ∧
        ∃ π : O → B, ∀ o t, Handoff.after ch X d aProbe o t →
          π o ∈ menu ∧ TimelyOKPost spec t (π o) := by
  have hMain := handoffPostCheckbIff ch X d aProbe menu spec states postStates reports
    hCover hPostCover hReports stepb hStepb probeSafeb hSafeb eqO hEqO okPostb hOkPostb
  constructor
  · intro hTrue
    obtain ⟨hC, hS, hBranches⟩ := hMain.mp hTrue
    refine ⟨hC, hS, selectPostAction ch d aProbe stepb eqO okPostb states postStates menu dflt, ?_⟩
    intro o t hAfter
    obtain ⟨b, hbMem, hbOk⟩ := hBranches o ⟨t, hAfter⟩
    have hbOkBool : postBranchActionOKb ch d aProbe stepb eqO okPostb states postStates o b = true :=
      (postBranchActionOKbTrueIff hCover hPostCover hStepb hEqO hOkPostb o b).mpr hbOk
    have hAny : anyList (postBranchActionOKb ch d aProbe stepb eqO okPostb states postStates o) menu = true :=
      (anyListTrueIff _ menu).mpr ⟨b, hbMem, hbOkBool⟩
    obtain ⟨hSelMem, hSelOkBool⟩ := selectFirstSpec
      (postBranchActionOKb ch d aProbe stepb eqO okPostb states postStates o) dflt menu hAny
    exact ⟨hSelMem, (postBranchActionOKbTrueIff hCover hPostCover hStepb hEqO hOkPostb o _).mp hSelOkBool t hAfter⟩
  · rintro ⟨hC, hS, π, hPi⟩
    apply hMain.mpr
    refine ⟨hC, hS, fun o ⟨t, ht⟩ => ?_⟩
    exact ⟨π o, (hPi o t ht).1, fun t' ht' => (hPi o t' ht').2⟩

/-- Combined runtime classifier for an observed report `oObs`:
returns `.inconsistent` whenever `afterOccupiedb ... oObs = false` (empty preimage),
`.feasible` when `oObs` is occupied and `handoffPostCheckb = true`, and `.blocked` otherwise. -/
def classifyHandoffObserved {S D A O : Type u} {B : Type v}
    (ch : Handoff.Channel S D A O) (d : D) (aProbe : A)
    (stepb : S → S → Bool) (probeSafeb : S → Bool) (eqO : O → O → Bool)
    (okPostb : S → B → Bool) (states postStates : List S)
    (menu : List B) (reports : List O) (oObs : O) : ProbeVerdict :=
  match afterOccupiedb ch d aProbe stepb eqO states postStates oObs with
  | true =>
    match handoffPostCheckb ch d aProbe stepb probeSafeb eqO okPostb states postStates menu reports with
    | true => .feasible
    | false => .blocked
  | false => .inconsistent

/-- `classifyHandoffObserved ... oObs = .inconsistent` iff `∀ s ∈ states, ¬ ∃ t, step s aProbe t ∧ report ... = oObs`
(empty `Handoff.after` preimage, `#[]` axioms). -/
theorem classifyHandoffObservedInconsistentIff {S D A O : Type u} {B : Type v}
    (ch : Handoff.Channel S D A O) (X : Handoff.Range S)
    (d : D) (aProbe : A) (menu : List B)
    (states postStates : List S) (reports : List O)
    (hCover : ∀ s, X.mem s ↔ s ∈ states)
    (hPostCover : ∀ s t, X.mem s → (ch.move d).step s aProbe t → t ∈ postStates)
    (stepb : S → S → Bool) (hStepb : ∀ s t, stepb s t = true ↔ (ch.move d).step s aProbe t)
    (probeSafeb : S → Bool)
    (eqO : O → O → Bool) (hEqO : ∀ x y, eqO x y = true ↔ x = y)
    (okPostb : S → B → Bool) (oObs : O) :
    classifyHandoffObserved ch d aProbe stepb probeSafeb eqO okPostb states postStates menu reports oObs =
        .inconsistent ↔
      ∀ s, s ∈ states → ¬ ∃ t, (ch.move d).step s aProbe t ∧ ch.report d s aProbe t = oObs := by
  have hEmpty := afterEmptyIffFalse ch X d aProbe states postStates hCover hPostCover stepb hStepb eqO hEqO oObs
  unfold classifyHandoffObserved
  cases hOcc : afterOccupiedb ch d aProbe stepb eqO states postStates oObs with
  | false =>
    constructor
    · intro _
      exact hEmpty.mp hOcc
    · intro _
      rfl
  | true =>
    cases hChk : handoffPostCheckb ch d aProbe stepb probeSafeb eqO okPostb states postStates menu reports with
    | true =>
      constructor
      · intro h
        exact False.elim (ProbeVerdict.noConfusion h)
      · intro hNo
        exact False.elim (Bool.noConfusion (hOcc.symm.trans (hEmpty.mpr hNo)))
    | false =>
      constructor
      · intro h
        exact False.elim (ProbeVerdict.noConfusion h)
      · intro hNo
        exact False.elim (Bool.noConfusion (hOcc.symm.trans (hEmpty.mpr hNo)))

/-- Range-level characterization of `.inconsistent`: `classifyHandoffObserved ... oObs = .inconsistent`
iff `∀ t, ¬ Handoff.after ch X d aProbe oObs t` (`#[]` axioms). -/
theorem classifyHandoffObservedInconsistentRangeIff {S D A O : Type u} {B : Type v}
    (ch : Handoff.Channel S D A O) (X : Handoff.Range S)
    (d : D) (aProbe : A) (menu : List B)
    (states postStates : List S) (reports : List O)
    (hCover : ∀ s, X.mem s ↔ s ∈ states)
    (hPostCover : ∀ s t, X.mem s → (ch.move d).step s aProbe t → t ∈ postStates)
    (stepb : S → S → Bool) (hStepb : ∀ s t, stepb s t = true ↔ (ch.move d).step s aProbe t)
    (probeSafeb : S → Bool)
    (eqO : O → O → Bool) (hEqO : ∀ x y, eqO x y = true ↔ x = y)
    (okPostb : S → B → Bool) (oObs : O) :
    classifyHandoffObserved ch d aProbe stepb probeSafeb eqO okPostb states postStates menu reports oObs =
        .inconsistent ↔
      ∀ t, ¬ Handoff.after ch X d aProbe oObs t := by
  have h1 := classifyHandoffObservedInconsistentIff ch X d aProbe menu states postStates reports
    hCover hPostCover stepb hStepb probeSafeb eqO hEqO okPostb oObs
  constructor
  · intro hInc t ⟨s, hsMem, hStep, hRep⟩
    exact (h1.mp hInc) s ((hCover s).mp hsMem) ⟨t, hStep, hRep⟩
  · intro hNoAfter
    apply h1.mpr
    intro s hsIn ⟨t, hStep, hRep⟩
    exact hNoAfter t ⟨s, (hCover s).mpr hsIn, hStep, hRep⟩

/-- `classifyHandoffObserved ... oObs = .feasible` iff `oObs` is occupied and `HandoffPostRecoverable`
holds (`#[]` axioms). -/
theorem classifyHandoffObservedFeasibleIff {S D A O : Type u} {B : Type v}
    (ch : Handoff.Channel S D A O) (X : Handoff.Range S)
    (d : D) (aProbe : A) (menu : List B) (spec : PostProbeSpec S B)
    (states postStates : List S) (reports : List O)
    (hCover : ∀ s, X.mem s ↔ s ∈ states)
    (hPostCover : ∀ s t, X.mem s → (ch.move d).step s aProbe t → t ∈ postStates)
    (hReports : ∀ s t, X.mem s → (ch.move d).step s aProbe t → ch.report d s aProbe t ∈ reports)
    (stepb : S → S → Bool) (hStepb : ∀ s t, stepb s t = true ↔ (ch.move d).step s aProbe t)
    (probeSafeb : S → Bool) (hSafeb : ∀ s, probeSafeb s = true ↔ spec.probeSafe s)
    (eqO : O → O → Bool) (hEqO : ∀ x y, eqO x y = true ↔ x = y)
    (okPostb : S → B → Bool) (hOkPostb : ∀ t b, okPostb t b = true ↔ TimelyOKPost spec t b)
    (oObs : O) :
    classifyHandoffObserved ch d aProbe stepb probeSafeb eqO okPostb states postStates menu reports oObs =
        .feasible ↔
      (∃ t, Handoff.after ch X d aProbe oObs t) ∧
        HandoffPostRecoverable ch X d aProbe menu spec := by
  have hOccIff := afterOccupiedbTrueIff ch X d aProbe states postStates hCover hPostCover stepb hStepb eqO hEqO oObs
  have hChkIff := handoffPostCheckbIff ch X d aProbe menu spec states postStates reports
    hCover hPostCover hReports stepb hStepb probeSafeb hSafeb eqO hEqO okPostb hOkPostb
  unfold classifyHandoffObserved
  cases hOcc : afterOccupiedb ch d aProbe stepb eqO states postStates oObs with
  | false =>
    constructor
    · intro h
      exact False.elim (ProbeVerdict.noConfusion h)
    · rintro ⟨hEx, _⟩
      exact False.elim (Bool.noConfusion (hOcc.symm.trans (hOccIff.mpr hEx)))
  | true =>
    cases hChk : handoffPostCheckb ch d aProbe stepb probeSafeb eqO okPostb states postStates menu reports with
    | false =>
      constructor
      · intro h
        exact False.elim (ProbeVerdict.noConfusion h)
      · rintro ⟨_, hRec⟩
        exact False.elim (Bool.noConfusion (hChk.symm.trans (hChkIff.mpr hRec)))
    | true =>
      exact ⟨fun _ => ⟨hOccIff.mp hOcc, hChkIff.mp hChk⟩, fun _ => rfl⟩

/-- `classifyHandoffObserved ... oObs = .blocked` iff `oObs` is occupied and `¬ HandoffPostRecoverable`
holds (`#[]` axioms). -/
theorem classifyHandoffObservedBlockedIff {S D A O : Type u} {B : Type v}
    (ch : Handoff.Channel S D A O) (X : Handoff.Range S)
    (d : D) (aProbe : A) (menu : List B) (spec : PostProbeSpec S B)
    (states postStates : List S) (reports : List O)
    (hCover : ∀ s, X.mem s ↔ s ∈ states)
    (hPostCover : ∀ s t, X.mem s → (ch.move d).step s aProbe t → t ∈ postStates)
    (hReports : ∀ s t, X.mem s → (ch.move d).step s aProbe t → ch.report d s aProbe t ∈ reports)
    (stepb : S → S → Bool) (hStepb : ∀ s t, stepb s t = true ↔ (ch.move d).step s aProbe t)
    (probeSafeb : S → Bool) (hSafeb : ∀ s, probeSafeb s = true ↔ spec.probeSafe s)
    (eqO : O → O → Bool) (hEqO : ∀ x y, eqO x y = true ↔ x = y)
    (okPostb : S → B → Bool) (hOkPostb : ∀ t b, okPostb t b = true ↔ TimelyOKPost spec t b)
    (oObs : O) :
    classifyHandoffObserved ch d aProbe stepb probeSafeb eqO okPostb states postStates menu reports oObs =
        .blocked ↔
      (∃ t, Handoff.after ch X d aProbe oObs t) ∧
        ¬ HandoffPostRecoverable ch X d aProbe menu spec := by
  have hOccIff := afterOccupiedbTrueIff ch X d aProbe states postStates hCover hPostCover stepb hStepb eqO hEqO oObs
  have hChkIff := handoffPostCheckbIff ch X d aProbe menu spec states postStates reports
    hCover hPostCover hReports stepb hStepb probeSafeb hSafeb eqO hEqO okPostb hOkPostb
  unfold classifyHandoffObserved
  cases hOcc : afterOccupiedb ch d aProbe stepb eqO states postStates oObs with
  | false =>
    constructor
    · intro h
      exact False.elim (ProbeVerdict.noConfusion h)
    · rintro ⟨hEx, _⟩
      exact False.elim (Bool.noConfusion (hOcc.symm.trans (hOccIff.mpr hEx)))
  | true =>
    cases hChk : handoffPostCheckb ch d aProbe stepb probeSafeb eqO okPostb states postStates menu reports with
    | true =>
      constructor
      · intro h
        exact False.elim (ProbeVerdict.noConfusion h)
      · rintro ⟨_, hNot⟩
        exact False.elim (hNot (hChkIff.mp hChk))
    | false =>
      exact ⟨fun _ => ⟨hOccIff.mp hOcc, fun hRec => Bool.noConfusion (hChk.symm.trans (hChkIff.mpr hRec))⟩,
        fun _ => rfl⟩

end HandoffAfterChecker

/-! ## 5. Concrete Finite Witnesses (`stock 5→4` leak, `probeSafe` dead-end `o₂`, empty-image `INCONSISTENT`) -/

section HandoffWitnesses

open Dao.Core.Kernel

private def natFiveFourRange : Handoff.Range Nat where
  mem s := s = 5
  witness := ⟨5, rfl⟩

private def natFiveFourChannel : Handoff.Channel Nat PUnit PUnit PUnit where
  move _ := ⟨fun s _ t => s = 5 ∧ t = 4⟩
  report _ _ _ _ := PUnit.unit

private def natFiveFourSpec : PostProbeSpec Nat PUnit where
  probeSafe _ := True
  postOK t _ := 5 ≤ t
  probeDelay := 0
  probeCost := 0
  actionTime _ := 0
  actionCost _ := 0
  deadline _ := 1
  agency _ := 1

private def natFiveFourStepb (s t : Nat) : Bool :=
  if Nat.beq s 5 then Nat.beq t 4 else false

private def natFiveFourOkPostb (t : Nat) (_ : PUnit) : Bool :=
  Nat.ble 5 t

private def pUnitEq (_ _ : PUnit) : Bool := true

/-- **Witness 1 (`stock 5 → 4` Pre-Probe Stock Leak, `24` P1-1):**
Initial state `s = 5` satisfies pre-probe action guard `5 ≤ s` (so a naive pre-probe check passes),
yet probing transitions `5 → 4` (`Handoff.after ... 4`), violating `5 ≤ t` at post-probe state `4`.
`HandoffPostRecoverable` fails, `handoffPostCheckb = false`, and `classifyHandoffObserved = .blocked`
(`#[]` axioms). -/
theorem stockFiveToFourLeakWitness :
    (∀ s, natFiveFourRange.mem s → TimelyOKPost natFiveFourSpec s PUnit.unit) ∧
      Handoff.Common natFiveFourChannel natFiveFourRange PUnit.unit PUnit.unit ∧
      Handoff.after natFiveFourChannel natFiveFourRange PUnit.unit PUnit.unit PUnit.unit 4 ∧
      ¬ HandoffPostRecoverable natFiveFourChannel natFiveFourRange PUnit.unit PUnit.unit
        [PUnit.unit] natFiveFourSpec ∧
      handoffPostCheckb natFiveFourChannel PUnit.unit PUnit.unit
        natFiveFourStepb (fun _ => true) pUnitEq natFiveFourOkPostb
        [5] [4] [PUnit.unit] [PUnit.unit] = false ∧
      classifyHandoffObserved natFiveFourChannel PUnit.unit PUnit.unit
        natFiveFourStepb (fun _ => true) pUnitEq natFiveFourOkPostb
        [5] [4] [PUnit.unit] [PUnit.unit] PUnit.unit = .blocked := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro s hs
    rw [hs]
    exact ⟨Nat.le_refl 5, Nat.zero_le 1, Nat.zero_le 1⟩
  · intro s hs
    exact ⟨4, hs, rfl⟩
  · exact ⟨5, rfl, ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨_, _, hBranches⟩
    obtain ⟨_, _, hAll⟩ := hBranches PUnit.unit ⟨4, 5, rfl, ⟨rfl, rfl⟩, rfl⟩
    have hFour := hAll 4 ⟨5, rfl, ⟨rfl, rfl⟩, rfl⟩
    exact Nat.not_le_of_gt (Nat.lt_succ_self 4) hFour.1

private def branchRange : Handoff.Range Nat where
  mem s := s = 0
  witness := ⟨0, rfl⟩

private def branchChannel : Handoff.Channel Nat PUnit PUnit Bool where
  move _ := ⟨fun s _ t => s = 0 ∧ (t = 1 ∨ t = 2)⟩
  report _ _ _ t := !(Nat.beq t 1)

private def branchSpec : PostProbeSpec Nat PUnit where
  probeSafe _ := True
  postOK _ _ := True
  probeDelay := 0
  probeCost := 0
  actionTime _ := 1
  actionCost _ := 1
  deadline _ := 1
  agency t := if Nat.beq t 1 then 1 else 0

private def branchStepb (s t : Nat) : Bool :=
  if Nat.beq s 0 then (if Nat.beq t 1 then true else Nat.beq t 2) else false

private def branchOkPostb (t : Nat) (_ : PUnit) : Bool :=
  Nat.beq t 1

private def boolEq (x y : Bool) : Bool :=
  match x with
  | false =>
    match y with
    | false => true
    | true => false
  | true =>
    match y with
    | false => false
    | true => true

/-- **Witness 2 (`probeSafe` Dead-End Branch `o₂`, `25` P0-03):**
From `s = 0`, `Common` and `probeSafe` both hold, and branch `o₁ = false` (`s → good = 1`) is
recoverable (`TimelyOKPost branchSpec 1 PUnit.unit` holds). Yet branch `o₂ = true` (`s → bad = 2`)
exhausts post-probe agency (`0 < 1`), leaving NO recovery action in `menu`. The pre-probe checker
blocks emitting the probe (`¬ HandoffPostRecoverable`, `handoffPostCheckb = false`,
`classifyHandoffObserved ... false = .blocked`, `#[]` axioms). -/
theorem probeSafeDeadEndBranchWitness :
    Handoff.Common branchChannel branchRange PUnit.unit PUnit.unit ∧
      (∀ s, branchRange.mem s → branchSpec.probeSafe s) ∧
      (∃ b, b ∈ [PUnit.unit] ∧
        ∀ t, Handoff.after branchChannel branchRange PUnit.unit PUnit.unit false t →
          TimelyOKPost branchSpec t b) ∧
      Handoff.after branchChannel branchRange PUnit.unit PUnit.unit true 2 ∧
      ¬ HandoffPostRecoverable branchChannel branchRange PUnit.unit PUnit.unit
        [PUnit.unit] branchSpec ∧
      handoffPostCheckb branchChannel PUnit.unit PUnit.unit
        branchStepb (fun _ => true) boolEq branchOkPostb
        [0] [1, 2] [PUnit.unit] [false, true] = false ∧
      classifyHandoffObserved branchChannel PUnit.unit PUnit.unit
        branchStepb (fun _ => true) boolEq branchOkPostb
        [0] [1, 2] [PUnit.unit] [false, true] false = .blocked := by
  refine ⟨?_, fun _ _ => trivial, ?_, ?_, ?_, rfl, rfl⟩
  · intro s hs
    exact ⟨1, hs, Or.inl rfl⟩
  · refine ⟨PUnit.unit, List.Mem.head [], ?_⟩
    rintro t ⟨s, _, ⟨_, hOr⟩, hRep⟩
    cases hOr with
    | inl h1 =>
      rw [h1]
      exact ⟨trivial, Nat.le_refl 1, Nat.le_refl 1⟩
    | inr h2 =>
      rw [h2] at hRep
      exact False.elim (Bool.noConfusion hRep)
  · exact ⟨0, rfl, ⟨rfl, Or.inr rfl⟩, rfl⟩
  · rintro ⟨_, _, hBranches⟩
    obtain ⟨_, _, hAll⟩ := hBranches true ⟨2, 0, rfl, ⟨rfl, Or.inr rfl⟩, rfl⟩
    have hBad := hAll 2 ⟨0, rfl, ⟨rfl, Or.inr rfl⟩, rfl⟩
    exact Nat.not_le_of_gt (Nat.succ_pos 0) hBad.2.2

private def obsOnlyFalseChannel : Handoff.Channel Nat PUnit PUnit Bool where
  move _ := ⟨fun s _ t => s = 0 ∧ t = 1⟩
  report _ _ _ _ := false

private def obsOnlyFalseStepb (s t : Nat) : Bool :=
  if Nat.beq s 0 then Nat.beq t 1 else false

/-- **Witness 3 (Empty-Image `INCONSISTENT` / 悖):**
Even when every model-predicted branch (`[false]`) passes `handoffPostCheckb = true`, an observed
report `oObs = true` with an empty `Handoff.after` preimage (`∀ s ∈ [0], ¬ ∃ t, ... ∧ report = true`
and `∀ t, ¬ Handoff.after ... true t`) causes `classifyHandoffObserved` to return `.inconsistent`,
never `.feasible` (`#[]` axioms). -/
theorem emptyImageInconsistentWitness :
    handoffPostCheckb obsOnlyFalseChannel PUnit.unit PUnit.unit
        obsOnlyFalseStepb (fun _ => true) boolEq branchOkPostb
        [0] [1] [PUnit.unit] [false] = true ∧
      (∀ s, s ∈ ([0] : List Nat) →
        ¬ ∃ t, (obsOnlyFalseChannel.move PUnit.unit).step s PUnit.unit t ∧
          obsOnlyFalseChannel.report PUnit.unit s PUnit.unit t = true) ∧
      (∀ t, ¬ Handoff.after obsOnlyFalseChannel branchRange PUnit.unit PUnit.unit true t) ∧
      classifyHandoffObserved obsOnlyFalseChannel PUnit.unit PUnit.unit
        obsOnlyFalseStepb (fun _ => true) boolEq branchOkPostb
        [0] [1] [PUnit.unit] [false] true = .inconsistent := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · intro s _ ⟨t, _, hRep⟩
    exact Bool.noConfusion hRep
  · rintro t ⟨s, _, _, hRep⟩
    exact Bool.noConfusion hRep

end HandoffWitnesses

end Dao.Alignment.Theory.TimelyObservation
