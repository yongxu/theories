import Dao.Core.Observation
import Dao.Core.FiniteLog

set_option genInjectivity false

/-!
# Timely Observation Criterion `K(z)` (`Dao.Alignment.TimelyObservation`)

Pure `0`-axiom (`Init` + `Dao.Core.{Observation,FiniteLog}` ONLY, zero `Dao.Core.Meta`, zero `Lean`,
zero `.injEq` `propext` exemption) formalization connecting `FiniteLog` (epistemic prefix split),
`Observation.Response` (common acceptable actions over an observation fibre), deadline feasibility,
and bearer agency/cost constraints in one operational criterion:

Let `Cell B q z s := B s ∧ q s = z` be the admissible states compatible with reading `z`, and
`CommonOK B q OK z a := ∀ s, Cell B q z s → OK s a` be the common acceptable set
`K(z) = ⋂_{s ∈ Cell(B, q, z)} OK(s)`.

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
3. **Deadline & agency obstruction (`lateProbeRefutesCorrection`, `agencyShortfallRefutesCorrection`,
   `twoStateTimelyVsLateProbe`):** a probe that arrives too late (`deadline < delay + actionTime`)
   or exceeds bearer agency fails even when it separates every hidden state.

Scope note: this characterizes feasibility within an explicitly supplied `(B, q, OK, deadline, agency)`
specification; verifying whether reality belongs to `B` or meets latency bounds requires external
evidence.
-/

namespace Dao.Alignment.TimelyObservation

open Dao.Core.Observation
open Dao.Core.FiniteLog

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

/-- Contingent policy `π : E → A` safely probes every state in `Cell B q z` and always yields a
timely, affordable, acceptable action. -/
def TimelyContingentCorrection (B : S → Prop) (q : S → Q) (OK : S → A → Prop)
    (z : Q) (e : ProbeSpec S A E) (π : E → A) : Prop :=
  (∀ s, Cell B q z s → e.probeSafe s) ∧
    (∀ s, Cell B q z s → TimelyOK OK e s (π (e.probeOut s)))

/-- **Case 2 (selector form, constructive without classical choice):**
A timely contingent corrective policy exists iff the probe is safe across `Cell B q z` and some
selector picks a common timely action on every post-probe observation fibre. -/
theorem timelyObservationCreatesCorrectionIff
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q) (e : ProbeSpec S A E) :
    (∃ π : E → A, TimelyContingentCorrection B q OK z e π) ↔
      (∀ s, Cell B q z s → e.probeSafe s) ∧
        (∃ π : E → A, ∀ r, Response.Common (Cell B q z) e.probeOut (TimelyOK OK e) r (π r)) := by
  constructor
  · rintro ⟨π, hSafe, hPost⟩
    refine ⟨hSafe, (Response.sharedIffCommon (Cell B q z) e.probeOut (TimelyOK OK e)).mp ⟨π, hPost⟩⟩
  · rintro ⟨hSafe, hCommon⟩
    obtain ⟨π, hPost⟩ :=
      (Response.sharedIffCommon (Cell B q z) e.probeOut (TimelyOK OK e)).mpr hCommon
    exact ⟨π, hSafe, hPost⟩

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

/-- Constructive finite selector searching `menu : List A` relative to an exact finite state list
`states`. -/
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
    obtain ⟨a, ha⟩ := hPointwise (e.probeOut s) ⟨s, hs, rfl⟩
    have haTimely : TimelyOK OK e s a := ha s ⟨hs, rfl⟩
    have haMem : a ∈ menu := hMenu s a hs haTimely.1
    have hEx : ∃ a', a' ∈ menu ∧ ∀ s', s' ∈ states → e.probeOut s' = e.probeOut s →
        okb s' a' = true :=
      ⟨a, haMem, fun s' hs' hOut =>
        (hOkb s' a).mpr (ha s' ⟨(hCover s').mpr hs', hOut⟩)⟩
    exact (hOkb s _).mp (selectFromMenu_sound hEqE menu dflt hEx s ((hCover s).mp hs) rfl)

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

end Dao.Alignment.TimelyObservation
