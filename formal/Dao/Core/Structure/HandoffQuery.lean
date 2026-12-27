import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.ResponseDiagnosis
import Dao.Core.Structure.ChoiceScope

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Coupled events and one adaptive follow-up probe at a handoff

A sender sees a hidden situation and sends one message before a public event
occurs. The event may simultaneously filter which situations remain possible
and change which actions succeed. After seeing the message and the event, the
receiver may make one adaptive follow-up probe chosen from an allowed family
before acting.

**Main theorem.** `coupledCellIff`: on a finite table of situations and menus,
a fixed message and probe schedule admit a correct partial action rule exactly
when every surviving feasible cell keeps its chosen probe legal and splits
every finite-response obstruction.

**Main theorem.** `finiteOneProbeCapacityIffCover`: a finite alphabet of size
`k` admits a message and one adaptive probe schedule exactly when the listed
situations are covered by `k` groups whose event-filtered feasible subcells
each admit a legal separating probe.

**Main theorem.** `coupledEventScopeIff`: within one message cell, pointwise
feasibility after an event guarantees a common action on every public subrange
exactly when pairwise action covers hold on the subcell filtered by that event.

**Main theorem.** `eventLeakStrictlyWeakensNested`: event filtering strictly
weakens the uncoupled nested-support requirement of `ChoiceScope.allMenusIff`.

**Main theorem.** `ticketsFourSixFourTwo`: on the six three-ticket boards,
sending after the revocation takes four messages, sending before without a
probe takes six, allowing one binary probe only after revocation restores four,
and allowing one binary probe in all cases brings the minimum to two.

**Assumes.** Finite lists of situations, menus, and probes with decidable
equality and acceptability for the constructive finite-table characterizations.
Unlike `ChoiceScope.prioritiesIff` (which allows arbitrary infinite state and
action types) and `FiniteResponse.onDemandIff` (which needs no equality test
on the second alphabet), the finite-table characterizations here do not subsume
those two theorems in full generality. One-round adaptive probing corresponds to
the single-step case of `Dao.Alignment.ContextualChoice`, extended with event
filtering (`admits`) and a pre-event message `msg`.

**Does not show.** How a sender learns which distinctions matter, that a probe
reply arrives before a physical deadline (compare `Differences.mustBeInTime`),
or that an actual world obeys the stated table.
-/

namespace Dao.Core.Structure.HandoffQuery

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteResponse
open Dao.Core.Kernel.ResponseDiagnosis
open Dao.Core.Structure.ChoiceScope
open Dao.Core.Structure.OrderAndCycles

universe u v w x y z

/-! ## 1. Constructive List & Finite-Search Helpers -/

/-- Structural list filter keeping proofs independent of external list axioms. -/
def filterList {α : Type u} (p : α → Bool) : List α → List α
  | [] => []
  | a :: as => if p a then a :: filterList p as else filterList p as

theorem memFilterListIff {α : Type u} (p : α → Bool) (xs : List α) (a : α) :
    a ∈ filterList p xs ↔ a ∈ xs ∧ p a = true := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h
  | cons x xs ih =>
    unfold filterList
    cases hx : p x with
    | false =>
      refine ih.trans ⟨fun h => ⟨.tail _ h.1, h.2⟩, fun h => ?_⟩
      cases h.1 with
      | head => exact False.elim (Bool.noConfusion (hx.symm.trans h.2))
      | tail _ m => exact ⟨m, h.2⟩
    | true =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨.head _, hx⟩
        | tail _ m =>
          obtain ⟨mx, px⟩ := ih.mp m
          exact ⟨.tail _ mx, px⟩
      · rintro ⟨m, pa⟩
        cases m with
        | head => exact .head _
        | tail _ mx => exact .tail _ (ih.mpr ⟨mx, pa⟩)

/-- Decidable check for `∀ s ∈ xs, p s`. -/
def decideForallList {α : Type u} (p : α → Prop) [∀ a, Decidable (p a)] (xs : List α) :
    Decidable (∀ a, a ∈ xs → p a) :=
  match findOrRefute (fun a => ¬ p a) xs with
  | .inl hit => .isFalse (fun all => hit.property.2 (all hit.val hit.property.1))
  | .inr miss => .isTrue (fun a ma =>
      if h : p a then h else False.elim (miss.down a ma h))

/-- Find the smallest `i : Fin k` satisfying a decidable predicate, or refute all. -/
def findFinGo {k : Nat} (p : Fin k → Prop) [∀ i, Decidable (p i)] :
    (m : Nat) → m ≤ k →
      {i : Fin k // i.val < m ∧ p i} ⊕ PLift (∀ i : Fin k, i.val < m → ¬ p i)
  | 0, _ => .inr ⟨fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | m + 1, hm =>
    let idx : Fin k := ⟨m, hm⟩
    match findFinGo p m (Nat.le_of_succ_le hm) with
    | .inl hit => .inl ⟨hit.val, Nat.lt_succ_of_lt hit.property.1, hit.property.2⟩
    | .inr miss =>
      if h : p idx then
        .inl ⟨idx, Nat.lt_succ_self m, h⟩
      else
        .inr ⟨fun i hi =>
          match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
          | .inl hlt => miss.down i hlt
          | .inr heq =>
            have hEq : i = idx := Fin.ext heq
            hEq ▸ h⟩

def findFinVal {k : Nat} (p : Fin k → Prop) [∀ i, Decidable (p i)] :
    {i : Fin k // p i} ⊕ PLift (∀ i : Fin k, ¬ p i) :=
  match findFinGo p k (Nat.le_refl k) with
  | .inl hit => .inl ⟨hit.val, hit.property.2⟩
  | .inr miss => .inr ⟨fun i => miss.down i i.isLt⟩

/-! ## 2. Coupled Handoff-Query Specification and Regimes -/

/-- A coupled handoff-and-probe specification:
- `admits e s`: public event `e` can occur in situation `s` (revealing information about `s`);
- `ok e s a`: action `a` meets the requirement in `s` after event `e`;
- `canProbe e p s`: probe `p` is legally available in `(e, s)`;
- `reply e p s`: observation returned by probe `p` in `(e, s)`. -/
structure HandoffSpec (S : Type u) (Ev : Type v) (A : Type w) (P : Type x) (R : Type y) where
  admits : Ev → S → Prop
  ok : Ev → S → A → Prop
  canProbe : Ev → P → S → Prop
  reply : Ev → P → S → R

section FiniteTable

variable {S : Type u} {Ev : Type v} {A : Type w} {P : Type x} {R : Type y} {M : Type z}

/-- Situation `s` still has an acceptable action in `menu e` after event `e`. -/
def FeasibleOn (menu : Ev → List A) (H : HandoffSpec S Ev A P R) (e : Ev) (s : S) : Prop :=
  ∃ a, a ∈ menu e ∧ H.ok e s a

def decideFeasibleOn (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
    [∀ e s a, Decidable (H.ok e s a)] (e : Ev) (s : S) : Decidable (FeasibleOn menu H e s) :=
  match findOrRefute (fun a => H.ok e s a) (menu e) with
  | .inl hit => .isTrue ⟨hit.val, hit.property⟩
  | .inr miss => .isFalse (fun ⟨a, ma, ha⟩ => miss.down a ma ha)

/-- Surviving feasible rows in message cell `m` after event `e`. -/
def survivingCell (states : List S) (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
    (msg : S → M) [DecidableEq M] [∀ e s, Decidable (H.admits e s)]
    [∀ e s a, Decidable (H.ok e s a)] (m : M) (e : Ev) : List S :=
  letI : ∀ s, Decidable (FeasibleOn menu H e s) := decideFeasibleOn menu H e
  filterList (fun s => decide (msg s = m ∧ H.admits e s ∧ FeasibleOn menu H e s)) states

theorem memSurvivingCellIff (states : List S) (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
    (msg : S → M) [DecidableEq M] [∀ e s, Decidable (H.admits e s)]
    [∀ e s a, Decidable (H.ok e s a)] (m : M) (e : Ev) (s : S) :
    s ∈ survivingCell states menu H msg m e ↔
      s ∈ states ∧ msg s = m ∧ H.admits e s ∧ FeasibleOn menu H e s := by
  letI : ∀ s, Decidable (FeasibleOn menu H e s) := decideFeasibleOn menu H e
  unfold survivingCell
  refine (memFilterListIff _ states s).trans ?_
  constructor
  · rintro ⟨ms, hd⟩
    exact ⟨ms, of_decide_eq_true hd⟩
  · rintro ⟨ms, h⟩
    exact ⟨ms, decide_eq_true h⟩

/-- Surviving feasible rows for event `e` within an arbitrary finite subset `group : List S`. -/
def eventSubcell (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
    [∀ e s, Decidable (H.admits e s)] [∀ e s a, Decidable (H.ok e s a)]
    (e : Ev) (group : List S) : List S :=
  letI : ∀ s, Decidable (FeasibleOn menu H e s) := decideFeasibleOn menu H e
  filterList (fun s => decide (H.admits e s ∧ FeasibleOn menu H e s)) group

theorem memEventSubcellIff (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
    [∀ e s, Decidable (H.admits e s)] [∀ e s a, Decidable (H.ok e s a)]
    (e : Ev) (group : List S) (s : S) :
    s ∈ eventSubcell menu H e group ↔
      s ∈ group ∧ H.admits e s ∧ FeasibleOn menu H e s := by
  letI : ∀ s, Decidable (FeasibleOn menu H e s) := decideFeasibleOn menu H e
  unfold eventSubcell
  refine (memFilterListIff _ group s).trans ?_
  constructor
  · rintro ⟨ms, hd⟩
    exact ⟨ms, of_decide_eq_true hd⟩
  · rintro ⟨ms, h⟩
    exact ⟨ms, decide_eq_true h⟩

/-- Partial-rule solvability for a fixed message `msg` and adaptive probe schedule `pick`:
matches `FiniteResponse.CorrectAt` on every `(m, e)` surviving feasible cell. -/
def SolvableFixedPick (states : List S) (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
    (msg : S → M) (pick : M → Ev → P)
    [DecidableEq M] [∀ e s, Decidable (H.admits e s)] [∀ e s a, Decidable (H.ok e s a)] : Prop :=
  (∀ m e s, s ∈ survivingCell states menu H msg m e → H.canProbe e (pick m e) s) ∧
  ∃ act : M → Ev → R → Option A, ∀ m e r,
    CorrectAt (survivingCell states menu H msg m e) (menu e) (H.ok e)
      (H.reply e (pick m e)) r (act m e r)

/-- Regime 2: send `msg` first, observe `e`, then adaptively pick one probe `pick m e`. -/
def SolvableWithOneProbe (states : List S) (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
    (msg : S → M)
    [DecidableEq M] [∀ e s, Decidable (H.admits e s)] [∀ e s a, Decidable (H.ok e s a)] : Prop :=
  ∃ pick : M → Ev → P, SolvableFixedPick states menu H msg pick

/-- Regime 1 (no follow-up probe): collapse `P` and `R` to `PUnit.{1}`. -/
abbrev noProbeSpec (admits : Ev → S → Prop) (ok : Ev → S → A → Prop) :
    HandoffSpec S Ev A PUnit.{1} PUnit.{1} where
  admits := admits
  ok := ok
  canProbe _ _ _ := True
  reply _ _ _ := PUnit.unit

def SolvableNoProbe (states : List S) (menu : Ev → List A)
    (admits : Ev → S → Prop) (ok : Ev → S → A → Prop) (msg : S → M)
    [DecidableEq M] [∀ e s, Decidable (admits e s)] [∀ e s a, Decidable (ok e s a)] : Prop :=
  SolvableWithOneProbe states menu (noProbeSpec admits ok) msg

/-- Regime 0 (event revealed before the message is sent, no follow-up probe). -/
def SolvableEventFirst (states : List S) (menu : Ev → List A)
    (admits : Ev → S → Prop) (ok : Ev → S → A → Prop) (M : Type z)
    [DecidableEq M] [∀ e s, Decidable (admits e s)] [∀ e s a, Decidable (ok e s a)] : Prop :=
  ∀ e : Ev, ∃ msg : S → M, ∃ act : M → Option A, ∀ m,
    CorrectAt (eventSubcell menu (noProbeSpec admits ok) e states) (menu e) (ok e) msg m (act m)

/-- Unifying "report failure when no action works" by lifting actions to `Option A`:
`none` succeeds exactly on infeasible rows. -/
def withFailureReport (menu : Ev → List A) (H : HandoffSpec S Ev A P R) :
    HandoffSpec S Ev (Option A) P R where
  admits := H.admits
  ok e s oa := match oa with
    | some a => a ∈ menu e ∧ H.ok e s a
    | none => ¬ FeasibleOn menu H e s
  canProbe := H.canProbe
  reply := H.reply

def menuWithNone (menu : Ev → List A) (e : Ev) : List (Option A) :=
  none :: (menu e).map some

/-- **Exact finite-table characterization for fixed `(msg, pick)` (`coupledCellIff`):**
reuses `FiniteResponse.repairIff` on each surviving feasible `(m, e)` cell. -/
theorem coupledCellIff (states : List S) (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
    (msg : S → M) (pick : M → Ev → P)
    [DecidableEq M] [DecidableEq R]
    [∀ e s, Decidable (H.admits e s)] [∀ e s a, Decidable (H.ok e s a)] :
    SolvableFixedPick states menu H msg pick ↔
      ∀ m e,
        (∀ s, s ∈ survivingCell states menu H msg m e → H.canProbe e (pick m e) s) ∧
        SplitsAll (survivingCell states menu H msg m e) (menu e) (H.ok e)
          (H.reply e (pick m e)) := by
  constructor
  · rintro ⟨hLeg, act, hCorr⟩ m e
    refine ⟨hLeg m e, ?_⟩
    exact (repairIff (survivingCell states menu H msg m e) (menu e) (H.ok e)
      (H.reply e (pick m e))).mp ⟨act m e, hCorr m e⟩
  · intro hAll
    refine ⟨fun m e => (hAll m e).1,
      fun m e r => (Dao.Core.Kernel.FiniteResponse.rule (survivingCell states menu H msg m e) (menu e)
        (H.ok e) (H.reply e (pick m e)) (hAll m e).2 r).val,
      fun m e r => (Dao.Core.Kernel.FiniteResponse.rule (survivingCell states menu H msg m e) (menu e)
        (H.ok e) (H.reply e (pick m e)) (hAll m e).2 r).property⟩

/-- **Supplement characterization (`coupledSupplementIff`):**
given a base observation `see` (or event-filtered reading) inside each `(m, e)` cell, adding a
probe reply splits all remaining obstructions iff it separates every irreducible obstruction
left intact by `see` (direct reuse of `ResponseDiagnosis.supplementIff`). -/
theorem coupledSupplementIff {E : Type _} [DecidableEq E] [DecidableEq M] [DecidableEq R]
    (states : List S) (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
    (msg : S → M) (pick : M → Ev → P) (see : Ev → S → E)
    [∀ e s, Decidable (H.admits e s)] [∀ e s a, Decidable (H.ok e s a)] :
    (∀ m e, SplitsAll (survivingCell states menu H msg m e) (menu e) (H.ok e)
        (fun s => (see e s, H.reply e (pick m e) s))) ↔
      ∀ m e, ∀ b : Obstruction (survivingCell states menu H msg m e) (menu e) (H.ok e),
        Obstruction.Irreducible b → ¬ b.Split (see e) → b.Split (H.reply e (pick m e)) := by
  constructor
  · intro h m e
    exact (supplementIff (states := survivingCell states menu H msg m e)
      (menu := menu e) (ok := H.ok e) (see := see e) (msg := H.reply e (pick m e))).mp (h m e)
  · intro h m e
    exact (supplementIff (states := survivingCell states menu H msg m e)
      (menu := menu e) (ok := H.ok e) (see := see e) (msg := H.reply e (pick m e))).mpr (h m e)

/-- Total-rule solvability over the full carrier `S` (no `Option A` abstention).

Honest scope note: the antecedent `(∃ a, H.ok e s a) → ...` silently exempts infeasible `(e, s)`
rows from both the probe-legality (`H.canProbe`) and `H.ok` obligations. Callers needing
non-exempting total handling of infeasible rows should lift through `withFailureReport`. -/
def TotalFixedPick (H : HandoffSpec S Ev A P R) (msg : S → M) (pick : M → Ev → P) : Prop :=
  ∃ act : M → Ev → R → A, ∀ s e, H.admits e s → (∃ a, H.ok e s a) →
    H.canProbe e (pick (msg s) e) s ∧
    H.ok e s (act (msg s) e (H.reply e (pick (msg s) e) s))

/-- **Bridge between total rules and finite-table obstructions (`totalFixedPickIff`):**
explicitly requires coverage (`cover`), menu retention (`KeepsAChoice` per cell), and a
filler element (`Nonempty A`) for unused transcripts, mirroring `FiniteResponse.sharedIff`. -/
theorem totalFixedPickIff (states : List S) (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
    (msg : S → M) (pick : M → Ev → P)
    [DecidableEq M] [DecidableEq R]
    [∀ e s, Decidable (H.admits e s)] [∀ e s a, Decidable (H.ok e s a)]
    (cover : ∀ s, s ∈ states)
    (menuFeas : ∀ e s, H.admits e s → (∃ a, H.ok e s a) → FeasibleOn menu H e s)
    (keep : ∀ m e, KeepsAChoice (survivingCell states menu H msg m e) (menu e)
      (H.ok e) (H.reply e (pick m e)))
    (inhab : Nonempty A) :
    TotalFixedPick H msg pick ↔ SolvableFixedPick states menu H msg pick := by
  refine Iff.trans ?_ (coupledCellIff states menu H msg pick).symm
  constructor
  · rintro ⟨act, hAct⟩ m e
    refine ⟨fun s ms => ?_, ?_⟩
    · have hMem := (memSurvivingCellIff states menu H msg m e s).mp ms
      have hEx : ∃ a, H.ok e s a := let ⟨a, _, ha⟩ := hMem.2.2.2; ⟨a, ha⟩
      have hP := (hAct s e hMem.2.2.1 hEx).1
      rw [hMem.2.1] at hP
      exact hP
    · refine splitsOfShared (B := fun s => s ∈ survivingCell states menu H msg m e)
        (fun _ h => h) (keep m e) ⟨act m e, fun s ms => ?_⟩
      have hMem := (memSurvivingCellIff states menu H msg m e s).mp ms
      have hEx : ∃ a, H.ok e s a := let ⟨a, _, ha⟩ := hMem.2.2.2; ⟨a, ha⟩
      have hOk := (hAct s e hMem.2.2.1 hEx).2
      rw [hMem.2.1] at hOk
      exact hOk
  · intro hAll
    obtain ⟨a₀⟩ := inhab
    let act : M → Ev → R → A := fun m e r =>
      ((Dao.Core.Kernel.FiniteResponse.rule (survivingCell states menu H msg m e) (menu e)
        (H.ok e) (H.reply e (pick m e)) (hAll m e).2 r).val).getD a₀
    refine ⟨act, fun s e hAdm hEx => ?_⟩
    have hMem : s ∈ survivingCell states menu H msg (msg s) e :=
      (memSurvivingCellIff states menu H msg (msg s) e s).mpr
        ⟨cover s, rfl, hAdm, menuFeas e s hAdm hEx⟩
    refine ⟨(hAll (msg s) e).1 s hMem, ?_⟩
    let res := Dao.Core.Kernel.FiniteResponse.rule (survivingCell states menu H msg (msg s) e) (menu e)
      (H.ok e) (H.reply e (pick (msg s) e)) (hAll (msg s) e).2 (H.reply e (pick (msg s) e) s)
    change H.ok e s (res.val.getD a₀)
    have hProp := res.property
    cases hv : res.val with
    | none =>
      rw [hv] at hProp
      exact False.elim (hProp ⟨s, hMem, rfl⟩)
    | some a =>
      rw [hv] at hProp
      exact hProp.2.2 s hMem rfl

/-! ## 3. Constructive Finite-Alphabet Capacity iff Group Cover -/

/-- A finite subcell `cell` is served by some probe in `probes e`. -/
def CellFits (menu : Ev → List A) (H : HandoffSpec S Ev A P R) (probes : Ev → List P)
    (e : Ev) (cell : List S) : Prop :=
  ∃ p, p ∈ probes e ∧ (∀ s, s ∈ cell → H.canProbe e p s) ∧
    SplitsAll cell (menu e) (H.ok e) (H.reply e p)

/-- Constructively decide whether a given probe `p` serves `cell`, using `FiniteResponse.solve`. -/
def decideProbeFits (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
    [DecidableEq R] [∀ e s a, Decidable (H.ok e s a)] [∀ e p s, Decidable (H.canProbe e p s)]
    (e : Ev) (cell : List S) (p : P) :
    Decidable ((∀ s, s ∈ cell → H.canProbe e p s) ∧
      SplitsAll cell (menu e) (H.ok e) (H.reply e p)) :=
  match decideForallList (fun s => H.canProbe e p s) cell with
  | .isFalse hNo => .isFalse (fun h => hNo h.1)
  | .isTrue hLeg =>
    match Dao.Core.Kernel.FiniteResponse.solve cell (menu e) (H.ok e) (H.reply e p) with
    | .rule f hCorr =>
      .isTrue ⟨hLeg, (repairIff cell (menu e) (H.ok e) (H.reply e p)).mp ⟨f, hCorr⟩⟩
    | .blocked _ b _ hSame =>
      .isFalse (fun h => b.notSplit hSame (h.2 b))

/-- Shrinking a cell preserves `SplitsAll`. -/
theorem splitsAllSublist {cell₁ cell₂ : List S} {menu : List A} {ok : S → A → Prop} {see : S → R}
    (sub : ∀ s, s ∈ cell₁ → s ∈ cell₂) (h : SplitsAll cell₂ menu ok see) :
    SplitsAll cell₁ menu ok see := by
  intro b
  let b' : Obstruction cell₂ menu ok :=
    { rows := b.rows
      listed := fun s ms => sub s (b.listed s ms)
      bound := b.bound
      rejects := b.rejects
      occupied := let ⟨s, ms⟩ := b.occupied; ⟨s, sub s ms⟩ }
  exact h b'

/-- **Finite-alphabet capacity iff finite group cover (`finiteOneProbeCapacityIffCover`):**
using only constructive finite search (`findFinVal`, `findOrRefute`, `FiniteResponse.solve`),
an alphabet `Fin k` (`0 < k`) admits a message and legal probe schedule in `probes` iff
`states` can be covered by `k` finite groups `groups : Fin k → List S` whose event-filtered
feasible subcells each satisfy `CellFits`. -/
theorem finiteOneProbeCapacityIffCover [DecidableEq S] [DecidableEq R]
    (states : List S) (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
    (probes : Ev → List P) (k : Nat) (hk : 0 < k)
    [∀ e s, Decidable (H.admits e s)] [∀ e s a, Decidable (H.ok e s a)]
    [∀ e p s, Decidable (H.canProbe e p s)] :
    (∃ (msg : S → Fin k) (pick : Fin k → Ev → P),
      (∀ m e, pick m e ∈ probes e) ∧ SolvableFixedPick states menu H msg pick) ↔
    ∃ groups : Fin k → List S,
      (∀ s, s ∈ states → ∃ m : Fin k, s ∈ groups m) ∧
      ∀ m e, CellFits menu H probes e (eventSubcell menu H e (groups m)) := by
  letI : ∀ s (xs : List S), Decidable (s ∈ xs) := decideMember
  constructor
  · rintro ⟨msg, pick, hInP, hSolv⟩
    have hCell := (coupledCellIff states menu H msg pick).mp hSolv
    let groups : Fin k → List S := fun m => filterList (fun s => decide (msg s = m)) states
    refine ⟨groups, ?_, ?_⟩
    · intro s ms
      exact ⟨msg s, (memFilterListIff _ states s).mpr ⟨ms, decide_eq_true rfl⟩⟩
    · intro m e
      refine ⟨pick m e, hInP m e, ?_, ?_⟩
      · intro s ms
        have hSub := (memEventSubcellIff menu H e (groups m) s).mp ms
        have hGrp := (memFilterListIff _ states s).mp hSub.1
        exact (hCell m e).1 s ((memSurvivingCellIff states menu H msg m e s).mpr
          ⟨hGrp.1, of_decide_eq_true hGrp.2, hSub.2.1, hSub.2.2⟩)
      · refine splitsAllSublist ?_ (hCell m e).2
        intro s ms
        have hSub := (memEventSubcellIff menu H e (groups m) s).mp ms
        have hGrp := (memFilterListIff _ states s).mp hSub.1
        exact (memSurvivingCellIff states menu H msg m e s).mpr
          ⟨hGrp.1, of_decide_eq_true hGrp.2, hSub.2.1, hSub.2.2⟩
  · rintro ⟨groups, hCov, hFits⟩
    let encode : S → Fin k := fun s =>
      match findFinVal (fun m : Fin k => s ∈ groups m) with
      | .inl hit => hit.val
      | .inr _ => ⟨0, hk⟩
    have hEncodeMem : ∀ s, s ∈ states → s ∈ groups (encode s) := by
      intro s ms
      unfold encode
      cases hF : findFinVal (fun m : Fin k => s ∈ groups m) with
      | inl hit => exact hit.property
      | inr miss =>
        obtain ⟨m, hm⟩ := hCov s ms
        exact False.elim (miss.down m hm)
    have hPickWit : ∀ m e,
        {p : P // p ∈ probes e ∧
          (∀ s, s ∈ eventSubcell menu H e (groups m) → H.canProbe e p s) ∧
          SplitsAll (eventSubcell menu H e (groups m)) (menu e) (H.ok e) (H.reply e p)} := by
      intro m e
      letI : ∀ p, Decidable ((∀ s, s ∈ eventSubcell menu H e (groups m) → H.canProbe e p s) ∧
          SplitsAll (eventSubcell menu H e (groups m)) (menu e) (H.ok e) (H.reply e p)) :=
        decideProbeFits menu H e (eventSubcell menu H e (groups m))
      match findOrRefute (fun p =>
          (∀ s, s ∈ eventSubcell menu H e (groups m) → H.canProbe e p s) ∧
          SplitsAll (eventSubcell menu H e (groups m)) (menu e) (H.ok e) (H.reply e p))
          (probes e) with
      | .inl hit => exact ⟨hit.val, hit.property.1, hit.property.2.1, hit.property.2.2⟩
      | .inr miss =>
        exact False.elim (by
          obtain ⟨p, hp, hLeg, hSp⟩ := hFits m e
          exact miss.down p hp ⟨hLeg, hSp⟩)
    let pick : Fin k → Ev → P := fun m e => (hPickWit m e).val
    refine ⟨encode, pick, fun m e => (hPickWit m e).property.1,
      (coupledCellIff states menu H encode pick).mpr fun m e => ?_⟩
    have hSub : ∀ s, s ∈ survivingCell states menu H encode m e →
        s ∈ eventSubcell menu H e (groups m) := by
      intro s ms
      have hm := (memSurvivingCellIff states menu H encode m e s).mp ms
      have hInG : s ∈ groups m := hm.2.1 ▸ hEncodeMem s hm.1
      exact (memEventSubcellIff menu H e (groups m) s).mpr ⟨hInG, hm.2.2.1, hm.2.2.2⟩
    exact ⟨fun s ms => (hPickWit m e).property.2.1 s (hSub s ms),
      splitsAllSublist hSub (hPickWit m e).property.2.2⟩

/-! ## 4. Event Filtering vs `ChoiceScope` (Pairwise Covers on the Filtered Subcell) -/

/-- Inside one message cell `C`, event `e` restricts the surviving states to `C ∧ admits e`.
Passing the filtered subtype directly into `ChoiceScope.shareIff` yields the exact criterion
for a common action on every public subrange of the filtered cell. -/
theorem coupledEventScopeIff (H : HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev) (menu : List A) :
    CanShare (fun (s : {x // C x ∧ H.admits e x}) (a : A) => H.ok e s.val a) menu ↔
      ∀ a, a ∈ menu → ∀ b, b ∈ menu → ∃ c, c ∈ menu ∧
        (∀ s, C s → H.admits e s → H.ok e s a → H.ok e s c) ∧
        (∀ s, C s → H.admits e s → H.ok e s b → H.ok e s c) := by
  refine (shareIff (fun (s : {x // C x ∧ H.admits e x}) (a : A) => H.ok e s.val a) menu).trans ?_
  constructor
  · intro h a ma b mb
    obtain ⟨c, mc, ac, bc⟩ := h a ma b mb
    exact ⟨c, mc, fun s hc ha hoka => ac ⟨s, hc, ha⟩ hoka, fun s hc ha hokb => bc ⟨s, hc, ha⟩ hokb⟩
  · intro h a ma b mb
    obtain ⟨c, mc, ac, bc⟩ := h a ma b mb
    exact ⟨c, mc, fun s hoka => ac s.val s.property.1 s.property.2 hoka,
      fun s hokb => bc s.val s.property.1 s.property.2 hokb⟩

/-- **Event filtering strictly weakens `ChoiceScope.allMenusIff` (`eventLeakStrictlyWeakensNested`):**
on two situations `Bool` with two crossing actions `ok _ s a := (s = a)`, no safe total preorder
exists on the full cell (so `ChoiceScope.allMenusIff` fails), yet when event `e` admits only
situation `e`, one message (`PUnit`) with no probe suffices for every event. -/
theorem eventLeakStrictlyWeakensNested :
    (¬ ∃ p : TotalPreorder Bool, SafeOrder (fun s a : Bool => s = a) p.le) ∧
    SolvableNoProbe [false, true] (fun _ => [false, true])
      (fun e s : Bool => e = s) (fun _ s a : Bool => s = a) (fun _ => PUnit.unit) := by
  constructor
  · rintro ⟨p, hSafe⟩
    exact totalRefutesCrossedRelations (fun s a : Bool => s = a) p.le p.total
      (c := false) (d := true) (a := false) (b := true)
      rfl (fun h => Bool.noConfusion h) rfl (fun h => Bool.noConfusion h) hSafe
  · refine ⟨fun _ _ => PUnit.unit, ?_⟩
    refine (coupledCellIff [false, true] (fun _ => [false, true])
      (noProbeSpec (fun e s : Bool => e = s) (fun _ s a : Bool => s = a))
      (fun _ => PUnit.unit) (fun _ _ => PUnit.unit)).mpr ?_
    intro m e
    refine ⟨fun _ _ => trivial, ?_⟩
    intro b
    cases e with
    | false =>
      obtain ⟨s, ms, bad⟩ := b.rejects false (.head _)
      have hMem := (memSurvivingCellIff [false, true] (fun _ => [false, true])
        (noProbeSpec (fun e s : Bool => e = s) (fun _ s a : Bool => s = a))
        (fun _ => PUnit.unit) m false s).mp (b.listed s ms)
      exact False.elim (bad hMem.2.2.1.symm)
    | true =>
      obtain ⟨s, ms, bad⟩ := b.rejects true (.tail _ (.head _))
      have hMem := (memSurvivingCellIff [false, true] (fun _ => [false, true])
        (noProbeSpec (fun e s : Bool => e = s) (fun _ s a : Bool => s = a))
        (fun _ => PUnit.unit) m true s).mp (b.listed s ms)
      exact False.elim (bad hMem.2.2.1.symm)

/-! ## 5. Single-Step Reduction Interface for Multi-Round Review -/

/-- Package one step of a review obligation against a fixed candidate invariant `K : S → Prop`
as a `HandoffSpec`: action `a` succeeds after challenge `e` iff it honors `e` and lands inside `K`. -/
abbrev reviewStepSpec (admits : Ev → S → Prop) (honors : Ev → S → A → Prop)
    (next : S → A → S) (K : S → Prop)
    (canProbe : Ev → P → S → Prop) (reply : Ev → P → S → R) :
    HandoffSpec S Ev A P R where
  admits := admits
  ok e s a := honors e s a ∧ K (next s a)
  canProbe := canProbe
  reply := reply

/-- One review step against a fixed candidate invariant `K` reduces directly to `coupledCellIff`. -/
theorem singleStepReviewIff (states : List S) (menu : Ev → List A)
    (admits : Ev → S → Prop) (honors : Ev → S → A → Prop)
    (next : S → A → S) (K : S → Prop)
    (canProbe : Ev → P → S → Prop) (reply : Ev → P → S → R)
    (msg : S → M) (pick : M → Ev → P)
    [DecidableEq M] [DecidableEq R]
    [∀ e s, Decidable (admits e s)]
    [∀ e s a, Decidable (honors e s a ∧ K (next s a))] :
    SolvableFixedPick states menu (reviewStepSpec admits honors next K canProbe reply) msg pick ↔
      ∀ m e,
        (∀ s, s ∈ survivingCell states menu (reviewStepSpec admits honors next K canProbe reply)
            msg m e → canProbe e (pick m e) s) ∧
        SplitsAll (survivingCell states menu (reviewStepSpec admits honors next K canProbe reply)
            msg m e) (menu e) (fun s a => honors e s a ∧ K (next s a)) (reply e (pick m e)) :=
  coupledCellIff states menu (reviewStepSpec admits honors next K canProbe reply) msg pick

end FiniteTable

/-! ## 6. Concrete Sharp Witness: The Six Three-Ticket Boards -/

namespace TicketBoards

/-- The six permutations of the three pair-tickets `{01, 02, 12}`:
- even cyclic boards: `b0` (X), `b1` (Y), `b2` (Z)
- odd boards: `b3`, `b4`, `b5`. -/
inductive Board where
  | b0 | b1 | b2 | b3 | b4 | b5
  deriving DecidableEq

/-- The six bijective assignments of the three tickets to persons `0, 1, 2`. -/
inductive Plan where
  | p012 | p021 | p102 | p120 | p201 | p210
  deriving DecidableEq

/-- Person `i` (`Fin 3`) is eligible for ticket `j` (`Fin 3`) on board `b`.
Each ticket excludes exactly one person; the board specifies which person each ticket excludes. -/
def excluded (b : Board) (t : Fin 3) : Fin 3 :=
  match b, t.val with
  | .b0, 0 => ⟨2, by decide⟩
  | .b0, 1 => ⟨1, by decide⟩
  | .b0, _ => ⟨0, by decide⟩
  | .b1, 0 => ⟨0, by decide⟩
  | .b1, 1 => ⟨2, by decide⟩
  | .b1, _ => ⟨1, by decide⟩
  | .b2, 0 => ⟨1, by decide⟩
  | .b2, 1 => ⟨0, by decide⟩
  | .b2, _ => ⟨2, by decide⟩
  | .b3, 0 => ⟨2, by decide⟩
  | .b3, 1 => ⟨0, by decide⟩
  | .b3, _ => ⟨1, by decide⟩
  | .b4, 0 => ⟨1, by decide⟩
  | .b4, 1 => ⟨2, by decide⟩
  | .b4, _ => ⟨0, by decide⟩
  | .b5, 0 => ⟨0, by decide⟩
  | .b5, 1 => ⟨1, by decide⟩
  | .b5, _ => ⟨2, by decide⟩

def eligible (b : Board) (person ticket : Fin 3) : Bool :=
  !(Nat.beq (excluded b ticket).val person.val)

def ticketOf (p : Plan) (i : Fin 3) : Fin 3 :=
  match p, i.val with
  | .p012, 0 => ⟨0, by decide⟩ | .p012, 1 => ⟨1, by decide⟩ | .p012, _ => ⟨2, by decide⟩
  | .p021, 0 => ⟨0, by decide⟩ | .p021, 1 => ⟨2, by decide⟩ | .p021, _ => ⟨1, by decide⟩
  | .p102, 0 => ⟨1, by decide⟩ | .p102, 1 => ⟨0, by decide⟩ | .p102, _ => ⟨2, by decide⟩
  | .p120, 0 => ⟨1, by decide⟩ | .p120, 1 => ⟨2, by decide⟩ | .p120, _ => ⟨0, by decide⟩
  | .p201, 0 => ⟨2, by decide⟩ | .p201, 1 => ⟨0, by decide⟩ | .p201, _ => ⟨1, by decide⟩
  | .p210, 0 => ⟨2, by decide⟩ | .p210, 1 => ⟨1, by decide⟩ | .p210, _ => ⟨0, by decide⟩

/-- Event: either no revocation (`none`) or revoking `(person, ticket)` (`some (i, j)`). -/
abbrev TicketEvent := Option (Fin 3 × Fin 3)

/-- Probe: either no probe (`none`) or asking whether `person` can use `ticket` (`some (i, j)`). -/
abbrev TicketProbe := Option (Fin 3 × Fin 3)

def allBoards : List Board := [.b0, .b1, .b2, .b3, .b4, .b5]
def allPlans : List Plan := [.p012, .p021, .p102, .p120, .p201, .p210]

theorem memAllBoards (b : Board) : b ∈ allBoards := by
  cases b <;> repeat first | exact .head _ | apply List.Mem.tail

theorem memAllPlans (p : Plan) : p ∈ allPlans := by
  cases p <;> repeat first | exact .head _ | apply List.Mem.tail

def ticketAdmits : TicketEvent → Board → Bool
  | none, _ => true
  | some (i, j), b => eligible b i j

def ticketOkBool (e : TicketEvent) (b : Board) (p : Plan) : Bool :=
  let okPerson (i : Fin 3) : Bool :=
    let j := ticketOf p i
    eligible b i j &&
      match e with
      | none => true
      | some (ri, rj) => !(decide (i = ri ∧ j = rj))
  okPerson ⟨0, by decide⟩ && okPerson ⟨1, by decide⟩ && okPerson ⟨2, by decide⟩

def ticketReply : TicketEvent → TicketProbe → Board → Bool
  | _, none, _ => false
  | _, some (i, j), b => eligible b i j

def ticketSpec : HandoffSpec Board TicketEvent Plan TicketProbe Bool where
  admits e b := ticketAdmits e b = true
  ok e b p := ticketOkBool e b p = true
  canProbe _ _ _ := True
  reply := ticketReply

instance (e : TicketEvent) (b : Board) : Decidable (ticketSpec.admits e b) :=
  inferInstanceAs (Decidable (ticketAdmits e b = true))

instance (e : TicketEvent) (b : Board) (p : Plan) : Decidable (ticketSpec.ok e b p) :=
  inferInstanceAs (Decidable (ticketOkBool e b p = true))

/-- Canonical index `0..5` for each board, used for pigeonhole lower bounds. -/
def boardToFin : Board → Fin 6
  | .b0 => ⟨0, by decide⟩
  | .b1 => ⟨1, by decide⟩
  | .b2 => ⟨2, by decide⟩
  | .b3 => ⟨3, by decide⟩
  | .b4 => ⟨4, by decide⟩
  | .b5 => ⟨5, by decide⟩

def finToBoard (i : Fin 6) : Board :=
  match i.val with
  | 0 => .b0
  | 1 => .b1
  | 2 => .b2
  | 3 => .b3
  | 4 => .b4
  | _ => .b5

theorem boardToFin_finToBoard (i : Fin 6) : boardToFin (finToBoard i) = i := by
  rcases i with ⟨n, hn⟩
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n with
          | zero => rfl
          | succ n => cases n with
            | zero => rfl
            | succ n => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 6 n) hn)

/-- Explicit mutually valid splitting revocation for each unordered pair of distinct boards. -/
def splitEvent (b₁ b₂ : Board) : TicketEvent :=
  match b₁, b₂ with
  | .b0, .b1 | .b1, .b0 => some (⟨0, by decide⟩, ⟨1, by decide⟩)
  | .b0, .b2 | .b2, .b0 => some (⟨0, by decide⟩, ⟨0, by decide⟩)
  | .b0, .b3 | .b3, .b0 => some (⟨0, by decide⟩, ⟨0, by decide⟩)
  | .b0, .b4 | .b4, .b0 => some (⟨0, by decide⟩, ⟨0, by decide⟩)
  | .b0, .b5 | .b5, .b0 => some (⟨0, by decide⟩, ⟨1, by decide⟩)
  | .b1, .b2 | .b2, .b1 => some (⟨0, by decide⟩, ⟨2, by decide⟩)
  | .b1, .b3 | .b3, .b1 => some (⟨0, by decide⟩, ⟨2, by decide⟩)
  | .b1, .b4 | .b4, .b1 => some (⟨0, by decide⟩, ⟨1, by decide⟩)
  | .b1, .b5 | .b5, .b1 => some (⟨0, by decide⟩, ⟨1, by decide⟩)
  | .b2, .b3 | .b3, .b2 => some (⟨0, by decide⟩, ⟨0, by decide⟩)
  | .b2, .b4 | .b4, .b2 => some (⟨0, by decide⟩, ⟨0, by decide⟩)
  | .b2, .b5 | .b5, .b2 => some (⟨0, by decide⟩, ⟨2, by decide⟩)
  | .b3, .b4 | .b4, .b3 => some (⟨0, by decide⟩, ⟨0, by decide⟩)
  | .b3, .b5 | .b5, .b3 => some (⟨0, by decide⟩, ⟨2, by decide⟩)
  | .b4, .b5 | .b5, .b4 => some (⟨0, by decide⟩, ⟨1, by decide⟩)
  | _, _ => none

/-- Check that every surviving board has at least one working plan after any valid revocation. -/
theorem ticketAlwaysFeasible (e : TicketEvent) (b : Board) (hAdm : ticketSpec.admits e b) :
    FeasibleOn (fun _ => allPlans) ticketSpec e b := by
  have hAny : allPlans.any (fun p => ticketOkBool e b p) = true := by
    cases e with
    | none => cases b <;> rfl
    | some ij =>
      rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      cases i with
      | zero => cases j with
        | zero => cases b <;> first | rfl | exact False.elim (Bool.noConfusion hAdm)
        | succ j => cases j with
          | zero => cases b <;> first | rfl | exact False.elim (Bool.noConfusion hAdm)
          | succ j => cases j with
            | zero => cases b <;> first | rfl | exact False.elim (Bool.noConfusion hAdm)
            | succ j => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 j) hj)
      | succ i => cases i with
        | zero => cases j with
          | zero => cases b <;> first | rfl | exact False.elim (Bool.noConfusion hAdm)
          | succ j => cases j with
            | zero => cases b <;> first | rfl | exact False.elim (Bool.noConfusion hAdm)
            | succ j => cases j with
              | zero => cases b <;> first | rfl | exact False.elim (Bool.noConfusion hAdm)
              | succ j => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 j) hj)
        | succ i => cases i with
          | zero => cases j with
            | zero => cases b <;> first | rfl | exact False.elim (Bool.noConfusion hAdm)
            | succ j => cases j with
              | zero => cases b <;> first | rfl | exact False.elim (Bool.noConfusion hAdm)
              | succ j => cases j with
                | zero => cases b <;> first | rfl | exact False.elim (Bool.noConfusion hAdm)
                | succ j => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 j) hj)
          | succ i => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 i) hi)
  cases hFind : findOrRefute (fun p => ticketSpec.ok e b p) allPlans with
  | inl hit => exact ⟨hit.val, hit.property⟩
  | inr miss =>
    have hAllFalse : ∀ xs : List Plan, (∀ p, p ∈ xs → ¬ ticketSpec.ok e b p) →
        xs.any (fun p => ticketOkBool e b p) = false := by
      intro xs hNo
      induction xs with
      | nil => rfl
      | cons p ps ih =>
        show (ticketOkBool e b p || ps.any (fun q => ticketOkBool e b q)) = false
        cases hp : ticketOkBool e b p with
        | true => exact False.elim (hNo p (.head _) hp)
        | false => exact ih (fun q mq => hNo q (.tail _ mq))
    exact False.elim (Bool.noConfusion (hAny.symm.trans (hAllFalse allPlans miss.down)))

/-- Every pair of distinct boards admits a mutually valid revocation after which no common
plan survives. -/
theorem everyPairSplitsUnderRevocation :
    ∀ b₁ b₂ : Board, b₁ ≠ b₂ →
      ∃ e : TicketEvent, ticketSpec.admits e b₁ ∧ ticketSpec.admits e b₂ ∧
        FeasibleOn (fun _ => allPlans) ticketSpec e b₁ ∧
        FeasibleOn (fun _ => allPlans) ticketSpec e b₂ ∧
        ∀ p, ¬ (ticketSpec.ok e b₁ p ∧ ticketSpec.ok e b₂ p) := by
  intro b₁ b₂ hne
  refine ⟨splitEvent b₁ b₂, ?_, ?_, ?_, ?_, ?_⟩
  · cases b₁ <;> cases b₂ <;> first | exact False.elim (hne rfl) | rfl
  · cases b₁ <;> cases b₂ <;> first | exact False.elim (hne rfl) | rfl
  · exact ticketAlwaysFeasible _ _ (by cases b₁ <;> cases b₂ <;> first | exact False.elim (hne rfl) | rfl)
  · exact ticketAlwaysFeasible _ _ (by cases b₁ <;> cases b₂ <;> first | exact False.elim (hne rfl) | rfl)
  · intro p ⟨h1, h2⟩
    cases b₁ <;> cases b₂
    all_goals first
      | exact False.elim (hne rfl)
      | (cases p <;> first | exact Bool.noConfusion h1 | exact Bool.noConfusion h2)

private def isEvenBoard : Board → Bool
  | .b0 | .b1 | .b2 => true
  | .b3 | .b4 | .b5 => false

/-- No single plan serves an even board (`b0, b1, b2`) and an odd board (`b3, b4, b5`) together
under `ev = none`, nor all three boards of either parity class. -/
private theorem noCrossParityPlan {b₁ b₂ : Board} {p : Plan}
    (h1 : ticketSpec.ok none b₁ p) (h2 : ticketSpec.ok none b₂ p) :
    isEvenBoard b₁ = isEvenBoard b₂ := by
  cases b₁ <;> cases b₂ <;> cases p
  all_goals first
    | exact False.elim (Bool.noConfusion h1)
    | exact False.elim (Bool.noConfusion h2)
    | rfl

private theorem noAllThreeEven {p : Plan} :
    ¬ (ticketSpec.ok none .b0 p ∧ ticketSpec.ok none .b1 p ∧ ticketSpec.ok none .b2 p) := by
  rintro ⟨h0, h1, h2⟩
  cases p <;> first | exact Bool.noConfusion h0 | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

private theorem noAllThreeOdd {p : Plan} :
    ¬ (ticketSpec.ok none .b3 p ∧ ticketSpec.ok none .b4 p ∧ ticketSpec.ok none .b5 p) := by
  rintro ⟨h3, h4, h5⟩
  cases p <;> first | exact Bool.noConfusion h3 | exact Bool.noConfusion h4 | exact Bool.noConfusion h5

/-- Even with no revocation (`ev = none`), three messages (`Fin 3`) cannot serve all six boards. -/
theorem ticketsNoRevokeNeedsFour :
    ¬ ∃ (msg : Board → Fin 3) (act : Fin 3 → Plan),
      ∀ b : Board, ticketSpec.ok none b (act (msg b)) := by
  rintro ⟨msg, act, hOk⟩
  have hDisj : ∀ (e : Board) (o : Board),
      isEvenBoard e = true → isEvenBoard o = false → msg e ≠ msg o := by
    intro e o he ho hEq
    have hSame := noCrossParityPlan (hOk e) (hEq ▸ hOk o)
    exact Bool.noConfusion (he.symm.trans (hSame.trans ho))
  have hNotAllEven : ¬ (msg .b0 = msg .b1 ∧ msg .b1 = msg .b2) := by
    rintro ⟨h01, h12⟩
    exact noAllThreeEven ⟨hOk .b0, h01 ▸ hOk .b1, (h01.trans h12) ▸ hOk .b2⟩
  have hNotAllOdd : ¬ (msg .b3 = msg .b4 ∧ msg .b4 = msg .b5) := by
    rintro ⟨h34, h45⟩
    exact noAllThreeOdd ⟨hOk .b3, h34 ▸ hOk .b4, (h34.trans h45) ▸ hOk .b5⟩
  -- Enumerate values of msg on b0..b5 in Fin 3: each is 0, 1, or 2
  have fin3Cases : ∀ x : Fin 3, x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by
    rintro ⟨v, hv⟩
    cases v with
    | zero => exact .inl rfl
    | succ v => cases v with
      | zero => exact .inr (.inl rfl)
      | succ v => cases v with
        | zero => exact .inr (.inr rfl)
        | succ v => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 v) hv)
  have neVal : ∀ {a b : Board}, msg a ≠ msg b → (msg a).val ≠ (msg b).val :=
    fun h hv => h (Fin.ext hv)
  have eqOfVal : ∀ {a b : Board}, (msg a).val = (msg b).val → msg a = msg b :=
    fun hv => Fin.ext hv
  rcases fin3Cases (msg .b0) with h0 | h0 | h0 <;>
  rcases fin3Cases (msg .b1) with h1 | h1 | h1 <;>
  rcases fin3Cases (msg .b2) with h2 | h2 | h2 <;>
  rcases fin3Cases (msg .b3) with h3 | h3 | h3 <;>
  rcases fin3Cases (msg .b4) with h4 | h4 | h4 <;>
  rcases fin3Cases (msg .b5) with h5 | h5 | h5
  all_goals first
    | exact hNotAllEven ⟨eqOfVal (h0.trans h1.symm), eqOfVal (h1.trans h2.symm)⟩
    | exact hNotAllOdd ⟨eqOfVal (h3.trans h4.symm), eqOfVal (h4.trans h5.symm)⟩
    | exact neVal (hDisj .b0 .b3 rfl rfl) (h0.trans h3.symm)
    | exact neVal (hDisj .b0 .b4 rfl rfl) (h0.trans h4.symm)
    | exact neVal (hDisj .b0 .b5 rfl rfl) (h0.trans h5.symm)
    | exact neVal (hDisj .b1 .b3 rfl rfl) (h1.trans h3.symm)
    | exact neVal (hDisj .b1 .b4 rfl rfl) (h1.trans h4.symm)
    | exact neVal (hDisj .b1 .b5 rfl rfl) (h1.trans h5.symm)
    | exact neVal (hDisj .b2 .b3 rfl rfl) (h2.trans h3.symm)
    | exact neVal (hDisj .b2 .b4 rfl rfl) (h2.trans h4.symm)
    | exact neVal (hDisj .b2 .b5 rfl rfl) (h2.trans h5.symm)

/-- Helper: verify a `SplitsAll` cell by checking a concrete plan for each `(msg, reply)` value. -/
private theorem splitsAllOfWitness {cell : List Board} {e : TicketEvent} {see : Board → Bool}
    (planOf : Bool → Plan)
    (hGood : ∀ b, b ∈ cell → ticketSpec.ok e b (planOf (see b))) :
    SplitsAll cell allPlans (ticketSpec.ok e) see := by
  intro obs
  apply obs.mustSplit
  rintro r ⟨b, mb, rfl⟩
  refine ⟨planOf (see b), memAllPlans _, ?_⟩
  intro t mt hEq
  rw [← hEq]
  exact hGood t mt

/-- Helper: verify a `SplitsAll` cell with a constant plan (no probe needed). -/
private theorem splitsAllConst {cell : List Board} {e : TicketEvent} {see : Board → PUnit}
    (p : Plan) (hGood : ∀ b, b ∈ cell → ticketSpec.ok e b p) :
    SplitsAll cell allPlans (ticketSpec.ok e) see := by
  intro obs
  obtain ⟨b, mb, bad⟩ := obs.rejects p (memAllPlans p)
  exact False.elim (bad (hGood b (obs.listed b mb)))

/-- Helper: find a working plan for `(e, b)` directly from `allPlans`. -/
def pickPlanFor (e : TicketEvent) (b : Board) : Plan :=
  match findOrRefute (fun p => ticketSpec.ok e b p) allPlans with
  | .inl hit => hit.val
  | .inr _ => .p012

theorem pickPlanFor_ok (e : TicketEvent) (b : Board) (hAdm : ticketSpec.admits e b) :
    ticketSpec.ok e b (pickPlanFor e b) := by
  unfold pickPlanFor
  cases h : findOrRefute (fun p => ticketSpec.ok e b p) allPlans with
  | inl hit => exact hit.property.2
  | inr miss =>
    obtain ⟨p, mp, hp⟩ := ticketAlwaysFeasible e b hAdm
    exact False.elim (miss.down p mp hp)

private theorem finNeOfBeqFalse {n : Nat} {a b : Fin n}
    (hf : Nat.beq a.val b.val = false) (h : a = b) : False := by
  have hSelf : ∀ k : Nat, Nat.beq k k = true := by
    intro k
    induction k with
    | zero => rfl
    | succ _ ih => exact ih
  have hT : Nat.beq a.val b.val = true := by rw [h]; exact hSelf b.val
  exact Bool.noConfusion (hT.symm.trans hf)

private def indexIn : List Board → Board → Nat
  | [], _ => 0
  | x :: xs, b => if x = b then 0 else (indexIn xs b) + 1

/-- Regime 0 (event first): four messages (`Fin 4`) suffice for every event. -/
theorem ticketsRegime0Four :
    SolvableEventFirst allBoards (fun _ => allPlans) ticketSpec.admits ticketSpec.ok (Fin 4) := by
  intro e
  cases e with
  | none =>
    let msg : Board → Fin 4
      | .b0 | .b1 => ⟨0, by decide⟩
      | .b2 => ⟨1, by decide⟩
      | .b3 | .b4 => ⟨2, by decide⟩
      | .b5 => ⟨3, by decide⟩
    let planOf : Fin 4 → Plan := fun c =>
      match c.val with
      | 0 => .p102
      | 1 => .p021
      | 2 => .p012
      | _ => .p120
    have hSplit : SplitsAll (eventSubcell (fun _ => allPlans) (noProbeSpec ticketSpec.admits ticketSpec.ok) none allBoards)
        allPlans (ticketSpec.ok none) msg := by
      intro obs
      apply obs.mustSplit
      rintro m ⟨b, mb, rfl⟩
      refine ⟨planOf (msg b), memAllPlans _, ?_⟩
      intro t _ hEq
      cases b <;> cases t <;> first | rfl | exact False.elim (finNeOfBeqFalse rfl hEq)
    exact ⟨msg, (repairIff _ _ _ _).mpr hSplit⟩
  | some ij =>
    -- Every valid revocation admits exactly 4 boards; number the surviving boards 0..3.
    let surv := filterList (fun b => ticketAdmits (some ij) b) allBoards
    have hLen : surv.length = 4 := by
      rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      cases i with
      | zero => cases j with
        | zero => rfl
        | succ j => cases j with
          | zero => rfl
          | succ j => cases j with
            | zero => rfl
            | succ j => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 j) hj)
      | succ i => cases i with
        | zero => cases j with
          | zero => rfl
          | succ j => cases j with
            | zero => rfl
            | succ j => cases j with
              | zero => rfl
              | succ j => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 j) hj)
        | succ i => cases i with
          | zero => cases j with
            | zero => rfl
            | succ j => cases j with
              | zero => rfl
              | succ j => cases j with
                | zero => rfl
                | succ j => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 j) hj)
          | succ i => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 i) hi)
    have hLt : ∀ xs : List Board, ∀ b, b ∈ xs → indexIn xs b < xs.length := by
      intro xs b mb
      induction xs with
      | nil => cases mb
      | cons x xs ih =>
        unfold indexIn
        by_cases heq : x = b
        · rw [if_pos heq]; exact Nat.succ_pos _
        · rw [if_neg heq]
          cases mb with
          | head => exact False.elim (heq rfl)
          | tail _ m => exact Nat.succ_lt_succ (ih m)
    have hInj : ∀ xs : List Board, ∀ b₁ b₂, b₁ ∈ xs → b₂ ∈ xs → indexIn xs b₁ = indexIn xs b₂ → b₁ = b₂ := by
      intro xs
      induction xs with
      | nil => intro _ _ h; cases h
      | cons x xs ih =>
        intro b₁ b₂ m₁ m₂ hEq
        unfold indexIn at hEq
        by_cases h1 : x = b₁ <;> by_cases h2 : x = b₂
        · exact h1.symm.trans h2
        · rw [if_pos h1, if_neg h2] at hEq; exact False.elim (Nat.noConfusion hEq)
        · rw [if_neg h1, if_pos h2] at hEq; exact False.elim (Nat.noConfusion hEq)
        · rw [if_neg h1, if_neg h2] at hEq
          have m₁' : b₁ ∈ xs := by cases m₁ with | head => exact False.elim (h1 rfl) | tail _ m => exact m
          have m₂' : b₂ ∈ xs := by cases m₂ with | head => exact False.elim (h2 rfl) | tail _ m => exact m
          exact ih b₁ b₂ m₁' m₂' (Nat.succ.inj hEq)
    let msg : Board → Fin 4 := fun b =>
      if h : indexIn surv b < 4 then ⟨indexIn surv b, h⟩ else ⟨0, by decide⟩
    have hSplit : SplitsAll (eventSubcell (fun _ => allPlans) (noProbeSpec ticketSpec.admits ticketSpec.ok) (some ij) allBoards)
        allPlans (ticketSpec.ok (some ij)) msg := by
      intro obs
      apply obs.mustSplit
      rintro m ⟨b, mb, rfl⟩
      have hbSub := (memEventSubcellIff (fun _ => allPlans) (noProbeSpec ticketSpec.admits ticketSpec.ok) (some ij) allBoards b).mp mb
      have hbSurv : b ∈ surv := (memFilterListIff _ allBoards b).mpr ⟨hbSub.1, hbSub.2.1⟩
      have hbLt : indexIn surv b < 4 := hLen ▸ hLt surv b hbSurv
      refine ⟨pickPlanFor (some ij) b, memAllPlans _, ?_⟩
      intro t mt hEq
      have htSub := (memEventSubcellIff (fun _ => allPlans) (noProbeSpec ticketSpec.admits ticketSpec.ok) (some ij) allBoards t).mp mt
      have htSurv : t ∈ surv := (memFilterListIff _ allBoards t).mpr ⟨htSub.1, htSub.2.1⟩
      have htLt : indexIn surv t < 4 := hLen ▸ hLt surv t htSurv
      have hIdx : indexIn surv t = indexIn surv b := by
        have hVal := congrArg Fin.val hEq
        dsimp only [msg] at hVal
        rw [dif_pos htLt, dif_pos hbLt] at hVal
        exact hVal
      have htb : t = b := hInj surv t b htSurv hbSurv hIdx
      rw [htb]
      exact pickPlanFor_ok (some ij) b hbSub.2.1
    exact ⟨msg, (repairIff _ _ _ _).mpr hSplit⟩

/-- Regime 1 (message first, no probe): five messages (`Fin 5`) never suffice, while six (`Fin 6`) do. -/
theorem ticketsRegime1Six :
    (¬ ∃ msg : Board → Fin 5, SolvableNoProbe allBoards (fun _ => allPlans)
        ticketSpec.admits ticketSpec.ok msg) ∧
    (∃ msg : Board → Fin 6, SolvableNoProbe allBoards (fun _ => allPlans)
        ticketSpec.admits ticketSpec.ok msg) := by
  constructor
  · rintro ⟨msg, pick, hSolv⟩
    obtain ⟨i, j, hne, hCol⟩ := pigeonholeFin (fun k : Fin 6 => msg (finToBoard k)) (by decide)
    have hbNe : finToBoard i ≠ finToBoard j := fun h =>
      hne ((boardToFin_finToBoard i).symm.trans ((congrArg boardToFin h).trans (boardToFin_finToBoard j)))
    obtain ⟨e, hA1, hA2, hF1, hF2, hNoCommon⟩ := everyPairSplitsUnderRevocation _ _ hbNe
    have hCell := ((coupledCellIff allBoards (fun _ => allPlans)
      (noProbeSpec ticketSpec.admits ticketSpec.ok) msg pick).mp hSolv (msg (finToBoard i)) e).2
    have hm1 : finToBoard i ∈ survivingCell allBoards (fun _ => allPlans)
        (noProbeSpec ticketSpec.admits ticketSpec.ok) msg (msg (finToBoard i)) e :=
      (memSurvivingCellIff _ _ _ _ _ _ _).mpr ⟨memAllBoards _, rfl, hA1, hF1⟩
    have hm2 : finToBoard j ∈ survivingCell allBoards (fun _ => allPlans)
        (noProbeSpec ticketSpec.admits ticketSpec.ok) msg (msg (finToBoard i)) e :=
      (memSurvivingCellIff _ _ _ _ _ _ _).mpr ⟨memAllBoards _, hCol.symm, hA2, hF2⟩
    let obs : Obstruction (survivingCell allBoards (fun _ => allPlans)
        (noProbeSpec ticketSpec.admits ticketSpec.ok) msg (msg (finToBoard i)) e)
        allPlans (ticketSpec.ok e) :=
      { rows := [finToBoard i, finToBoard j]
        listed := fun b mb => by
          cases mb with
          | head => exact hm1
          | tail _ m => cases m with | head => exact hm2 | tail _ h => cases h
        bound := Nat.le_add_right 2 4
        rejects := fun p _ =>
          if h1 : ticketSpec.ok e (finToBoard i) p then
            ⟨finToBoard j, .tail _ (.head _), fun h2 => hNoCommon p ⟨h1, h2⟩⟩
          else
            ⟨finToBoard i, .head _, h1⟩
        occupied := ⟨finToBoard i, hm1⟩ }
    obtain ⟨_, _, _, _, hApart⟩ := hCell obs
    exact hApart rfl
  · refine ⟨boardToFin, fun _ _ => PUnit.unit,
      (coupledCellIff allBoards (fun _ => allPlans)
        (noProbeSpec ticketSpec.admits ticketSpec.ok) boardToFin (fun _ _ => PUnit.unit)).mpr ?_⟩
    intro m e
    refine ⟨fun _ _ => trivial, ?_⟩
    intro obs
    obtain ⟨b, mb, bad⟩ := obs.rejects (pickPlanFor e (finToBoard m)) (memAllPlans _)
    have hMem := (memSurvivingCellIff allBoards (fun _ => allPlans)
      (noProbeSpec ticketSpec.admits ticketSpec.ok) boardToFin m e b).mp (obs.listed b mb)
    have hEq : b = finToBoard m := by
      have hBack : finToBoard (boardToFin b) = b := by cases b <;> rfl
      rw [← hMem.2.1, hBack]
    rw [hEq] at bad hMem
    exact False.elim (bad (pickPlanFor_ok e (finToBoard m) hMem.2.2.1))

/-- On-demand probing (no probe on `ev = none`, 1 binary probe allowed after revocation):
four messages (`Fin 4`) suffice. -/
theorem ticketsAfterRevokeFour :
    ∃ (msg : Board → Fin 4) (pick : Fin 4 → TicketEvent → TicketProbe),
      (∀ m, pick m none = none) ∧
      SolvableFixedPick allBoards (fun _ => allPlans) ticketSpec msg pick := by
  let msg : Board → Fin 4
    | .b0 | .b1 => ⟨0, by decide⟩
    | .b2 => ⟨1, by decide⟩
    | .b3 | .b4 => ⟨2, by decide⟩
    | .b5 => ⟨3, by decide⟩
  let pick : Fin 4 → TicketEvent → TicketProbe := fun m e =>
    match e, m.val with
    | none, _ => none
    | some _, 0 => some (⟨0, by decide⟩, ⟨0, by decide⟩)
    | some _, 2 => some (⟨1, by decide⟩, ⟨0, by decide⟩)
    | some _, _ => none
  refine ⟨msg, pick, fun _ => rfl,
    (coupledCellIff allBoards (fun _ => allPlans) ticketSpec msg pick).mpr ?_⟩
  intro m e
  refine ⟨fun _ _ => trivial, ?_⟩
  cases e with
  | none =>
    rcases m with ⟨v, hv⟩
    cases v with
    | zero =>
      intro obs
      obtain ⟨b, mb, bad⟩ := obs.rejects .p102 (memAllPlans _)
      have hMem := (memSurvivingCellIff allBoards (fun _ => allPlans) ticketSpec msg ⟨0, hv⟩ none b).mp (obs.listed b mb)
      cases b <;> first | exact False.elim (bad rfl) | exact False.elim (finNeOfBeqFalse rfl hMem.2.1)
    | succ v => cases v with
      | zero =>
        intro obs
        obtain ⟨b, mb, bad⟩ := obs.rejects .p021 (memAllPlans _)
        have hMem := (memSurvivingCellIff allBoards (fun _ => allPlans) ticketSpec msg ⟨1, hv⟩ none b).mp (obs.listed b mb)
        cases b <;> first | exact False.elim (bad rfl) | exact False.elim (finNeOfBeqFalse rfl hMem.2.1)
      | succ v => cases v with
        | zero =>
          intro obs
          obtain ⟨b, mb, bad⟩ := obs.rejects .p012 (memAllPlans _)
          have hMem := (memSurvivingCellIff allBoards (fun _ => allPlans) ticketSpec msg ⟨2, hv⟩ none b).mp (obs.listed b mb)
          cases b <;> first | exact False.elim (bad rfl) | exact False.elim (finNeOfBeqFalse rfl hMem.2.1)
        | succ v => cases v with
          | zero =>
            intro obs
            obtain ⟨b, mb, bad⟩ := obs.rejects .p120 (memAllPlans _)
            have hMem := (memSurvivingCellIff allBoards (fun _ => allPlans) ticketSpec msg ⟨3, hv⟩ none b).mp (obs.listed b mb)
            cases b <;> first | exact False.elim (bad rfl) | exact False.elim (finNeOfBeqFalse rfl hMem.2.1)
          | succ v => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 v) hv)
  | some ij =>
    rcases m with ⟨v, hv⟩
    cases v with
    | zero =>
      -- Cell 0 has at most {b0, b1}, separated by probe (0, 0): eligible b0 0 0 = true, eligible b1 0 0 = false
      refine splitsAllOfWitness (fun r => if r then pickPlanFor (some ij) .b0 else pickPlanFor (some ij) .b1) ?_
      intro b mb
      have hMem := (memSurvivingCellIff allBoards (fun _ => allPlans) ticketSpec msg ⟨0, hv⟩ (some ij) b).mp mb
      cases b with
      | b0 =>
        have hRep : ticketSpec.reply (some ij) (pick ⟨0, hv⟩ (some ij)) .b0 = true := rfl
        rw [hRep]
        exact pickPlanFor_ok (some ij) .b0 hMem.2.2.1
      | b1 =>
        have hRep : ticketSpec.reply (some ij) (pick ⟨0, hv⟩ (some ij)) .b1 = false := rfl
        rw [hRep]
        exact pickPlanFor_ok (some ij) .b1 hMem.2.2.1
      | b2 | b3 | b4 | b5 => exact False.elim (finNeOfBeqFalse rfl hMem.2.1)
    | succ v => cases v with
      | zero =>
        -- Cell 1 has only {b2}
        refine splitsAllOfWitness (fun _ => pickPlanFor (some ij) .b2) ?_
        intro b mb
        have hMem := (memSurvivingCellIff allBoards (fun _ => allPlans) ticketSpec msg ⟨1, hv⟩ (some ij) b).mp mb
        cases b with
        | b2 => exact pickPlanFor_ok (some ij) .b2 hMem.2.2.1
        | b0 | b1 | b3 | b4 | b5 => exact False.elim (finNeOfBeqFalse rfl hMem.2.1)
      | succ v => cases v with
        | zero =>
          -- Cell 2 has at most {b3, b4}, separated by probe (1, 0): eligible b3 1 0 = true, eligible b4 1 0 = false
          refine splitsAllOfWitness (fun r => if r then pickPlanFor (some ij) .b3 else pickPlanFor (some ij) .b4) ?_
          intro b mb
          have hMem := (memSurvivingCellIff allBoards (fun _ => allPlans) ticketSpec msg ⟨2, hv⟩ (some ij) b).mp mb
          cases b with
          | b3 =>
            have hRep : ticketSpec.reply (some ij) (pick ⟨2, hv⟩ (some ij)) .b3 = true := rfl
            rw [hRep]
            exact pickPlanFor_ok (some ij) .b3 hMem.2.2.1
          | b4 =>
            have hRep : ticketSpec.reply (some ij) (pick ⟨2, hv⟩ (some ij)) .b4 = false := rfl
            rw [hRep]
            exact pickPlanFor_ok (some ij) .b4 hMem.2.2.1
          | b0 | b1 | b2 | b5 => exact False.elim (finNeOfBeqFalse rfl hMem.2.1)
        | succ v => cases v with
          | zero =>
            -- Cell 3 has only {b5}
            refine splitsAllOfWitness (fun _ => pickPlanFor (some ij) .b5) ?_
            intro b mb
            have hMem := (memSurvivingCellIff allBoards (fun _ => allPlans) ticketSpec msg ⟨3, hv⟩ (some ij) b).mp mb
            cases b with
            | b5 => exact pickPlanFor_ok (some ij) .b5 hMem.2.2.1
            | b0 | b1 | b2 | b3 | b4 => exact False.elim (finNeOfBeqFalse rfl hMem.2.1)
          | succ v => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 v) hv)

/-- Regime 2 (1 binary probe allowed always): two messages (`Bool`, board parity) suffice,
and one message (`PUnit`) never suffices. -/
theorem ticketsOneProbeTwo :
    (¬ ∃ msg : Board → PUnit, SolvableWithOneProbe allBoards (fun _ => allPlans) ticketSpec msg) ∧
    (∃ msg : Board → Bool, SolvableWithOneProbe allBoards (fun _ => allPlans) ticketSpec msg) := by
  constructor
  · rintro ⟨msg, pick, hSolv⟩
    obtain ⟨_, act, hCorr⟩ := hSolv
    let code : Board → Fin 3 := fun b =>
      if ticketSpec.reply none (pick PUnit.unit none) b then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let planOf : Fin 3 → Plan := fun c =>
      match act PUnit.unit none (Nat.beq c.val 1) with
      | some p => p
      | none => .p012
    apply ticketsNoRevokeNeedsFour
    refine ⟨code, planOf, fun b => ?_⟩
    have hMem : b ∈ survivingCell allBoards (fun _ => allPlans) ticketSpec msg PUnit.unit none :=
      (memSurvivingCellIff _ _ _ _ _ _ _).mpr ⟨memAllBoards b, rfl, rfl, ticketAlwaysFeasible none b rfl⟩
    have hC := hCorr PUnit.unit none (ticketSpec.reply none (pick PUnit.unit none) b)
    cases hr : ticketSpec.reply none (pick PUnit.unit none) b with
    | false =>
      rw [hr] at hC
      cases ha : act PUnit.unit none false with
      | none => rw [ha] at hC; exact False.elim (hC ⟨b, hMem, hr⟩)
      | some p =>
        rw [ha] at hC
        have hCode : Nat.beq (code b).val 1 = false := by dsimp only [code]; rw [hr]; rfl
        change ticketSpec.ok none b (match act PUnit.unit none (Nat.beq (code b).val 1) with | some q => q | none => .p012)
        rw [hCode, ha]
        exact hC.2.2 b hMem hr
    | true =>
      rw [hr] at hC
      cases ha : act PUnit.unit none true with
      | none => rw [ha] at hC; exact False.elim (hC ⟨b, hMem, hr⟩)
      | some p =>
        rw [ha] at hC
        have hCode : Nat.beq (code b).val 1 = true := by dsimp only [code]; rw [hr]; rfl
        change ticketSpec.ok none b (match act PUnit.unit none (Nat.beq (code b).val 1) with | some q => q | none => .p012)
        rw [hCode, ha]
        exact hC.2.2 b hMem hr
  · -- 2-message parity code: false = {b0, b1, b2}, true = {b3, b4, b5}
    let msg : Board → Bool
      | .b0 | .b1 | .b2 => false
      | .b3 | .b4 | .b5 => true
    -- Probe (0, 0) works on almost every event; only when the two surviving boards share
    -- eligible _ 0 0 = true do we switch to probe (0, 1).
    let pick : Bool → TicketEvent → TicketProbe := fun m e =>
      match e with
      | none => some (⟨0, by decide⟩, ⟨0, by decide⟩)
      | some (i, j) =>
        match m, i.val, j.val with
        | false, 0, 0 => some (⟨0, by decide⟩, ⟨1, by decide⟩)
        | false, 1, 2 => some (⟨0, by decide⟩, ⟨1, by decide⟩)
        | false, 2, 1 => some (⟨0, by decide⟩, ⟨1, by decide⟩)
        | true, 0, 0 => some (⟨0, by decide⟩, ⟨1, by decide⟩)
        | true, 1, 1 => some (⟨0, by decide⟩, ⟨1, by decide⟩)
        | true, 2, 2 => some (⟨0, by decide⟩, ⟨1, by decide⟩)
        | _, _, _ => some (⟨0, by decide⟩, ⟨0, by decide⟩)
    refine ⟨msg, pick, (coupledCellIff allBoards (fun _ => allPlans) ticketSpec msg pick).mpr ?_⟩
    intro m e
    refine ⟨fun _ _ => trivial, ?_⟩
    -- Directly verify via `FiniteResponse.solve` that every `(m, e)` cell is solved by `pick m e`.
    have hSolved : (match Dao.Core.Kernel.FiniteResponse.solve
        (survivingCell allBoards (fun _ => allPlans) ticketSpec msg m e)
        allPlans (ticketSpec.ok e) (ticketSpec.reply e (pick m e)) with
      | .rule _ _ => true
      | .blocked _ _ _ _ => false) = true := by
      cases m <;> cases e with
      | none => rfl
      | some ij =>
        rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        cases i with
        | zero => cases j with
          | zero => rfl
          | succ j => cases j with
            | zero => rfl
            | succ j => cases j with
              | zero => rfl
              | succ j => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 j) hj)
        | succ i => cases i with
          | zero => cases j with
            | zero => rfl
            | succ j => cases j with
              | zero => rfl
              | succ j => cases j with
                | zero => rfl
                | succ j => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 j) hj)
          | succ i => cases i with
            | zero => cases j with
              | zero => rfl
              | succ j => cases j with
                | zero => rfl
                | succ j => cases j with
                  | zero => rfl
                  | succ j => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 j) hj)
            | succ i => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 i) hi)
    cases hS : Dao.Core.Kernel.FiniteResponse.solve
        (survivingCell allBoards (fun _ => allPlans) ticketSpec msg m e)
        allPlans (ticketSpec.ok e) (ticketSpec.reply e (pick m e)) with
    | rule f hCorr =>
      exact (repairIff _ _ _ _).mp ⟨f, hCorr⟩
    | blocked _ _ _ _ =>
      rw [hS] at hSolved
      exact False.elim (Bool.noConfusion hSolved)

/-- **Combined four-regime summary (`ticketsFourSixFourTwo`):**
1. Event first (Regime 0): 4 messages suffice, 3 fail;
2. Message first, no probe (Regime 1): 6 messages suffice, 5 fail;
3. Message first, 1 binary probe only after revocation: 4 messages suffice;
4. Message first, 1 binary probe always: 2 messages suffice, 1 fails. -/
theorem ticketsFourSixFourTwo :
    (SolvableEventFirst allBoards (fun _ => allPlans) ticketSpec.admits ticketSpec.ok (Fin 4) ∧
      ¬ ∃ (msg : Board → Fin 3) (act : Fin 3 → Plan),
        ∀ b : Board, ticketSpec.ok none b (act (msg b))) ∧
    ((¬ ∃ msg : Board → Fin 5, SolvableNoProbe allBoards (fun _ => allPlans)
        ticketSpec.admits ticketSpec.ok msg) ∧
      (∃ msg : Board → Fin 6, SolvableNoProbe allBoards (fun _ => allPlans)
        ticketSpec.admits ticketSpec.ok msg)) ∧
    (∃ (msg : Board → Fin 4) (pick : Fin 4 → TicketEvent → TicketProbe),
      (∀ m, pick m none = none) ∧
      SolvableFixedPick allBoards (fun _ => allPlans) ticketSpec msg pick) ∧
    ((¬ ∃ msg : Board → PUnit, SolvableWithOneProbe allBoards (fun _ => allPlans) ticketSpec msg) ∧
      (∃ msg : Board → Bool, SolvableWithOneProbe allBoards (fun _ => allPlans) ticketSpec msg)) :=
  ⟨⟨ticketsRegime0Four, ticketsNoRevokeNeedsFour⟩,
   ticketsRegime1Six,
   ticketsAfterRevokeFour,
   ticketsOneProbeTwo⟩

end TicketBoards

end Dao.Core.Structure.HandoffQuery
