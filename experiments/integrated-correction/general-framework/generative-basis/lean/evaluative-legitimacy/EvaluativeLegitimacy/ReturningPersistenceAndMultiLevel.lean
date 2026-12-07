import Becoming.Kernel.Modal
import Becoming.Centers
import Becoming.LevelCoupling

/-!
# Returning-Loop Persistence & Multi-Step Multi-Condition Level Carrying (`EvaluativeLegitimacy.ReturningPersistenceAndMultiLevel`)

Closes the first two open formal clauses of `08-METHOD.md` Item 3 in the pure `0`-axiom (`[]`),
`Init`-only `L1` lane (`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0`
warnings):

1. **Returning-Loop Persistence Along Unbounded Runs (`08-METHOD.md` Item 3a):**
   - Bridges `Becoming.Flow.ReachReturns` (`Becoming.Centers`) directly to
     `Becoming.Kernel.Modal.Closed` (`reachReturns_iff_modal_closed`).
   - Establishes the exact `iff` and coinductive `Gfp` characterizations for persistence of a
     returning-and-supported loop along arbitrary trajectories and unbounded runs
     (`returning_persistence_iff_gfp`, `returning_persistence_iff_closed_cert`,
     `returning_loop_persists_along_run`, `returning_persists_of_support_closed`).
   - Provides the inhabited counterexample `DecayLoop` (over `Becoming.Line.Node` /
     `Becoming.Line.Spot` / `Becoming.Line.web`): initially returning (`Line.closed_returns`),
     yet unclosed support (`¬ Closed decayStep ...`) causes irreversible loop decay at step `1`
     (`Line.open_not_returns`) and failure of `Gfp` viability.

2. **Multi-Step & Multi-Condition Extension of `carried_iff_rising` (`08-METHOD.md` Item 3b):**
   - Extends `ExchangeLaw.NeedsSupportAt` to multi-step support `NeedsSupportUpTo W t h`
     (requiring admission across steps `s ≤ t`) and proves monotone multi-step carrying
     (`through_rises_upTo`, `carried_rises_upTo`).
   - Proves supermodularity necessity (`carried_two_coord_supermodular`) across any two distinct
     `(step, condition)` coordinates `(s₁, d₁) ≠ (s₂, d₂)` (`s₁ ≤ t`, `s₂ ≤ t`), constructs
     exact `MultiCoordLayers` threshold-conjunction witnesses (`MultiCoordLayers.carry`), and
     establishes the exact iff **`carried_multi_step_cond_iff_rising_supermodular`** (plus the
     same-step `NeedsSupportAt` form `carried_two_conds_at_step_iff` and arbitrary-list
     conjunctive layer synthesis `MultiListLayers.carry_conjunctive_sum`).
   - Proves two sharp structural walls:
     (i) **`disjunctive_response_not_carried`**: a monotone disjunctive response (`max`/`∨`)
         violates supermodularity and is carried by NO threshold-dependent family;
     (ii) **`multi_condition_confounding_wall`**: an aggregate summary `l t d₁ + l t d₂` merges
          distinct coordinates and refutes asymmetric targets via
          `Becoming.Kernel.Modal.agree_refutes_closed_cert` and `merged_refutes_judge`.

## Limitations & Failure Walls (Rule 2)
What is not proved: (1) empirical correspondence between any real institutional or biological
feedback loop and `ReturningRunState` / `DecayLoop` or `ExchangeLaw` / `Web` is outside the proof;
(2) `carried_multi_step_cond_iff_rising_supermodular` assumes discrete `Nat` levels and finite
bounds `(N₁, N₂)` (dense or unbounded non-monotone responses require level coupling beyond
`thresholdOnly`); (3) persistence of a returning loop along an unbounded run is conditional on a
`Closed` / `PostFixed` support certificate and cannot be certified from finite prefixes (`验 ⊭`).
-/

namespace EvaluativeLegitimacy

namespace ReturningPersistenceAndMultiLevel

open Becoming
open Becoming.Kernel.Modal
open Generative

/-! ## §1. Returning-Loop Persistence Along Unbounded Runs (`08-METHOD.md` Item 3a) -/

section ReturningPersistence

/-- Direct bridge between `Becoming.Flow.ReachReturns` and `Becoming.Kernel.Modal.Closed`:
a formation's acts return along affecting iff its mutual loop `InOneLoop W f` is modally
closed under `L.Affects W`. -/
theorem reachReturns_iff_modal_closed {F C : Type} (L : Flow F C) (W : Web F C) (f : F) :
    L.ReachReturns W f ↔ Closed (L.Affects W) (L.InOneLoop W f) :=
  ⟨fun h x hx y hxy => (Flow.reachReturns_iff_closed.mp h) x y hx hxy,
   fun h => Flow.reachReturns_iff_closed.mpr fun x y hx hxy => h x hx y hxy⟩

/-- State of an unfolding carrying a flow, web, focal formation, and explicit support invariant. -/
structure ReturningRunState (F C : Type) where
  flow : Flow F C
  web : Web F C
  focus : F
  supportOk : Prop

/-- Joint returning-loop and support invariant at a run state. -/
def ReturningInvariant {F C : Type} (s : ReturningRunState F C) : Prop :=
  s.flow.ReachReturns s.web s.focus ∧ s.supportOk

/-- Generic conjunction of a returning predicate and a support predicate on any carrier `S`. -/
def SupportedReturn {S : Type} (Returns SupportOk : S → Prop) (s : S) : Prop :=
  Returns s ∧ SupportOk s

/-- **Exact `Gfp` Characterization of Returning-Loop Persistence Along Every Reachable Trajectory:**
a state `s` maintains `Returns ∧ SupportOk` along all finite traces of `P` iff `s` lies in
`Gfp (guardBoxOp (procStepRel P) (SupportedReturn Returns SupportOk))`. -/
theorem returning_persistence_iff_gfp {S A : Type}
    (P : Process S A) (Returns SupportOk : S → Prop) (s : S) :
    Gfp (guardBoxOp (procStepRel P) (SupportedReturn Returns SupportOk)) s ↔
      ∀ t, (∃ as, Trace P s as t) → Returns t ∧ SupportOk t :=
  gfp_step_viability P (SupportedReturn Returns SupportOk) s

/-- **Exact Modal-Closure Certificate Characterization (`returning_persistence_iff_closed_cert`):**
`s` lies in the returning-loop persistence kernel iff there exists a `procStepRel P`-closed
certificate `K` inside `SupportedReturn Returns SupportOk` holding `s`. -/
theorem returning_persistence_iff_closed_cert {S A : Type}
    (P : Process S A) (Returns SupportOk : S → Prop) (s : S) :
    Gfp (guardBoxOp (procStepRel P) (SupportedReturn Returns SupportOk)) s ↔
      ∃ K : S → Prop, K s ∧ (∀ x, K x → Returns x ∧ SupportOk x) ∧ Closed (procStepRel P) K :=
  ⟨fun hGfp =>
     let ⟨K, hs, hWithin, hStep⟩ := (gfp_step_viability_iff_cert P (SupportedReturn Returns SupportOk) s).mp hGfp
     ⟨K, hs, hWithin, closed_iff_process_invariant.mpr hStep⟩,
   fun ⟨K, hs, hWithin, hClosed⟩ =>
     (gfp_step_viability_iff_cert P (SupportedReturn Returns SupportOk) s).mpr
       ⟨K, hs, hWithin, closed_iff_process_invariant.mp hClosed⟩⟩

/-- **Unbounded-Run Persistence From a Coinductive Post-Fixed Certificate (`Gfp`):**
along any unbounded run `run : Nat → S` following `Step`, every step stays in `Gfp` and maintains
both `Returns` and `SupportOk` whenever `run 0` lies in a `PostFixed` witness `K`. -/
theorem returning_loop_persists_along_run {S : Type}
    {Step : S → S → Prop} {Returns SupportOk : S → Prop}
    {run : Nat → S} (hStep : ∀ n, Step (run n) (run (n + 1)))
    {K : S → Prop} (hPost : PostFixed (guardBoxOp Step (SupportedReturn Returns SupportOk)) K)
    (hInit : K (run 0)) :
    ∀ n, Gfp (guardBoxOp Step (SupportedReturn Returns SupportOk)) (run n) ∧
      Returns (run n) ∧ SupportOk (run n) := by
  have hInv : ∀ n, K (run n) := by
    intro n
    induction n with
    | zero => exact hInit
    | succ k ih => exact (hPost (run k) ih).2 (run (k + 1)) (hStep k)
  intro n
  have hKn := hInv n
  exact ⟨gfp_greatest hPost (run n) hKn, (hPost (run n) hKn).1⟩

/-- **Support-Closure Sufficiency for `ReturningRunState`:**
if `supportOk` is `Closed` under `Step`, `Step` preserves `ReachReturns` whenever `supportOk` holds,
and `run 0` satisfies `ReturningInvariant`, then `ReturningInvariant (run n)` holds for all `n`
and `run 0` lies in `Gfp (guardBoxOp Step ReturningInvariant)`. -/
theorem returning_persists_of_support_closed {F C : Type}
    {Step : ReturningRunState F C → ReturningRunState F C → Prop}
    (hSupClosed : Closed Step (fun s => s.supportOk))
    (hRetPres : ∀ s t, Step s t → s.supportOk →
      s.flow.ReachReturns s.web s.focus → t.flow.ReachReturns t.web t.focus)
    {run : Nat → ReturningRunState F C} (hRun : ∀ n, Step (run n) (run (n + 1)))
    (hInit : ReturningInvariant (run 0)) :
    Gfp (guardBoxOp Step ReturningInvariant) (run 0) ∧
    (∀ n, (run n).flow.ReachReturns (run n).web (run n).focus ∧ (run n).supportOk) := by
  have hPost : PostFixed (guardBoxOp Step ReturningInvariant) ReturningInvariant := by
    intro s hs
    refine ⟨hs, fun t hst => ?_⟩
    exact ⟨hRetPres s t hst hs.2 hs.1, hSupClosed s hs.2 t hst⟩
  have hAll := returning_loop_persists_along_run hRun hPost hInit
  exact ⟨(hAll 0).1, fun n => (hAll n).2⟩

end ReturningPersistence

/-! ### Inhabited Counterexample: Unclosed Support Causes Loop Decay (`DecayLoop`) -/

namespace DecayLoop

/-- Flow along the decaying trajectory: closed mutual return at step `0`, open one-way link thereafter. -/
def decayFlow : Nat → Flow Line.Node Line.Spot
  | 0 => Line.flow true
  | _ + 1 => Line.flow false

/-- State along the decaying run: `supportOk` holds only at step `0` (not closed under transition). -/
def decayState (n : Nat) : ReturningRunState Line.Node Line.Spot where
  flow := decayFlow n
  web := Line.web
  focus := .a
  supportOk := n = 0

/-- Deterministic step relation along the decaying run. -/
def decayStep (s₁ s₂ : ReturningRunState Line.Node Line.Spot) : Prop :=
  ∃ n, s₁ = decayState n ∧ s₂ = decayState (n + 1)

theorem decayStep_run (n : Nat) : decayStep (decayState n) (decayState (n + 1)) :=
  ⟨n, rfl, rfl⟩

/-- At step `0`, the loop returns and support holds. -/
theorem decay_init_returns_and_supported : ReturningInvariant (decayState 0) :=
  ⟨Line.closed_returns, rfl⟩

/-- Unclosed support fails modal closure along `decayStep`. -/
theorem decay_support_not_closed : ¬ Closed decayStep (fun s => s.supportOk) := by
  intro hClosed
  have h1 : (decayState 1).supportOk := hClosed (decayState 0) rfl (decayState 1) (decayStep_run 0)
  exact Nat.zero_ne_one h1.symm

/-- From step `1` onward, unclosed support causes irreversible decay of `ReachReturns`. -/
theorem decay_loop_decays_after_zero (n : Nat) :
    ¬ (decayState (n + 1)).flow.ReachReturns (decayState (n + 1)).web (decayState (n + 1)).focus :=
  Line.open_not_returns

/-- Consequently, `decayState 0` does not lie in the `Gfp` returning-persistence kernel. -/
theorem decay_not_in_gfp : ¬ Gfp (guardBoxOp decayStep ReturningInvariant) (decayState 0) := by
  intro ⟨K, hPost, h0⟩
  have h1 : ReturningInvariant (decayState 1) :=
    (hPost (decayState 1) ((hPost (decayState 0) h0).2 (decayState 1) (decayStep_run 0))).1
  exact decay_loop_decays_after_zero 0 h1.1

end DecayLoop

/-! ## §2. Multi-Step & Multi-Condition Extension of `carried_iff_rising` (`08-METHOD.md` Item 3b) -/

section MultiLevelCarrying

variable {F C : Type}

/-- Multi-step support requirement: `h` exchanges across step `t` only when admitted at every step
`s ≤ t` along the prefix up to `t`. -/
def NeedsSupportUpTo (law : ExchangeLaw F C) (W : Web F C) (t : Nat) (h : F) : Prop :=
  ∀ l : Nat → C → Nat, (∃ s, s ≤ t ∧ ¬ W.Admits (l s) s h) →
    ∀ c, law.take t h l c = 0 ∧ law.give t h l c = 0

/-- Any formation needing support up to `t` in particular needs support at `t`. -/
theorem needsSupportAt_of_upTo {law : ExchangeLaw F C} {W : Web F C} {t : Nat} {h : F}
    (upTo : NeedsSupportUpTo law W t h) : law.NeedsSupportAt W t h :=
  fun l unadmitted c => upTo l ⟨t, Nat.le_refl t, unadmitted⟩ c

/-- Constructive double-negated bounded trichotomy: up to double negation, either `P s` holds
for every `s ≤ t` or some `s ≤ t` falsifies `P s`. Zero classical axioms. -/
theorem not_not_bounded_all_or_exists (P : Nat → Prop) :
    ∀ t, ¬¬ ((∀ s, s ≤ t → P s) ∨ (∃ s, s ≤ t ∧ ¬ P s))
  | 0 => fun hNo =>
    (fun em : ¬¬ (P 0 ∨ ¬ P 0) => em fun c =>
      match c with
      | .inl hP => hNo (.inl fun _ hs => Nat.eq_zero_of_le_zero hs ▸ hP)
      | .inr hNP => hNo (.inr ⟨0, Nat.le_refl 0, hNP⟩))
      fun f => f (.inr fun p => f (.inl p))
  | t + 1 => fun hNo =>
    not_not_bounded_all_or_exists P t fun ih =>
      match ih with
      | .inr ⟨s, hs, hNP⟩ => hNo (.inr ⟨s, Nat.le_trans hs (Nat.le_succ t), hNP⟩)
      | .inl hAll =>
        (fun em : ¬¬ (P (t + 1) ∨ ¬ P (t + 1)) => em fun c =>
          match c with
          | .inl hP =>
            hNo (.inl fun _ hs =>
              match Nat.lt_or_eq_of_le hs with
              | .inl hLt => hAll _ (Nat.le_of_lt_succ hLt)
              | .inr hEq => hEq ▸ hP)
          | .inr hNP => hNo (.inr ⟨t + 1, Nat.le_refl (t + 1), hNP⟩))
          fun f => f (.inr fun p => f (.inl p))

/-- `l'` stands no lower than `l` at every step `s ≤ t` and every condition `e`. -/
def NoLowerUpTo (t : Nat) (l l' : Nat → C → Nat) : Prop :=
  ∀ s, s ≤ t → ∀ e, l s e ≤ l' s e

/-- **Through dependence alone, a formation needing support up to `t` rises across all earlier steps `s ≤ t`.** -/
theorem through_rises_upTo {law : ExchangeLaw F C} {W : Web F C} {part : F → Bool}
    {t : Nat} {h : F} (through : law.Through W thresholdOnly part)
    (out : part h = false) (needs : NeedsSupportUpTo law W t h)
    {l l' : Nat → C → Nat} (noLower : NoLowerUpTo t l l') (c : C) :
    law.take t h l c ≤ law.take t h l' c ∧ law.give t h l c ≤ law.give t h l' c :=
  Decidable.of_not_not fun no =>
    not_not_bounded_all_or_exists (fun s => W.Admits (l s) s h) t fun decided =>
      match decided with
      | .inl allAdm =>
        have alike := through h out t l l' fun s le =>
          ⟨⟨fun _ => Web.Admits.mono (noLower s le) (allAdm s le), fun _ => allAdm s le⟩,
           fun _ never => False.elim never⟩
        no ⟨Nat.le_of_eq (alike c).1, Nat.le_of_eq (alike c).2⟩
      | .inr hEx =>
        no ⟨Nat.le_trans (Nat.le_of_eq (needs l hEx c).1) (Nat.zero_le _),
            Nat.le_trans (Nat.le_of_eq (needs l hEx c).2) (Nat.zero_le _)⟩

/-- **Multi-Step Monotone Carrying (`carried_rises_upTo`):**
a response carried by formations needing support up to `t` under a law reading through
`thresholdOnly` rises monotonically whenever levels at any step `s ≤ t` rise. -/
theorem carried_rises_upTo {law : ExchangeLaw F C} {W : Web F C} {part : F → Bool}
    {us : List F} {t : Nat} {c : C}
    (through : law.Through W thresholdOnly part)
    (out : ∀ u, u ∈ us → part u = false)
    (needs : ∀ u, u ∈ us → NeedsSupportUpTo law W t u)
    {within : (Nat → C → Nat) → Prop} {response : (Nat → C → Nat) → Nat}
    (carries : law.CarriesGiving us t c within response)
    {l l' : Nat → C → Nat} (inside : within l) (inside' : within l')
    (noLower : NoLowerUpTo t l l') :
    response l ≤ response l' :=
  Nat.le_trans (Nat.le_of_eq (carries l inside).symm)
    (Nat.le_trans
      (total_le us fun u mem => (through_rises_upTo through (out u mem) (needs u mem) noLower c).2)
      (Nat.le_of_eq (carries l' inside')))

section TwoCoord

variable [DecidableEq C]

/-- History grid fixing values `(x, y)` at two distinct `(step, condition)` coordinates `(s₁, d₁)`
and `(s₂, d₂)`, and `0` everywhere else. -/
def pairAt (s₁ : Nat) (d₁ : C) (s₂ : Nat) (d₂ : C) (x y : Nat) : Nat → C → Nat :=
  fun s e => if s = s₁ ∧ e = d₁ then x else if s = s₂ ∧ e = d₂ then y else 0

theorem pairAt_fst (s₁ : Nat) (d₁ : C) (s₂ : Nat) (d₂ : C) (x y : Nat) :
    pairAt s₁ d₁ s₂ d₂ x y s₁ d₁ = x :=
  if_pos ⟨rfl, rfl⟩

theorem pairAt_snd (s₁ : Nat) (d₁ : C) (s₂ : Nat) (d₂ : C)
    (apart : ¬ (s₂ = s₁ ∧ d₂ = d₁)) (x y : Nat) :
    pairAt s₁ d₁ s₂ d₂ x y s₂ d₂ = y :=
  (if_neg apart).trans (if_pos ⟨rfl, rfl⟩)

theorem pairAt_noLower_fst (s₁ : Nat) (d₁ : C) (s₂ : Nat) (d₂ : C) (t x y : Nat) :
    NoLowerUpTo t (pairAt s₁ d₁ s₂ d₂ x y) (pairAt s₁ d₁ s₂ d₂ (x + 1) y) := by
  intro s _ e
  cases h1 : decide (s = s₁ ∧ e = d₁) with
  | true =>
    have p1 := of_decide_eq_true h1
    exact Nat.le_trans (Nat.le_of_eq (if_pos p1))
      (Nat.le_trans (Nat.le_succ x) (Nat.le_of_eq (if_pos p1).symm))
  | false =>
    have n1 : ¬ (s = s₁ ∧ e = d₁) := of_decide_eq_false h1
    exact Nat.le_of_eq ((if_neg n1).trans (if_neg n1).symm)

theorem pairAt_noLower_snd (s₁ : Nat) (d₁ : C) (s₂ : Nat) (d₂ : C) (t x y : Nat) :
    NoLowerUpTo t (pairAt s₁ d₁ s₂ d₂ x y) (pairAt s₁ d₁ s₂ d₂ x (y + 1)) := by
  intro s _ e
  cases h1 : decide (s = s₁ ∧ e = d₁) with
  | true =>
    have p1 := of_decide_eq_true h1
    exact Nat.le_of_eq ((if_pos p1).trans (if_pos p1).symm)
  | false =>
    have n1 : ¬ (s = s₁ ∧ e = d₁) := of_decide_eq_false h1
    cases h2 : decide (s = s₂ ∧ e = d₂) with
    | true =>
      have p2 := of_decide_eq_true h2
      exact Nat.le_trans (Nat.le_of_eq ((if_neg n1).trans (if_pos p2)))
        (Nat.le_trans (Nat.le_succ y) (Nat.le_of_eq ((if_neg n1).trans (if_pos p2)).symm))
    | false =>
      have n2 : ¬ (s = s₂ ∧ e = d₂) := of_decide_eq_false h2
      exact Nat.le_of_eq (((if_neg n1).trans (if_neg n2)).trans ((if_neg n1).trans (if_neg n2)).symm)

/-- Pointwise supermodularity of a single formation `u` needing support up to `t` under
`Through W thresholdOnly part` across any two distinct `(step, condition)` coordinates. -/
theorem through_two_coord_supermodular {law : ExchangeLaw F C} {W : Web F C} {part : F → Bool}
    {t s₁ s₂ : Nat} {d₁ d₂ c : C} {u : F}
    (through : law.Through W thresholdOnly part) (out : part u = false)
    (needs : NeedsSupportUpTo law W t u) (x₁ x₂ : Nat) :
    law.give t u (pairAt s₁ d₁ s₂ d₂ (x₁ + 1) x₂) c +
      law.give t u (pairAt s₁ d₁ s₂ d₂ x₁ (x₂ + 1)) c ≤
    law.give t u (pairAt s₁ d₁ s₂ d₂ x₁ x₂) c +
      law.give t u (pairAt s₁ d₁ s₂ d₂ (x₁ + 1) (x₂ + 1)) c := by
  let l00 := pairAt s₁ d₁ s₂ d₂ x₁ x₂
  let l10 := pairAt s₁ d₁ s₂ d₂ (x₁ + 1) x₂
  let l01 := pairAt s₁ d₁ s₂ d₂ x₁ (x₂ + 1)
  let l11 := pairAt s₁ d₁ s₂ d₂ (x₁ + 1) (x₂ + 1)
  let A (l : Nat → C → Nat) : Prop := ∀ s, s ≤ t → W.Admits (l s) s u
  have hAlike : ∀ l l', A l → (∀ s, s ≤ t → ∀ e, l s e ≤ l' s e) →
      law.give t u l c = law.give t u l' c := fun l l' hA hLe =>
    ((through u out t l l' fun s hs =>
      ⟨⟨fun _ => Web.Admits.mono (hLe s hs) (hA s hs), fun _ => hA s hs⟩,
       fun _ never => False.elim never⟩) c).2
  exact Decidable.of_not_not fun hFail =>
    not_not_bounded_all_or_exists (fun s => W.Admits (l10 s) s u) t fun c10 =>
      not_not_bounded_all_or_exists (fun s => W.Admits (l01 s) s u) t fun c01 =>
        match c10, c01 with
        | .inr hEx10, .inr hEx01 =>
          hFail (Nat.le_trans
            (Nat.le_of_eq (congr (congrArg (· + ·) (needs l10 hEx10 c).2) (needs l01 hEx01 c).2))
            (Nat.zero_le _))
        | .inl hA10, .inr hEx01 =>
          have hEq : law.give t u l10 c = law.give t u l11 c :=
            hAlike l10 l11 hA10 (fun s hs e => pairAt_noLower_snd s₁ d₁ s₂ d₂ t (x₁ + 1) x₂ s hs e)
          hFail (Nat.le_trans
            (Nat.le_of_eq (congrArg (· + law.give t u l01 c) hEq |>.trans
              (congrArg (law.give t u l11 c + ·) (needs l01 hEx01 c).2)))
            (Nat.le_add_left (law.give t u l11 c) (law.give t u l00 c)))
        | .inr hEx10, .inl hA01 =>
          have hEq : law.give t u l01 c = law.give t u l11 c :=
            hAlike l01 l11 hA01 (fun s hs e => pairAt_noLower_fst s₁ d₁ s₂ d₂ t x₁ (x₂ + 1) s hs e)
          hFail (Nat.le_trans
            (Nat.le_of_eq ((congrArg (· + law.give t u l01 c) (needs l10 hEx10 c).2).trans
              ((Nat.zero_add _).trans hEq)))
            (Nat.le_add_left (law.give t u l11 c) (law.give t u l00 c)))
        | .inl hA10, .inl hA01 =>
          have hA00 : A l00 := by
            intro s hs e hReq
            cases h1 : decide (s = s₁ ∧ e = d₁) with
            | true =>
              have p1 := of_decide_eq_true h1
              have hNeed01 := hA01 s hs e hReq
              have hEq01 : l01 s e = l00 s e := by
                show pairAt s₁ d₁ s₂ d₂ x₁ (x₂ + 1) s e = pairAt s₁ d₁ s₂ d₂ x₁ x₂ s e
                dsimp only [pairAt]
                rw [if_pos p1, if_pos p1]
              exact Nat.le_trans hNeed01 (Nat.le_of_eq hEq01)
            | false =>
              have n1 : ¬ (s = s₁ ∧ e = d₁) := of_decide_eq_false h1
              have hNeed10 := hA10 s hs e hReq
              have hEq10 : l10 s e = l00 s e := by
                show pairAt s₁ d₁ s₂ d₂ (x₁ + 1) x₂ s e = pairAt s₁ d₁ s₂ d₂ x₁ x₂ s e
                dsimp only [pairAt]
                rw [if_neg n1, if_neg n1]
              exact Nat.le_trans hNeed10 (Nat.le_of_eq hEq10)
          have hEq10 : law.give t u l00 c = law.give t u l10 c :=
            hAlike l00 l10 hA00 (fun s hs e => pairAt_noLower_fst s₁ d₁ s₂ d₂ t x₁ x₂ s hs e)
          have hEq01 : law.give t u l00 c = law.give t u l01 c :=
            hAlike l00 l01 hA00 (fun s hs e => pairAt_noLower_snd s₁ d₁ s₂ d₂ t x₁ x₂ s hs e)
          have hEq11 : law.give t u l00 c = law.give t u l11 c :=
            (hEq10.trans (hAlike l10 l11 hA10
              (fun s hs e => pairAt_noLower_snd s₁ d₁ s₂ d₂ t (x₁ + 1) x₂ s hs e)))
          hFail (Nat.le_of_eq (congr (congrArg (· + ·) hEq10.symm) hEq01.symm |>.trans
            (congrArg (law.give t u l00 c + ·) hEq11)))

theorem total_add_le {α : Type} (xs : List α) (f₁ f₂ g₁ g₂ : α → Nat)
    (h : ∀ x, x ∈ xs → f₁ x + f₂ x ≤ g₁ x + g₂ x) :
    total xs f₁ + total xs f₂ ≤ total xs g₁ + total xs g₂ := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    have ha := h a (.head tl)
    have htl := ih (fun x mem => h x (.tail a mem))
    show (f₁ a + total tl f₁) + (f₂ a + total tl f₂) ≤ (g₁ a + total tl g₁) + (g₂ a + total tl g₂)
    have rearrL : (f₁ a + total tl f₁) + (f₂ a + total tl f₂) =
        (f₁ a + f₂ a) + (total tl f₁ + total tl f₂) := by
      rw [Nat.add_assoc, Nat.add_left_comm (total tl f₁) (f₂ a) (total tl f₂), ← Nat.add_assoc]
    have rearrR : (g₁ a + total tl g₁) + (g₂ a + total tl g₂) =
        (g₁ a + g₂ a) + (total tl g₁ + total tl g₂) := by
      rw [Nat.add_assoc, Nat.add_left_comm (total tl g₁) (g₂ a) (total tl g₂), ← Nat.add_assoc]
    rw [rearrL, rearrR]
    exact Nat.add_le_add ha htl

/-- **Supermodularity Necessity for Two-Coordinate Carried Responses (`carried_two_coord_supermodular`):**
every response carried across two distinct `(step, condition)` coordinates `(s₁, d₁) ≠ (s₂, d₂)`
with `s₁ ≤ t, s₂ ≤ t` by formations needing support up to `t` under `Through W thresholdOnly`
is necessarily supermodular. -/
theorem carried_two_coord_supermodular {law : ExchangeLaw F C} {W : Web F C} {part : F → Bool}
    {us : List F} {t s₁ s₂ : Nat} {d₁ d₂ c : C} {r : Nat → Nat → Nat} {N₁ N₂ : Nat}
    (through : law.Through W thresholdOnly part)
    (out : ∀ u, u ∈ us → part u = false)
    (needs : ∀ u, u ∈ us → NeedsSupportUpTo law W t u)
    (carries : law.CarriesGiving us t c
      (fun l => l s₁ d₁ ≤ N₁ ∧ l s₂ d₂ ≤ N₂) (fun l => r (l s₁ d₁) (l s₂ d₂)))
    (apart : ¬ (s₂ = s₁ ∧ d₂ = d₁)) {x₁ x₂ : Nat} (lt₁ : x₁ < N₁) (lt₂ : x₂ < N₂) :
    r (x₁ + 1) x₂ + r x₁ (x₂ + 1) ≤ r x₁ x₂ + r (x₁ + 1) (x₂ + 1) := by
  let l00 := pairAt s₁ d₁ s₂ d₂ x₁ x₂
  let l10 := pairAt s₁ d₁ s₂ d₂ (x₁ + 1) x₂
  let l01 := pairAt s₁ d₁ s₂ d₂ x₁ (x₂ + 1)
  let l11 := pairAt s₁ d₁ s₂ d₂ (x₁ + 1) (x₂ + 1)
  have in00 : l00 s₁ d₁ ≤ N₁ ∧ l00 s₂ d₂ ≤ N₂ :=
    ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst s₁ d₁ s₂ d₂ x₁ x₂)) (Nat.le_of_lt lt₁),
     Nat.le_trans (Nat.le_of_eq (pairAt_snd s₁ d₁ s₂ d₂ apart x₁ x₂)) (Nat.le_of_lt lt₂)⟩
  have in10 : l10 s₁ d₁ ≤ N₁ ∧ l10 s₂ d₂ ≤ N₂ :=
    ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst s₁ d₁ s₂ d₂ (x₁ + 1) x₂)) lt₁,
     Nat.le_trans (Nat.le_of_eq (pairAt_snd s₁ d₁ s₂ d₂ apart (x₁ + 1) x₂)) (Nat.le_of_lt lt₂)⟩
  have in01 : l01 s₁ d₁ ≤ N₁ ∧ l01 s₂ d₂ ≤ N₂ :=
    ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst s₁ d₁ s₂ d₂ x₁ (x₂ + 1))) (Nat.le_of_lt lt₁),
     Nat.le_trans (Nat.le_of_eq (pairAt_snd s₁ d₁ s₂ d₂ apart x₁ (x₂ + 1))) lt₂⟩
  have in11 : l11 s₁ d₁ ≤ N₁ ∧ l11 s₂ d₂ ≤ N₂ :=
    ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst s₁ d₁ s₂ d₂ (x₁ + 1) (x₂ + 1))) lt₁,
     Nat.le_trans (Nat.le_of_eq (pairAt_snd s₁ d₁ s₂ d₂ apart (x₁ + 1) (x₂ + 1))) lt₂⟩
  have hSum := total_add_le us
    (fun u => law.give t u l10 c) (fun u => law.give t u l01 c)
    (fun u => law.give t u l00 c) (fun u => law.give t u l11 c)
    (fun u mem => through_two_coord_supermodular through (out u mem) (needs u mem) x₁ x₂)
  rw [carries l10 in10, carries l01 in01, carries l00 in00, carries l11 in11] at hSum
  dsimp only [l00, l10, l01, l11] at hSum
  rw [pairAt_fst, pairAt_snd _ _ _ _ apart,
      pairAt_fst, pairAt_snd _ _ _ _ apart,
      pairAt_fst, pairAt_snd _ _ _ _ apart,
      pairAt_fst, pairAt_snd _ _ _ _ apart] at hSum
  exact hSum

end TwoCoord

/-! ### Constructive 2-Coordinate Threshold-Conjunction Layers (`MultiCoordLayers`) -/

namespace MultiCoordLayers

/-- Rising & supermodular condition on a `[0..N₁] × [0..N₂]` grid. -/
def RisingSupermodular (r : Nat → Nat → Nat) (N₁ N₂ : Nat) : Prop :=
  (∀ x₁ x₂, x₁ < N₁ → x₂ ≤ N₂ → r x₁ x₂ ≤ r (x₁ + 1) x₂) ∧
  (∀ x₁ x₂, x₁ ≤ N₁ → x₂ < N₂ → r x₁ x₂ ≤ r x₁ (x₂ + 1)) ∧
  (∀ x₁ x₂, x₁ < N₁ → x₂ < N₂ → r (x₁ + 1) x₂ + r x₁ (x₂ + 1) ≤ r x₁ x₂ + r (x₁ + 1) (x₂ + 1))

/-- Grid units `(i, j) : Nat × Nat` for two `(step, condition)` coordinates `(s₁, d₁)` and `(s₂, d₂)`:
- `(0, 0)` requires nothing;
- `(i + 1, 0)` requires `d₁ ≥ i + 1` at step `s₁`;
- `(0, j + 1)` requires `d₂ ≥ j + 1` at step `s₂`;
- `(i + 1, j + 1)` requires `d₁ ≥ i + 1` at `s₁` AND `d₂ ≥ j + 1` at `s₂`. -/
def web [DecidableEq C] (s₁ : Nat) (d₁ : C) (s₂ : Nat) (d₂ : C) : Web (Nat × Nat) C where
  level := fun _ _ => 0
  active := fun _ _ => True
  requires := fun s u c =>
    (0 < u.1 ∧ s = s₁ ∧ c = d₁) ∨ (0 < u.2 ∧ s = s₂ ∧ c = d₂)
  need := fun s u c =>
    if s = s₁ ∧ c = d₁ then u.1 else u.2
  draws := fun _ _ _ => False

/-- Mixed supermodular increment at cell `(i + 1, j + 1)`. -/
def mixedDelta (r : Nat → Nat → Nat) (i j : Nat) : Nat :=
  (r (i + 1) (j + 1) + r i j) - (r (i + 1) j + r i (j + 1))

/-- Exchange law for the grid units: each unit activates only once both queried steps `s₁, s₂`
have been reached (`s₁ ≤ t'` and `s₂ ≤ t'`), giving its nonnegative marginal/mixed increment
whenever its threshold conjunction is met across `s₁` and `s₂`. -/
def law (s₁ : Nat) (d₁ : C) (s₂ : Nat) (d₂ : C) (r : Nat → Nat → Nat) : ExchangeLaw (Nat × Nat) C where
  take := fun _ _ _ _ => 0
  give := fun t' u l _ => match u with
    | (0, 0) => r 0 0
    | (i + 1, 0) =>
      bif Nat.ble s₁ t' && Nat.ble (i + 1) (l s₁ d₁) then r (i + 1) 0 - r i 0 else 0
    | (0, j + 1) =>
      bif Nat.ble s₂ t' && Nat.ble (j + 1) (l s₂ d₂) then r 0 (j + 1) - r 0 j else 0
    | (i + 1, j + 1) =>
      bif Nat.ble s₁ t' && Nat.ble s₂ t' &&
          Nat.ble (i + 1) (l s₁ d₁) && Nat.ble (j + 1) (l s₂ d₂)
      then mixedDelta r i j else 0

/-- Helper: `Nat.ble a b = Nat.ble a b'` when `a ≤ b ↔ a ≤ b'`. -/
theorem ble_eq_of_iff {a b b' : Nat} (iff : a ≤ b ↔ a ≤ b') : Nat.ble a b = Nat.ble a b' :=
  Becoming.ble_eq_of_iff iff

theorem admits_fst_iff [DecidableEq C] {s₁ : Nat} {d₁ : C} {s₂ : Nat} {d₂ : C}
    {l : C → Nat} {i : Nat} :
    (web s₁ d₁ s₂ d₂).Admits l s₁ (i + 1, 0) ↔ i + 1 ≤ l d₁ := by
  constructor
  · intro adm
    have h := adm d₁ (Or.inl ⟨Nat.succ_pos i, rfl, rfl⟩)
    have hEq : (web s₁ d₁ s₂ d₂).need s₁ (i + 1, 0) d₁ = i + 1 := if_pos ⟨rfl, rfl⟩
    exact Nat.le_trans (Nat.le_of_eq hEq.symm) h
  · intro hLe c req
    cases req with
    | inl h1 =>
      have hEq : (web s₁ d₁ s₂ d₂).need s₁ (i + 1, 0) c = i + 1 := if_pos ⟨rfl, h1.2.2⟩
      exact Nat.le_trans (Nat.le_of_eq hEq) (h1.2.2 ▸ hLe)
    | inr h2 =>
      exact absurd h2.1 (Nat.lt_irrefl 0)

theorem admits_snd_iff [DecidableEq C] {s₁ : Nat} {d₁ : C} {s₂ : Nat} {d₂ : C}
    (apart : ¬ (s₂ = s₁ ∧ d₂ = d₁)) {l : C → Nat} {j : Nat} :
    (web s₁ d₁ s₂ d₂).Admits l s₂ (0, j + 1) ↔ j + 1 ≤ l d₂ := by
  constructor
  · intro adm
    have h := adm d₂ (Or.inr ⟨Nat.succ_pos j, rfl, rfl⟩)
    have hEq : (web s₁ d₁ s₂ d₂).need s₂ (0, j + 1) d₂ = j + 1 := if_neg apart
    exact Nat.le_trans (Nat.le_of_eq hEq.symm) h
  · intro hLe c req
    cases req with
    | inl h1 => exact absurd h1.1 (Nat.lt_irrefl 0)
    | inr h2 =>
      have hEq : (web s₁ d₁ s₂ d₂).need s₂ (0, j + 1) c = j + 1 :=
        if_neg fun both => apart ⟨both.1, h2.2.2 ▸ both.2⟩
      exact Nat.le_trans (Nat.le_of_eq hEq) (h2.2.2 ▸ hLe)

theorem admits_both_fst_iff [DecidableEq C] {s₁ : Nat} {d₁ : C} {s₂ : Nat} {d₂ : C}
    (apart : ¬ (s₂ = s₁ ∧ d₂ = d₁)) {l : C → Nat} {i j : Nat} :
    (web s₁ d₁ s₂ d₂).Admits l s₁ (i + 1, j + 1) ↔
      i + 1 ≤ l d₁ ∧ (s₁ = s₂ → j + 1 ≤ l d₂) := by
  constructor
  · intro adm
    refine ⟨?_, ?_⟩
    · have h := adm d₁ (Or.inl ⟨Nat.succ_pos i, rfl, rfl⟩)
      have he : (web s₁ d₁ s₂ d₂).need s₁ (i + 1, j + 1) d₁ = i + 1 := if_pos ⟨rfl, rfl⟩
      exact Nat.le_trans (Nat.le_of_eq he.symm) h
    · intro hs
      have h := adm d₂ (Or.inr ⟨Nat.succ_pos j, hs, rfl⟩)
      have he : (web s₁ d₁ s₂ d₂).need s₁ (i + 1, j + 1) d₂ = j + 1 :=
        if_neg fun both => apart ⟨hs.symm, both.2⟩
      exact Nat.le_trans (Nat.le_of_eq he.symm) h
  · intro ⟨le1, le2⟩ c req
    cases req with
    | inl h1 =>
      have he : (web s₁ d₁ s₂ d₂).need s₁ (i + 1, j + 1) c = i + 1 := if_pos ⟨rfl, h1.2.2⟩
      exact Nat.le_trans (Nat.le_of_eq he) (h1.2.2 ▸ le1)
    | inr h2 =>
      have hs : s₁ = s₂ := h2.2.1
      have he : (web s₁ d₁ s₂ d₂).need s₁ (i + 1, j + 1) c = j + 1 :=
        if_neg fun both => apart ⟨h2.2.1.symm, h2.2.2 ▸ both.2⟩
      exact Nat.le_trans (Nat.le_of_eq he) (h2.2.2 ▸ le2 hs)

theorem admits_both_snd_iff [DecidableEq C] {s₁ : Nat} {d₁ : C} {s₂ : Nat} {d₂ : C}
    (apart : ¬ (s₂ = s₁ ∧ d₂ = d₁)) {l : C → Nat} {i j : Nat} :
    (web s₁ d₁ s₂ d₂).Admits l s₂ (i + 1, j + 1) ↔
      j + 1 ≤ l d₂ ∧ (s₂ = s₁ → i + 1 ≤ l d₁) := by
  constructor
  · intro adm
    refine ⟨?_, ?_⟩
    · have h := adm d₂ (Or.inr ⟨Nat.succ_pos j, rfl, rfl⟩)
      have he : (web s₁ d₁ s₂ d₂).need s₂ (i + 1, j + 1) d₂ = j + 1 := if_neg apart
      exact Nat.le_trans (Nat.le_of_eq he.symm) h
    · intro hs
      have h := adm d₁ (Or.inl ⟨Nat.succ_pos i, hs, rfl⟩)
      have he : (web s₁ d₁ s₂ d₂).need s₂ (i + 1, j + 1) d₁ = i + 1 := if_pos ⟨hs, rfl⟩
      exact Nat.le_trans (Nat.le_of_eq he.symm) h
  · intro ⟨le2, le1⟩ c req
    cases req with
    | inl h1 =>
      have he : (web s₁ d₁ s₂ d₂).need s₂ (i + 1, j + 1) c = i + 1 := if_pos ⟨h1.2.1, h1.2.2⟩
      exact Nat.le_trans (Nat.le_of_eq he) (h1.2.2 ▸ le1 h1.2.1)
    | inr h2 =>
      have he : (web s₁ d₁ s₂ d₂).need s₂ (i + 1, j + 1) c = j + 1 :=
        if_neg fun both => apart ⟨both.1, h2.2.2 ▸ both.2⟩
      exact Nat.le_trans (Nat.le_of_eq he) (h2.2.2 ▸ le2)

theorem law_through [DecidableEq C] (s₁ : Nat) (d₁ : C) (s₂ : Nat) (d₂ : C)
    (apart : ¬ (s₂ = s₁ ∧ d₂ = d₁)) (r : Nat → Nat → Nat) (part : Nat × Nat → Bool) :
    (law s₁ d₁ s₂ d₂ r).Through (web s₁ d₁ s₂ d₂) thresholdOnly part := by
  intro u _ t' l l' alike c
  refine ⟨rfl, ?_⟩
  rcases u with ⟨i, j⟩
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      show cond (Nat.ble s₂ t' && Nat.ble (j + 1) (l s₂ d₂)) (r 0 (j + 1) - r 0 j) 0 =
        cond (Nat.ble s₂ t' && Nat.ble (j + 1) (l' s₂ d₂)) (r 0 (j + 1) - r 0 j) 0
      cases hb : Nat.ble s₂ t' with
      | false => rfl
      | true =>
        have hs : s₂ ≤ t' := Nat.le_of_ble_eq_true hb
        have hIff := (admits_snd_iff apart).symm.trans
          ((alike s₂ hs).1.trans (admits_snd_iff apart))
        exact congrArg (fun b => cond b (r 0 (j + 1) - r 0 j) 0) (ble_eq_of_iff hIff)
  | succ i =>
    cases j with
    | zero =>
      show cond (Nat.ble s₁ t' && Nat.ble (i + 1) (l s₁ d₁)) (r (i + 1) 0 - r i 0) 0 =
        cond (Nat.ble s₁ t' && Nat.ble (i + 1) (l' s₁ d₁)) (r (i + 1) 0 - r i 0) 0
      cases hb : Nat.ble s₁ t' with
      | false => rfl
      | true =>
        have hs : s₁ ≤ t' := Nat.le_of_ble_eq_true hb
        have hIff := (admits_fst_iff (s₁ := s₁) (d₁ := d₁) (s₂ := s₂) (d₂ := d₂)).symm.trans
          ((alike s₁ hs).1.trans admits_fst_iff)
        exact congrArg (fun b => cond b (r (i + 1) 0 - r i 0) 0) (ble_eq_of_iff hIff)
    | succ j =>
      show cond (Nat.ble s₁ t' && Nat.ble s₂ t' &&
          Nat.ble (i + 1) (l s₁ d₁) && Nat.ble (j + 1) (l s₂ d₂)) (mixedDelta r i j) 0 =
        cond (Nat.ble s₁ t' && Nat.ble s₂ t' &&
          Nat.ble (i + 1) (l' s₁ d₁) && Nat.ble (j + 1) (l' s₂ d₂)) (mixedDelta r i j) 0
      cases hb1 : Nat.ble s₁ t' with
      | false => rfl
      | true =>
        cases hb2 : Nat.ble s₂ t' with
        | false => rfl
        | true =>
          have hs1 : s₁ ≤ t' := Nat.le_of_ble_eq_true hb1
          have hs2 : s₂ ≤ t' := Nat.le_of_ble_eq_true hb2
          have hAdm1 := (alike s₁ hs1).1
          have hAdm2 := (alike s₂ hs2).1
          have hPairIff : (i + 1 ≤ l s₁ d₁ ∧ j + 1 ≤ l s₂ d₂) ↔
              (i + 1 ≤ l' s₁ d₁ ∧ j + 1 ≤ l' s₂ d₂) := by
            constructor
            · intro ⟨le1, le2⟩
              have a1 := (admits_both_fst_iff apart (l := l s₁)).mpr ⟨le1, fun hs => hs ▸ le2⟩
              have a2 := (admits_both_snd_iff apart (l := l s₂)).mpr ⟨le2, fun hs => hs ▸ le1⟩
              exact ⟨((admits_both_fst_iff apart (l := l' s₁)).mp (hAdm1.mp a1)).1,
                     ((admits_both_snd_iff apart (l := l' s₂)).mp (hAdm2.mp a2)).1⟩
            · intro ⟨le1, le2⟩
              have a1 := (admits_both_fst_iff apart (l := l' s₁)).mpr ⟨le1, fun hs => hs ▸ le2⟩
              have a2 := (admits_both_snd_iff apart (l := l' s₂)).mpr ⟨le2, fun hs => hs ▸ le1⟩
              exact ⟨((admits_both_fst_iff apart (l := l s₁)).mp (hAdm1.mpr a1)).1,
                     ((admits_both_snd_iff apart (l := l s₂)).mp (hAdm2.mpr a2)).1⟩
          have hBoolEq : (Nat.ble (i + 1) (l s₁ d₁) && Nat.ble (j + 1) (l s₂ d₂)) =
              (Nat.ble (i + 1) (l' s₁ d₁) && Nat.ble (j + 1) (l' s₂ d₂)) :=
            bool_eq_of_iff (Becoming.ble_and_iff.trans (hPairIff.trans Becoming.ble_and_iff.symm))
          have hFull : (true && true && Nat.ble (i + 1) (l s₁ d₁) && Nat.ble (j + 1) (l s₂ d₂)) =
              (true && true && Nat.ble (i + 1) (l' s₁ d₁) && Nat.ble (j + 1) (l' s₂ d₂)) :=
            hBoolEq
          exact congrArg (fun b => cond b (mixedDelta r i j) 0) hFull

theorem law_needsSupportUpTo [DecidableEq C] {s₁ s₂ t : Nat} {d₁ d₂ : C}
    (hs₁ : s₁ ≤ t) (hs₂ : s₂ ≤ t) (apart : ¬ (s₂ = s₁ ∧ d₂ = d₁))
    (r : Nat → Nat → Nat) (u : Nat × Nat) :
    NeedsSupportUpTo (law s₁ d₁ s₂ d₂ r) (web s₁ d₁ s₂ d₂) t u := by
  intro l ⟨s, _, unadmitted⟩ c
  refine ⟨rfl, ?_⟩
  rcases u with ⟨i, j⟩
  cases i with
  | zero =>
    cases j with
    | zero =>
      exact absurd (fun _ req => by cases req with | inl h => exact absurd h.1 (Nat.lt_irrefl 0) | inr h => exact absurd h.1 (Nat.lt_irrefl 0)) unadmitted
    | succ j =>
      have hNotLe : ¬ (j + 1 ≤ l s₂ d₂) := fun hLe => by
        have hAdm : (web s₁ d₁ s₂ d₂).Admits (l s) s (0, j + 1) := by
          intro e req
          cases req with
          | inl h => exact absurd h.1 (Nat.lt_irrefl 0)
          | inr h =>
            have hsEq : s = s₂ := h.2.1
            have heEq : e = d₂ := h.2.2
            show (if s = s₁ ∧ e = d₁ then 0 else j + 1) ≤ l s e
            rw [hsEq, heEq, if_neg apart]
            exact hLe
        exact unadmitted hAdm
      have hb : Nat.ble (j + 1) (l s₂ d₂) = false := match hm : Nat.ble (j + 1) (l s₂ d₂) with
        | true => absurd (Nat.le_of_ble_eq_true hm) hNotLe
        | false => rfl
      show cond (Nat.ble s₂ t && Nat.ble (j + 1) (l s₂ d₂)) (r 0 (j + 1) - r 0 j) 0 = 0
      rw [hb, Bool.and_false]
      rfl
  | succ i =>
    cases j with
    | zero =>
      have hNotLe : ¬ (i + 1 ≤ l s₁ d₁) := fun hLe => by
        have hAdm : (web s₁ d₁ s₂ d₂).Admits (l s) s (i + 1, 0) := by
          intro e req
          cases req with
          | inl h =>
            have hsEq : s = s₁ := h.2.1
            have heEq : e = d₁ := h.2.2
            show (if s = s₁ ∧ e = d₁ then i + 1 else 0) ≤ l s e
            rw [hsEq, heEq, if_pos ⟨rfl, rfl⟩]
            exact hLe
          | inr h => exact absurd h.1 (Nat.lt_irrefl 0)
        exact unadmitted hAdm
      have hb : Nat.ble (i + 1) (l s₁ d₁) = false := match hm : Nat.ble (i + 1) (l s₁ d₁) with
        | true => absurd (Nat.le_of_ble_eq_true hm) hNotLe
        | false => rfl
      show cond (Nat.ble s₁ t && Nat.ble (i + 1) (l s₁ d₁)) (r (i + 1) 0 - r i 0) 0 = 0
      rw [hb, Bool.and_false]
      rfl
    | succ j =>
      have hNotBoth : ¬ (i + 1 ≤ l s₁ d₁ ∧ j + 1 ≤ l s₂ d₂) := fun ⟨le1, le2⟩ => by
        have hAdm : (web s₁ d₁ s₂ d₂).Admits (l s) s (i + 1, j + 1) := by
          intro e req
          cases req with
          | inl h =>
            have hsEq : s = s₁ := h.2.1
            have heEq : e = d₁ := h.2.2
            show (if s = s₁ ∧ e = d₁ then i + 1 else j + 1) ≤ l s e
            rw [hsEq, heEq, if_pos ⟨rfl, rfl⟩]
            exact le1
          | inr h =>
            have hsEq : s = s₂ := h.2.1
            have heEq : e = d₂ := h.2.2
            show (if s = s₁ ∧ e = d₁ then i + 1 else j + 1) ≤ l s e
            rw [hsEq, heEq, if_neg apart]
            exact le2
        exact unadmitted hAdm
      show cond (Nat.ble s₁ t && Nat.ble s₂ t &&
          Nat.ble (i + 1) (l s₁ d₁) && Nat.ble (j + 1) (l s₂ d₂)) (mixedDelta r i j) 0 = 0
      have hb' : (Nat.ble s₁ t && Nat.ble s₂ t &&
          Nat.ble (i + 1) (l s₁ d₁) && Nat.ble (j + 1) (l s₂ d₂)) = false := by
        cases h1 : Nat.ble (i + 1) (l s₁ d₁) with
        | false => rw [Nat.ble_eq_true_of_le hs₁, Nat.ble_eq_true_of_le hs₂]; rfl
        | true =>
          cases h2 : Nat.ble (j + 1) (l s₂ d₂) with
          | false => rw [Nat.ble_eq_true_of_le hs₁, Nat.ble_eq_true_of_le hs₂]; rfl
          | true => exact absurd ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩ hNotBoth
      rw [hb']
      rfl

/-- List of all threshold-conjunction grid units `(i, j)` in `[0..N₁] × [0..N₂]`. -/
def gridUnits : Nat → Nat → List (Nat × Nat)
  | 0, N₂ => (steps 0 (N₂ + 1)).map (0, ·)
  | N₁ + 1, N₂ => gridUnits N₁ N₂ ++ (steps 0 (N₂ + 1)).map (N₁ + 1, ·)

theorem total_append {α : Type} (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons a tl ih =>
    show f a + total (tl ++ ys) f = (f a + total tl f) + total ys f
    rw [ih, Nat.add_assoc]

theorem total_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    show f (g a) + total (tl.map g) f = f (g a) + total tl (fun x => f (g x))
    rw [ih]

theorem rowZero_carry {r : Nat → Nat → Nat} {x₂ N₂ : Nat}
    (hx : x₂ ≤ N₂) (rising₂ : ∀ j, j < N₂ → r 0 j ≤ r 0 (j + 1)) :
    let q : Nat → Nat := fun j => cond (Nat.ble (j + 1) x₂) (r 0 (j + 1) - r 0 j) 0
    r 0 0 + total (steps 0 N₂) q = r 0 x₂ := by
  intro q
  have hStop : ∀ k, total (steps 0 (x₂ + k)) q = total (steps 0 x₂) q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hAbove : Nat.ble (x₂ + k + 1) x₂ = false :=
        match hm : Nat.ble (x₂ + k + 1) x₂ with
        | true => absurd (Nat.le_of_ble_eq_true hm)
            (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_right x₂ k) (Nat.lt_succ_self _)))
        | false => rfl
      rw [← Nat.add_assoc x₂ k 1, total_steps_add _ 0 (x₂ + k) 1]
      show total (steps 0 (x₂ + k)) q + (q (0 + (x₂ + k)) + 0) = total (steps 0 x₂) q
      rw [Nat.zero_add, Nat.add_zero]
      show total (steps 0 (x₂ + k)) q + cond (Nat.ble (x₂ + k + 1) x₂) _ 0 = total (steps 0 x₂) q
      rw [hAbove]
      exact ih
  have hAdd : ∀ n, n ≤ x₂ → r 0 0 + total (steps 0 n) q = r 0 n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hLe
      have hPrev := ih (Nat.le_trans (Nat.le_succ n) hLe)
      have hStep : q n = r 0 (n + 1) - r 0 n := by
        show cond (Nat.ble (n + 1) x₂) (r 0 (n + 1) - r 0 n) 0 = r 0 (n + 1) - r 0 n
        rw [Nat.ble_eq_true_of_le hLe]
        rfl
      rw [total_steps_add _ 0 n 1]
      show r 0 0 + (total (steps 0 n) q + (q (0 + n) + 0)) = r 0 (n + 1)
      rw [Nat.zero_add, Nat.add_zero, ← Nat.add_assoc, hPrev, hStep]
      exact Naturals.add_sub_of_le (rising₂ n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans hLe hx)))
  have hN : total (steps 0 N₂) q = total (steps 0 x₂) q := by
    rw [← Naturals.add_sub_of_le hx]
    exact hStop (N₂ - x₂)
  rw [hN]
  exact hAdd x₂ (Nat.le_refl x₂)

theorem rowSucc_carry {r : Nat → Nat → Nat} {i x₂ N₂ : Nat}
    (hx : x₂ ≤ N₂) (hRise : r i 0 ≤ r (i + 1) 0)
    (hSup : ∀ j, j < N₂ → r (i + 1) j + r i (j + 1) ≤ r i j + r (i + 1) (j + 1)) :
    let q : Nat → Nat := fun j => cond (Nat.ble (j + 1) x₂) (mixedDelta r i j) 0
    r i x₂ + ((r (i + 1) 0 - r i 0) + total (steps 0 N₂) q) = r (i + 1) x₂ := by
  intro q
  have hStop : ∀ k, total (steps 0 (x₂ + k)) q = total (steps 0 x₂) q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hAbove : Nat.ble (x₂ + k + 1) x₂ = false :=
        match hm : Nat.ble (x₂ + k + 1) x₂ with
        | true => absurd (Nat.le_of_ble_eq_true hm)
            (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_right x₂ k) (Nat.lt_succ_self _)))
        | false => rfl
      rw [← Nat.add_assoc x₂ k 1, total_steps_add _ 0 (x₂ + k) 1]
      show total (steps 0 (x₂ + k)) q + (q (0 + (x₂ + k)) + 0) = total (steps 0 x₂) q
      rw [Nat.zero_add, Nat.add_zero]
      show total (steps 0 (x₂ + k)) q + cond (Nat.ble (x₂ + k + 1) x₂) _ 0 = total (steps 0 x₂) q
      rw [hAbove]
      exact ih
  have hAdd : ∀ n, n ≤ x₂ →
      r i n + ((r (i + 1) 0 - r i 0) + total (steps 0 n) q) = r (i + 1) n := by
    intro n
    induction n with
    | zero =>
      intro _
      show r i 0 + ((r (i + 1) 0 - r i 0) + 0) = r (i + 1) 0
      rw [Nat.add_zero]
      exact Naturals.add_sub_of_le hRise
    | succ n ih =>
      intro hLe
      have hPrev := ih (Nat.le_trans (Nat.le_succ n) hLe)
      have hStep : q n = mixedDelta r i n := by
        show cond (Nat.ble (n + 1) x₂) (mixedDelta r i n) 0 = mixedDelta r i n
        rw [Nat.ble_eq_true_of_le hLe]
        rfl
      rw [total_steps_add _ 0 n 1]
      show r i (n + 1) + ((r (i + 1) 0 - r i 0) + (total (steps 0 n) q + (q (0 + n) + 0))) =
        r (i + 1) (n + 1)
      rw [Nat.zero_add, Nat.add_zero, hStep]
      have hSupN : r (i + 1) n + r i (n + 1) ≤ r i n + r (i + 1) (n + 1) :=
        hSup n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans hLe hx))
      have hLHS :
          r i (n + 1) + ((r (i + 1) 0 - r i 0) + (total (steps 0 n) q + mixedDelta r i n)) + r i n =
          (r i n + ((r (i + 1) 0 - r i 0) + total (steps 0 n) q)) +
            (r i (n + 1) + mixedDelta r i n) := by
        rw [← Nat.add_assoc (r (i + 1) 0 - r i 0) (total (steps 0 n) q) (mixedDelta r i n),
            ← Nat.add_assoc (r i (n + 1)) ((r (i + 1) 0 - r i 0) + total (steps 0 n) q) (mixedDelta r i n),
            Nat.add_assoc (r i (n + 1) + ((r (i + 1) 0 - r i 0) + total (steps 0 n) q)) (mixedDelta r i n) (r i n),
            Nat.add_comm (mixedDelta r i n) (r i n),
            ← Nat.add_assoc (r i (n + 1) + ((r (i + 1) 0 - r i 0) + total (steps 0 n) q)) (r i n) (mixedDelta r i n),
            Nat.add_comm (r i (n + 1)) ((r (i + 1) 0 - r i 0) + total (steps 0 n) q),
            Nat.add_assoc ((r (i + 1) 0 - r i 0) + total (steps 0 n) q) (r i (n + 1)) (r i n),
            Nat.add_comm (r i (n + 1)) (r i n),
            ← Nat.add_assoc ((r (i + 1) 0 - r i 0) + total (steps 0 n) q) (r i n) (r i (n + 1)),
            Nat.add_comm ((r (i + 1) 0 - r i 0) + total (steps 0 n) q) (r i n),
            Nat.add_assoc (r i n + ((r (i + 1) 0 - r i 0) + total (steps 0 n) q)) (r i (n + 1)) (mixedDelta r i n)]
      have hRHS :
          r (i + 1) n + (r i (n + 1) + mixedDelta r i n) = r (i + 1) (n + 1) + r i n := by
        rw [← Nat.add_assoc (r (i + 1) n) (r i (n + 1)) (mixedDelta r i n)]
        dsimp only [mixedDelta]
        exact Naturals.add_sub_of_le (Nat.add_comm (r i n) (r (i + 1) (n + 1)) ▸ hSupN)
      exact Becoming.add_right_cancel (r i n) ((hLHS.trans (congrArg (· + (r i (n + 1) + mixedDelta r i n)) hPrev)).trans hRHS)
  have hN : total (steps 0 N₂) q = total (steps 0 x₂) q := by
    rw [← Naturals.add_sub_of_le hx]
    exact hStop (N₂ - x₂)
  rw [hN]
  exact hAdd x₂ (Nat.le_refl x₂)

/-- **Constructive 2-Coordinate Carrying Theorem (`MultiCoordLayers.carry`):**
any rising supermodular function `r` on `[0..N₁] × [0..N₂]` is carried exactly across
`gridUnits N₁ N₂` at step `t` for any two distinct `(step, condition)` coordinates
`(s₁, d₁) ≠ (s₂, d₂)` with `s₁ ≤ t` and `s₂ ≤ t`. -/
theorem carry {s₁ s₂ t N₁ N₂ : Nat} {d₁ d₂ c : C}
    (hs₁ : s₁ ≤ t) (hs₂ : s₂ ≤ t) {r : Nat → Nat → Nat} (hRS : RisingSupermodular r N₁ N₂) :
    (law s₁ d₁ s₂ d₂ r).CarriesGiving (gridUnits N₁ N₂) t c
      (fun l => l s₁ d₁ ≤ N₁ ∧ l s₂ d₂ ≤ N₂) (fun l => r (l s₁ d₁) (l s₂ d₂)) := by
  intro l ⟨hx₁, hx₂⟩
  let x₁ := l s₁ d₁
  let x₂ := l s₂ d₂
  have hRowZero : total ((steps 0 (N₂ + 1)).map (0, ·))
      (fun u => (law s₁ d₁ s₂ d₂ r).give t u l c) = r 0 x₂ := by
    rw [total_map]
    change r 0 0 + total (steps 1 N₂) (fun j => (law s₁ d₁ s₂ d₂ r).give t (0, j) l c) = r 0 x₂
    rw [total_steps_succ]
    have hTail : total (steps 0 N₂) (fun j => (law s₁ d₁ s₂ d₂ r).give t (0, j + 1) l c) =
        total (steps 0 N₂) (fun j => cond (Nat.ble (j + 1) x₂) (r 0 (j + 1) - r 0 j) 0) := by
      apply total_congr
      intro j
      show cond (Nat.ble s₂ t && Nat.ble (j + 1) x₂) (r 0 (j + 1) - r 0 j) 0 =
        cond (Nat.ble (j + 1) x₂) (r 0 (j + 1) - r 0 j) 0
      rw [Nat.ble_eq_true_of_le hs₂]
      rfl
    rw [hTail]
    exact rowZero_carry hx₂ (fun j hj => hRS.2.1 0 j (Nat.zero_le N₁) hj)
  have hRowSucc : ∀ k, k < N₁ →
      total ((steps 0 (N₂ + 1)).map (k + 1, ·)) (fun u => (law s₁ d₁ s₂ d₂ r).give t u l c) =
      cond (Nat.ble (k + 1) x₁) ((r (k + 1) 0 - r k 0) +
        total (steps 0 N₂) (fun j => cond (Nat.ble (j + 1) x₂) (mixedDelta r k j) 0)) 0 := by
    intro k _
    rw [total_map]
    change (law s₁ d₁ s₂ d₂ r).give t (k + 1, 0) l c +
      total (steps 1 N₂) (fun j => (law s₁ d₁ s₂ d₂ r).give t (k + 1, j) l c) = _
    rw [total_steps_succ]
    cases hb : Nat.ble (k + 1) x₁ with
    | false =>
      have hHead : (law s₁ d₁ s₂ d₂ r).give t (k + 1, 0) l c = 0 := by
        show cond (Nat.ble s₁ t && Nat.ble (k + 1) x₁) (r (k + 1) 0 - r k 0) 0 = 0
        rw [hb, Bool.and_false]; rfl
      have hZero : total (steps 0 N₂) (fun j => (law s₁ d₁ s₂ d₂ r).give t (k + 1, j + 1) l c) = 0 := by
        apply total_eq_zero
        intro j _
        show cond (Nat.ble s₁ t && Nat.ble s₂ t && Nat.ble (k + 1) x₁ && Nat.ble (j + 1) x₂)
          (mixedDelta r k j) 0 = 0
        rw [hb, Bool.and_false, Bool.false_and]; rfl
      rw [hHead, hZero]
      rfl
    | true =>
      have hHead : (law s₁ d₁ s₂ d₂ r).give t (k + 1, 0) l c = r (k + 1) 0 - r k 0 := by
        show cond (Nat.ble s₁ t && Nat.ble (k + 1) x₁) (r (k + 1) 0 - r k 0) 0 = r (k + 1) 0 - r k 0
        rw [Nat.ble_eq_true_of_le hs₁, hb]; rfl
      have hCongr : total (steps 0 N₂) (fun j => (law s₁ d₁ s₂ d₂ r).give t (k + 1, j + 1) l c) =
          total (steps 0 N₂) (fun j => cond (Nat.ble (j + 1) x₂) (mixedDelta r k j) 0) := by
        apply total_congr
        intro j
        show cond (Nat.ble s₁ t && Nat.ble s₂ t && Nat.ble (k + 1) x₁ && Nat.ble (j + 1) x₂)
          (mixedDelta r k j) 0 = cond (Nat.ble (j + 1) x₂) (mixedDelta r k j) 0
        rw [Nat.ble_eq_true_of_le hs₁, Nat.ble_eq_true_of_le hs₂, hb]
        rfl
      rw [hHead, hCongr]
      rfl
  have hPrefix : ∀ n, n ≤ N₁ →
      total (gridUnits n N₂) (fun u => (law s₁ d₁ s₂ d₂ r).give t u l c) =
      r (if n ≤ x₁ then n else x₁) x₂ := by
    intro n
    induction n with
    | zero =>
      intro _
      show total ((steps 0 (N₂ + 1)).map (0, ·)) _ = r (if 0 ≤ x₁ then 0 else x₁) x₂
      rw [if_pos (Nat.zero_le x₁)]
      exact hRowZero
    | succ k ih =>
      intro hLeN
      have hPrev := ih (Nat.le_trans (Nat.le_succ k) hLeN)
      show total (gridUnits k N₂ ++ (steps 0 (N₂ + 1)).map (k + 1, ·)) _ =
        r (if k + 1 ≤ x₁ then k + 1 else x₁) x₂
      rw [total_append, hPrev, hRowSucc k hLeN]
      cases Nat.decLe (k + 1) x₁ with
      | isTrue hLeX =>
        have hkLeX : k ≤ x₁ := Nat.le_trans (Nat.le_succ k) hLeX
        rw [if_pos hkLeX, if_pos hLeX, Nat.ble_eq_true_of_le hLeX]
        exact rowSucc_carry hx₂ (hRS.1 k 0 hLeN (Nat.zero_le N₂))
          (fun j hj => hRS.2.2 k j hLeN hj)
      | isFalse hNotLeX =>
        have hGt : x₁ < k + 1 := Nat.gt_of_not_le hNotLeX
        have hkGeX : x₁ ≤ k := Nat.le_of_lt_succ hGt
        have hb : Nat.ble (k + 1) x₁ = false :=
          match hm : Nat.ble (k + 1) x₁ with
          | true => absurd (Nat.le_of_ble_eq_true hm) hNotLeX
          | false => rfl
        rw [hb, if_neg hNotLeX]
        cases Nat.decEq k x₁ with
        | isTrue hEq =>
          rw [if_pos (Nat.le_of_eq hEq), hEq]
          rfl
        | isFalse hNe =>
          have hNotK : ¬ (k ≤ x₁) := fun h => hNe (Nat.le_antisymm h hkGeX)
          rw [if_neg hNotK]
          rfl
  rw [hPrefix N₁ (Nat.le_refl N₁)]
  cases Nat.decLe N₁ x₁ with
  | isTrue hLe =>
    have hEq : N₁ = x₁ := Nat.le_antisymm hLe hx₁
    rw [if_pos hLe, hEq]
  | isFalse hNot =>
    rw [if_neg hNot]

end MultiCoordLayers

/-- **Multi-Step & Multi-Condition Extension of `carried_iff_rising` (`carried_multi_step_cond_iff_rising_supermodular`):**
for any two distinct `(step, condition)` coordinates `(s₁, d₁) ≠ (s₂, d₂)` up to `t` (`s₁ ≤ t`, `s₂ ≤ t`),
a response `r (l s₁ d₁) (l s₂ d₂)` up to bounds `(N₁, N₂)` is carried at `t` by a family of formations
needing support up to `t` under a law reading through `thresholdOnly` **if and only if** `r` is rising
in both coordinates AND supermodular on `[0..N₁] × [0..N₂]`. -/
theorem carried_multi_step_cond_iff_rising_supermodular [DecidableEq C]
    (d₁ d₂ c : C) (r : Nat → Nat → Nat) (t s₁ s₂ N₁ N₂ : Nat)
    (hs₁ : s₁ ≤ t) (hs₂ : s₂ ≤ t) (apart : ¬ (s₂ = s₁ ∧ d₂ = d₁)) :
    (∃ (law : ExchangeLaw (Nat × Nat) C) (W : Web (Nat × Nat) C) (us : List (Nat × Nat)),
        law.Through W thresholdOnly (fun _ => false) ∧
        (∀ u, u ∈ us → NeedsSupportUpTo law W t u) ∧
        law.CarriesGiving us t c (fun l => l s₁ d₁ ≤ N₁ ∧ l s₂ d₂ ≤ N₂)
          (fun l => r (l s₁ d₁) (l s₂ d₂))) ↔
      MultiCoordLayers.RisingSupermodular r N₁ N₂ := by
  constructor
  · intro ⟨law, W, us, through, needs, carries⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂ lt₁ le₂
      let l₀ := pairAt s₁ d₁ s₂ d₂ x₁ x₂
      let l₁ := pairAt s₁ d₁ s₂ d₂ (x₁ + 1) x₂
      have in₀ : l₀ s₁ d₁ ≤ N₁ ∧ l₀ s₂ d₂ ≤ N₂ :=
        ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst s₁ d₁ s₂ d₂ x₁ x₂)) (Nat.le_of_lt lt₁),
         Nat.le_trans (Nat.le_of_eq (pairAt_snd s₁ d₁ s₂ d₂ apart x₁ x₂)) le₂⟩
      have in₁ : l₁ s₁ d₁ ≤ N₁ ∧ l₁ s₂ d₂ ≤ N₂ :=
        ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst s₁ d₁ s₂ d₂ (x₁ + 1) x₂)) lt₁,
         Nat.le_trans (Nat.le_of_eq (pairAt_snd s₁ d₁ s₂ d₂ apart (x₁ + 1) x₂)) le₂⟩
      have hLe := carried_rises_upTo through (fun _ _ => rfl) needs carries in₀ in₁
        (pairAt_noLower_fst s₁ d₁ s₂ d₂ t x₁ x₂)
      dsimp only [l₀, l₁] at hLe
      rw [pairAt_fst, pairAt_snd _ _ _ _ apart, pairAt_fst, pairAt_snd _ _ _ _ apart] at hLe
      exact hLe
    · intro x₁ x₂ le₁ lt₂
      let l₀ := pairAt s₁ d₁ s₂ d₂ x₁ x₂
      let l₁ := pairAt s₁ d₁ s₂ d₂ x₁ (x₂ + 1)
      have in₀ : l₀ s₁ d₁ ≤ N₁ ∧ l₀ s₂ d₂ ≤ N₂ :=
        ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst s₁ d₁ s₂ d₂ x₁ x₂)) le₁,
         Nat.le_trans (Nat.le_of_eq (pairAt_snd s₁ d₁ s₂ d₂ apart x₁ x₂)) (Nat.le_of_lt lt₂)⟩
      have in₁ : l₁ s₁ d₁ ≤ N₁ ∧ l₁ s₂ d₂ ≤ N₂ :=
        ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst s₁ d₁ s₂ d₂ x₁ (x₂ + 1))) le₁,
         Nat.le_trans (Nat.le_of_eq (pairAt_snd s₁ d₁ s₂ d₂ apart x₁ (x₂ + 1))) lt₂⟩
      have hLe := carried_rises_upTo through (fun _ _ => rfl) needs carries in₀ in₁
        (pairAt_noLower_snd s₁ d₁ s₂ d₂ t x₁ x₂)
      dsimp only [l₀, l₁] at hLe
      rw [pairAt_fst, pairAt_snd _ _ _ _ apart, pairAt_fst, pairAt_snd _ _ _ _ apart] at hLe
      exact hLe
    · intro x₁ x₂ lt₁ lt₂
      exact carried_two_coord_supermodular through (fun _ _ => rfl) needs carries apart lt₁ lt₂
  · intro hRS
    exact ⟨MultiCoordLayers.law s₁ d₁ s₂ d₂ r, MultiCoordLayers.web s₁ d₁ s₂ d₂,
      MultiCoordLayers.gridUnits N₁ N₂,
      MultiCoordLayers.law_through s₁ d₁ s₂ d₂ apart r _,
      fun u _ => MultiCoordLayers.law_needsSupportUpTo hs₁ hs₂ apart r u,
      MultiCoordLayers.carry hs₁ hs₂ hRS⟩

/-- **Same-Step Two-Condition Extension (`carried_two_conds_at_step_iff`):**
at the exchange step `t` itself (`s₁ = s₂ = t`, `d₁ ≠ d₂`), dependence alone with `NeedsSupportAt`
carries `r (l t d₁) (l t d₂)` iff `RisingSupermodular r N₁ N₂`. -/
theorem carried_two_conds_at_step_iff [DecidableEq C]
    (d₁ d₂ c : C) (r : Nat → Nat → Nat) (t N₁ N₂ : Nat) (hNe : d₂ ≠ d₁) :
    (∃ (law : ExchangeLaw (Nat × Nat) C) (W : Web (Nat × Nat) C) (us : List (Nat × Nat)),
        law.Through W thresholdOnly (fun _ => false) ∧
        (∀ u, u ∈ us → law.NeedsSupportAt W t u) ∧
        law.CarriesGiving us t c (fun l => l t d₁ ≤ N₁ ∧ l t d₂ ≤ N₂)
          (fun l => r (l t d₁) (l t d₂))) ↔
      MultiCoordLayers.RisingSupermodular r N₁ N₂ := by
  have apart : ¬ (t = t ∧ d₂ = d₁) := fun ⟨_, hd⟩ => hNe hd
  constructor
  · intro ⟨law, W, us, through, needs, carries⟩
    -- At step `t`, `NeedsSupportAt W t` together with histories constant before `t`
    -- yields monotonicity and supermodularity via `through.carried_rises` and `NoLowerAt`.
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂ lt₁ le₂
      let l₀ := pairAt t d₁ t d₂ x₁ x₂
      let l₁ := pairAt t d₁ t d₂ (x₁ + 1) x₂
      have in₀ : l₀ t d₁ ≤ N₁ ∧ l₀ t d₂ ≤ N₂ :=
        ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst t d₁ t d₂ x₁ x₂)) (Nat.le_of_lt lt₁),
         Nat.le_trans (Nat.le_of_eq (pairAt_snd t d₁ t d₂ apart x₁ x₂)) le₂⟩
      have in₁ : l₁ t d₁ ≤ N₁ ∧ l₁ t d₂ ≤ N₂ :=
        ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst t d₁ t d₂ (x₁ + 1) x₂)) lt₁,
         Nat.le_trans (Nat.le_of_eq (pairAt_snd t d₁ t d₂ apart (x₁ + 1) x₂)) le₂⟩
      have noLow : NoLowerAt t l₀ l₁ :=
        ⟨fun s hLt e => by
          have hNeS : s ≠ t := Nat.ne_of_lt hLt
          have hNotP : ¬ (s = t ∧ e = d₁) := fun h => hNeS h.1
          show pairAt t d₁ t d₂ x₁ x₂ s e = pairAt t d₁ t d₂ (x₁ + 1) x₂ s e
          dsimp only [pairAt]
          rw [if_neg hNotP, if_neg hNotP],
         fun e => pairAt_noLower_fst t d₁ t d₂ t x₁ x₂ t (Nat.le_refl t) e⟩
      have hLe := through.carried_rises (fun _ _ => rfl) needs carries in₀ in₁ noLow
      dsimp only [l₀, l₁] at hLe
      rw [pairAt_fst, pairAt_snd _ _ _ _ apart, pairAt_fst, pairAt_snd _ _ _ _ apart] at hLe
      exact hLe
    · intro x₁ x₂ le₁ lt₂
      let l₀ := pairAt t d₁ t d₂ x₁ x₂
      let l₁ := pairAt t d₁ t d₂ x₁ (x₂ + 1)
      have in₀ : l₀ t d₁ ≤ N₁ ∧ l₀ t d₂ ≤ N₂ :=
        ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst t d₁ t d₂ x₁ x₂)) le₁,
         Nat.le_trans (Nat.le_of_eq (pairAt_snd t d₁ t d₂ apart x₁ x₂)) (Nat.le_of_lt lt₂)⟩
      have in₁ : l₁ t d₁ ≤ N₁ ∧ l₁ t d₂ ≤ N₂ :=
        ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst t d₁ t d₂ x₁ (x₂ + 1))) le₁,
         Nat.le_trans (Nat.le_of_eq (pairAt_snd t d₁ t d₂ apart x₁ (x₂ + 1))) lt₂⟩
      have noLow : NoLowerAt t l₀ l₁ :=
        ⟨fun s hLt e => by
          have hNeS : s ≠ t := Nat.ne_of_lt hLt
          have hNotP1 : ¬ (s = t ∧ e = d₁) := fun h => hNeS h.1
          have hNotP2 : ¬ (s = t ∧ e = d₂) := fun h => hNeS h.1
          show pairAt t d₁ t d₂ x₁ x₂ s e = pairAt t d₁ t d₂ x₁ (x₂ + 1) s e
          dsimp only [pairAt]
          rw [if_neg hNotP1, if_neg hNotP1, if_neg hNotP2, if_neg hNotP2],
         fun e => pairAt_noLower_snd t d₁ t d₂ t x₁ x₂ t (Nat.le_refl t) e⟩
      have hLe := through.carried_rises (fun _ _ => rfl) needs carries in₀ in₁ noLow
      dsimp only [l₀, l₁] at hLe
      rw [pairAt_fst, pairAt_snd _ _ _ _ apart, pairAt_fst, pairAt_snd _ _ _ _ apart] at hLe
      exact hLe
    · intro x₁ x₂ lt₁ lt₂
      -- At `t`, `pairAt t d₁ t d₂` is identically `0` at every `s < t`, so `W.AlikeThroughUpTo`
      -- agrees at all `s < t`, reducing `NeedsSupportAt W t` to `NeedsSupportUpTo` on `pairAt`.
      let l00 := pairAt t d₁ t d₂ x₁ x₂
      let l10 := pairAt t d₁ t d₂ (x₁ + 1) x₂
      let l01 := pairAt t d₁ t d₂ x₁ (x₂ + 1)
      let l11 := pairAt t d₁ t d₂ (x₁ + 1) (x₂ + 1)
      have hSameBefore : ∀ a b c' d' s, s < t → ∀ e, pairAt t d₁ t d₂ a b s e = pairAt t d₁ t d₂ c' d' s e := by
        intro a b c' d' s hLt e
        have hNeS : s ≠ t := Nat.ne_of_lt hLt
        dsimp only [pairAt]
        rw [if_neg fun h => hNeS h.1, if_neg fun h => hNeS h.1,
            if_neg fun h => hNeS h.1, if_neg fun h => hNeS h.1]
      have hUnit : ∀ u ∈ us,
          law.give t u l10 c + law.give t u l01 c ≤ law.give t u l00 c + law.give t u l11 c := by
        intro u _
        let A (l : Nat → C → Nat) : Prop := W.Admits (l t) t u
        have hAlike : ∀ a b c' d', A (pairAt t d₁ t d₂ a b) →
            (∀ e, pairAt t d₁ t d₂ a b t e ≤ pairAt t d₁ t d₂ c' d' t e) →
            law.give t u (pairAt t d₁ t d₂ a b) c = law.give t u (pairAt t d₁ t d₂ c' d') c := by
          intro a b c' d' hA hLe
          refine ((through u rfl t (pairAt t d₁ t d₂ a b) (pairAt t d₁ t d₂ c' d') fun s hs => ?_) c).2
          cases Nat.lt_or_eq_of_le hs with
          | inl hLt =>
            exact Web.alikeThrough_of_levels (hSameBefore a b c' d' s hLt)
          | inr hEq =>
            subst hEq
            exact ⟨⟨fun _ => Web.Admits.mono hLe hA, fun _ => hA⟩, fun _ never => False.elim never⟩
        have hZero : ∀ l, ¬ A l → law.give t u l c = 0 := fun l hNo => (needs u ‹_› l hNo c).2
        exact Decidable.of_not_not fun hFail =>
          (fun em10 : ¬¬ (A l10 ∨ ¬ A l10) => em10 fun c10 =>
            (fun em01 : ¬¬ (A l01 ∨ ¬ A l01) => em01 fun c01 =>
              match c10, c01 with
              | .inr hN10, .inr hN01 =>
                hFail (Nat.le_trans
                  (Nat.le_of_eq (congr (congrArg (· + ·) (hZero l10 hN10)) (hZero l01 hN01)))
                  (Nat.zero_le _))
              | .inl hA10, .inr hN01 =>
                have hEq : law.give t u l10 c = law.give t u l11 c :=
                  hAlike (x₁ + 1) x₂ (x₁ + 1) (x₂ + 1) hA10
                    (fun e => pairAt_noLower_snd t d₁ t d₂ t (x₁ + 1) x₂ t (Nat.le_refl t) e)
                hFail (Nat.le_trans
                  (Nat.le_of_eq (congrArg (· + law.give t u l01 c) hEq |>.trans
                    (congrArg (law.give t u l11 c + ·) (hZero l01 hN01))))
                  (Nat.le_add_left _ _))
              | .inr hN10, .inl hA01 =>
                have hEq : law.give t u l01 c = law.give t u l11 c :=
                  hAlike x₁ (x₂ + 1) (x₁ + 1) (x₂ + 1) hA01
                    (fun e => pairAt_noLower_fst t d₁ t d₂ t x₁ (x₂ + 1) t (Nat.le_refl t) e)
                hFail (Nat.le_trans
                  (Nat.le_of_eq ((congrArg (· + law.give t u l01 c) (hZero l10 hN10)).trans
                    ((Nat.zero_add _).trans hEq)))
                  (Nat.le_add_left _ _))
              | .inl hA10, .inl hA01 =>
                have hA00 : A l00 := by
                  intro e hReq
                  cases he : decide (e = d₁) with
                  | true =>
                    have heq : e = d₁ := of_decide_eq_true he
                    have hN := hA01 e hReq
                    have hE : l01 t e = l00 t e := by
                      have hp : t = t ∧ e = d₁ := ⟨rfl, heq⟩
                      show pairAt t d₁ t d₂ x₁ (x₂ + 1) t e = pairAt t d₁ t d₂ x₁ x₂ t e
                      dsimp only [pairAt]
                      rw [if_pos hp, if_pos hp]
                    exact Nat.le_trans hN (Nat.le_of_eq hE)
                  | false =>
                    have hne : e ≠ d₁ := of_decide_eq_false he
                    have hN := hA10 e hReq
                    have hE : l10 t e = l00 t e := by
                      have hnp : ¬ (t = t ∧ e = d₁) := fun p => hne p.2
                      show pairAt t d₁ t d₂ (x₁ + 1) x₂ t e = pairAt t d₁ t d₂ x₁ x₂ t e
                      dsimp only [pairAt]
                      rw [if_neg hnp, if_neg hnp]
                    exact Nat.le_trans hN (Nat.le_of_eq hE)
                have hEq10 := hAlike x₁ x₂ (x₁ + 1) x₂ hA00
                  (fun e => pairAt_noLower_fst t d₁ t d₂ t x₁ x₂ t (Nat.le_refl t) e)
                have hEq01 := hAlike x₁ x₂ x₁ (x₂ + 1) hA00
                  (fun e => pairAt_noLower_snd t d₁ t d₂ t x₁ x₂ t (Nat.le_refl t) e)
                have hEq11 := hEq10.trans (hAlike (x₁ + 1) x₂ (x₁ + 1) (x₂ + 1) hA10
                  (fun e => pairAt_noLower_snd t d₁ t d₂ t (x₁ + 1) x₂ t (Nat.le_refl t) e))
                hFail (Nat.le_of_eq (congr (congrArg (· + ·) hEq10.symm) hEq01.symm |>.trans
                  (congrArg (law.give t u l00 c + ·) hEq11))))
            fun n => n (.inr fun a => n (.inl a)))
            fun n => n (.inr fun a => n (.inl a))
      have in00 : l00 t d₁ ≤ N₁ ∧ l00 t d₂ ≤ N₂ :=
        ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst t d₁ t d₂ x₁ x₂)) (Nat.le_of_lt lt₁),
         Nat.le_trans (Nat.le_of_eq (pairAt_snd t d₁ t d₂ apart x₁ x₂)) (Nat.le_of_lt lt₂)⟩
      have in10 : l10 t d₁ ≤ N₁ ∧ l10 t d₂ ≤ N₂ :=
        ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst t d₁ t d₂ (x₁ + 1) x₂)) lt₁,
         Nat.le_trans (Nat.le_of_eq (pairAt_snd t d₁ t d₂ apart (x₁ + 1) x₂)) (Nat.le_of_lt lt₂)⟩
      have in01 : l01 t d₁ ≤ N₁ ∧ l01 t d₂ ≤ N₂ :=
        ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst t d₁ t d₂ x₁ (x₂ + 1))) (Nat.le_of_lt lt₁),
         Nat.le_trans (Nat.le_of_eq (pairAt_snd t d₁ t d₂ apart x₁ (x₂ + 1))) lt₂⟩
      have in11 : l11 t d₁ ≤ N₁ ∧ l11 t d₂ ≤ N₂ :=
        ⟨Nat.le_trans (Nat.le_of_eq (pairAt_fst t d₁ t d₂ (x₁ + 1) (x₂ + 1))) lt₁,
         Nat.le_trans (Nat.le_of_eq (pairAt_snd t d₁ t d₂ apart (x₁ + 1) (x₂ + 1))) lt₂⟩
      have hSum := total_add_le us
        (fun u => law.give t u l10 c) (fun u => law.give t u l01 c)
        (fun u => law.give t u l00 c) (fun u => law.give t u l11 c) hUnit
      rw [carries l10 in10, carries l01 in01, carries l00 in00, carries l11 in11] at hSum
      dsimp only [l00, l10, l01, l11] at hSum
      rw [pairAt_fst, pairAt_snd _ _ _ _ apart,
          pairAt_fst, pairAt_snd _ _ _ _ apart,
          pairAt_fst, pairAt_snd _ _ _ _ apart,
          pairAt_fst, pairAt_snd _ _ _ _ apart] at hSum
      exact hSum
  · intro hRS
    exact ⟨MultiCoordLayers.law t d₁ t d₂ r, MultiCoordLayers.web t d₁ t d₂,
      MultiCoordLayers.gridUnits N₁ N₂,
      MultiCoordLayers.law_through t d₁ t d₂ apart r _,
      fun u _ => needsSupportAt_of_upTo
        (MultiCoordLayers.law_needsSupportUpTo (Nat.le_refl t) (Nat.le_refl t) apart r u),
      MultiCoordLayers.carry (Nat.le_refl t) (Nat.le_refl t) hRS⟩

/-! ### Arbitrary Finite Multi-Step / Multi-Condition Conjunctive Layer Carrying (`MultiListLayers`) -/

namespace MultiListLayers

/-- A conjunctive threshold clause: list of `(step, condition, threshold)` requirements with weight. -/
structure Clause (C : Type) where
  reqs : List (Nat × C × Nat)
  weight : Nat

/-- Boolean satisfaction of a clause at history `l` up to step `t'`. -/
def Clause.satisfiedBool {C : Type} (cl : Clause C) (t' : Nat) (l : Nat → C → Nat) : Bool :=
  cl.reqs.all fun (s, d, thr) => Nat.ble s t' && Nat.ble thr (l s d)

/-- Target weighted sum of conjunctive clauses. -/
def evalClauses {C : Type} (clauses : List (Clause C)) (t : Nat) (l : Nat → C → Nat) : Nat :=
  total clauses fun cl => bif cl.satisfiedBool t l then cl.weight else 0

/-- Web where each clause `cl` requires every `(s, d, thr)` in `cl.reqs`, taking the max
threshold required at `(s, c)`. -/
def web {C : Type} [DecidableEq C] : Web (Clause C) C where
  level := fun _ _ => 0
  active := fun _ _ => True
  requires := fun s cl c => ∃ thr, (s, c, thr) ∈ cl.reqs
  need := fun s cl c =>
    CoreHelpers.foldNatMax cl.reqs fun item =>
      if item.1 = s ∧ item.2.1 = c then item.2.2 else 0
  draws := fun _ _ _ => False

/-- Exchange law for a finite list of multi-step conjunctive clauses. -/
def law {C : Type} : ExchangeLaw (Clause C) C where
  take := fun _ _ _ _ => 0
  give := fun t cl l _ => bif cl.satisfiedBool t l then cl.weight else 0

theorem boolAnd_eq_true_iff : ∀ a b : Bool, (a && b) = true ↔ a = true ∧ b = true
  | true, true => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | false, _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.2⟩

theorem satisfiedBool_iff_all [DecidableEq C] (cl : Clause C) (t : Nat) (l : Nat → C → Nat) :
    cl.satisfiedBool t l = true ↔ ∀ s d thr, (s, d, thr) ∈ cl.reqs → s ≤ t ∧ thr ≤ l s d := by
  dsimp only [Clause.satisfiedBool]
  have hAll : ∀ (rs : List (Nat × C × Nat)),
      rs.all (fun (s, d, thr) => Nat.ble s t && Nat.ble thr (l s d)) = true ↔
      ∀ s d thr, (s, d, thr) ∈ rs → s ≤ t ∧ thr ≤ l s d := by
    intro rs
    induction rs with
    | nil =>
      constructor
      · intro _ _ _ _ mem
        exact absurd mem ListTests.not_mem_nil
      · intro _; rfl
    | cons a tl ih =>
      rcases a with ⟨s, d, thr⟩
      show (Nat.ble s t && Nat.ble thr (l s d) &&
          tl.all (fun (s, d, thr) => Nat.ble s t && Nat.ble thr (l s d))) = true ↔
        ∀ s' d' thr', (s', d', thr') ∈ (s, d, thr) :: tl → s' ≤ t ∧ thr' ≤ l s' d'
      constructor
      · intro hB s' d' thr' mem
        have hAnd := (boolAnd_eq_true_iff (Nat.ble s t && Nat.ble thr (l s d))
          (tl.all fun (s, d, thr) => Nat.ble s t && Nat.ble thr (l s d))).mp hB
        have hHead := Becoming.ble_and_iff.mp hAnd.1
        cases mem with
        | head _ => exact hHead
        | tail _ m => exact (ih.mp hAnd.2) s' d' thr' m
      · intro hAllMem
        have hHead := hAllMem s d thr (.head tl)
        have hTail := ih.mpr fun s' d' thr' m => hAllMem s' d' thr' (.tail _ m)
        exact (boolAnd_eq_true_iff (Nat.ble s t && Nat.ble thr (l s d))
          (tl.all fun (s, d, thr) => Nat.ble s t && Nat.ble thr (l s d))).mpr
          ⟨Becoming.ble_and_iff.mpr hHead, hTail⟩
  exact hAll cl.reqs

theorem admitted_upTo_iff_reqs [DecidableEq C] (cl : Clause C) (t : Nat) (l : Nat → C → Nat) :
    (∀ s, s ≤ t → (web (C := C)).Admits (l s) s cl) ↔
      ∀ s d thr, (s, d, thr) ∈ cl.reqs → s ≤ t → thr ≤ l s d := by
  constructor
  · intro hAdm s d thr mem hs
    have h1 := hAdm s hs d ⟨thr, mem⟩
    have h2 : thr ≤ (web (C := C)).need s cl d := by
      show thr ≤ CoreHelpers.foldNatMax cl.reqs (fun item =>
        if item.1 = s ∧ item.2.1 = d then item.2.2 else 0)
      have hMax := CoreHelpers.le_foldNatMax_of_mem
        (f := fun item : Nat × C × Nat => if item.1 = s ∧ item.2.1 = d then item.2.2 else 0) mem
      exact Nat.le_trans (Nat.le_of_eq (if_pos ⟨rfl, rfl⟩).symm) hMax
    exact Nat.le_trans h2 h1
  · intro hReqs s hs c ⟨_, mem⟩
    show CoreHelpers.foldNatMax cl.reqs
        (fun item => if item.1 = s ∧ item.2.1 = c then item.2.2 else 0) ≤ l s c
    apply CoreHelpers.foldNatMax_le_of_all
    intro ⟨s', c', thr'⟩ mem'
    cases dec : decide (s' = s ∧ c' = c) with
    | false =>
      have hNe : ¬ (s' = s ∧ c' = c) := of_decide_eq_false dec
      rw [if_neg hNe]
      exact Nat.zero_le _
    | true =>
      have hEq := of_decide_eq_true dec
      rw [if_pos hEq]
      have h1 : s' = s := hEq.1
      have h2 : c' = c := hEq.2
      subst h1; subst h2
      exact hReqs s' c' thr' mem' hs

theorem law_through [DecidableEq C] (part : Clause C → Bool) :
    (law (C := C)).Through (web (C := C)) thresholdOnly part := by
  intro cl _ t l l' alike c
  refine ⟨rfl, ?_⟩
  have hIff : cl.satisfiedBool t l = true ↔ cl.satisfiedBool t l' = true := by
    constructor
    · intro hSat
      have hReqs := (satisfiedBool_iff_all cl t l).mp hSat
      have hAdm : ∀ s, s ≤ t → (web (C := C)).Admits (l s) s cl :=
        (admitted_upTo_iff_reqs cl t l).mpr fun s d thr mem _ => (hReqs s d thr mem).2
      have hAdm' : ∀ s, s ≤ t → (web (C := C)).Admits (l' s) s cl :=
        fun s hs => (alike s hs).1.mp (hAdm s hs)
      have hReqs' := (admitted_upTo_iff_reqs cl t l').mp hAdm'
      exact (satisfiedBool_iff_all cl t l').mpr fun s d thr mem =>
        ⟨(hReqs s d thr mem).1, hReqs' s d thr mem (hReqs s d thr mem).1⟩
    · intro hSat'
      have hReqs' := (satisfiedBool_iff_all cl t l').mp hSat'
      have hAdm' : ∀ s, s ≤ t → (web (C := C)).Admits (l' s) s cl :=
        (admitted_upTo_iff_reqs cl t l').mpr fun s d thr mem _ => (hReqs' s d thr mem).2
      have hAdm : ∀ s, s ≤ t → (web (C := C)).Admits (l s) s cl :=
        fun s hs => (alike s hs).1.mpr (hAdm' s hs)
      have hReqs := (admitted_upTo_iff_reqs cl t l).mp hAdm
      exact (satisfiedBool_iff_all cl t l).mpr fun s d thr mem =>
        ⟨(hReqs' s d thr mem).1, hReqs s d thr mem (hReqs' s d thr mem).1⟩
  exact congrArg (fun b => cond b cl.weight 0) (bool_eq_of_iff hIff)

theorem law_needsSupportUpTo [DecidableEq C] (t : Nat) (cl : Clause C) :
    NeedsSupportUpTo (law (C := C)) (web (C := C)) t cl := by
  intro l ⟨s, hs, unadmitted⟩ c
  refine ⟨rfl, ?_⟩
  have hNotSat : cl.satisfiedBool t l = false := by
    cases hSat : cl.satisfiedBool t l with
    | false => rfl
    | true =>
      have hReqs := (satisfiedBool_iff_all cl t l).mp hSat
      have hAdm := (admitted_upTo_iff_reqs cl t l).mpr fun s' d thr mem _ => (hReqs s' d thr mem).2
      exact absurd (hAdm s hs) unadmitted
  show cond (cl.satisfiedBool t l) cl.weight 0 = 0
  rw [hNotSat]
  rfl

/-- **Arbitrary-Arity Conjunctive Multi-Step / Multi-Condition Layer Carrying:**
any weighted sum of multi-step conjunctive threshold clauses `clauses` is carried at step `t`
by `MultiListLayers.law` with `NeedsSupportUpTo` under `Through (web) thresholdOnly`. -/
theorem carry_conjunctive_sum [DecidableEq C] (clauses : List (Clause C)) (t : Nat) (c : C) :
    (law (C := C)).Through (web (C := C)) thresholdOnly (fun _ => false) ∧
    (∀ cl, cl ∈ clauses → NeedsSupportUpTo (law (C := C)) (web (C := C)) t cl) ∧
    (law (C := C)).CarriesGiving clauses t c (fun _ => True) (evalClauses clauses t) :=
  ⟨law_through _, fun cl _ => law_needsSupportUpTo t cl, fun _ _ => rfl⟩

end MultiListLayers

/-! ### Sharp Walls: Disjunctive Non-Carryability & Multi-Condition Confounding -/

/-- **Supermodularity Wall (`disjunctive_response_not_carried`):**
the monotone disjunctive threshold response `r x₁ x₂ := cond (Nat.ble 1 x₁ || Nat.ble 1 x₂) 1 0`
is rising in both coordinates on `[0..1] × [0..1]`, yet NO family of threshold-dependent
formations needing support up to `t` under `Through W thresholdOnly` can carry it. -/
theorem disjunctive_response_not_carried [DecidableEq C]
    (d₁ d₂ c : C) (t s₁ s₂ : Nat) (hs₁ : s₁ ≤ t) (hs₂ : s₂ ≤ t) (apart : ¬ (s₂ = s₁ ∧ d₂ = d₁)) :
    let r : Nat → Nat → Nat := fun x₁ x₂ => cond (Nat.ble 1 x₁ || Nat.ble 1 x₂) 1 0
    (∀ x₁ x₂, x₁ < 1 → x₂ ≤ 1 → r x₁ x₂ ≤ r (x₁ + 1) x₂) ∧
    (∀ x₁ x₂, x₁ ≤ 1 → x₂ < 1 → r x₁ x₂ ≤ r x₁ (x₂ + 1)) ∧
    ¬ ∃ (law : ExchangeLaw (Nat × Nat) C) (W : Web (Nat × Nat) C) (us : List (Nat × Nat)),
        law.Through W thresholdOnly (fun _ => false) ∧
        (∀ u, u ∈ us → NeedsSupportUpTo law W t u) ∧
        law.CarriesGiving us t c (fun l => l s₁ d₁ ≤ 1 ∧ l s₂ d₂ ≤ 1)
          (fun l => r (l s₁ d₁) (l s₂ d₂)) := by
  intro r
  refine ⟨?_, ?_, ?_⟩
  · intro x₁ x₂ hLt hLe
    cases x₁ with
    | zero =>
      cases x₂ with
      | zero => exact Nat.zero_le 1
      | succ k =>
        cases k with
        | zero => exact Nat.le_refl 1
        | succ m => exact absurd hLe (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.succ_pos m)))
    | succ _ => exact absurd hLt (Nat.not_lt_of_ge (Nat.succ_pos _))
  · intro x₁ x₂ hLe hLt
    cases x₂ with
    | zero =>
      cases x₁ with
      | zero => exact Nat.zero_le 1
      | succ k =>
        cases k with
        | zero => exact Nat.le_refl 1
        | succ m => exact absurd hLe (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.succ_pos m)))
    | succ _ => exact absurd hLt (Nat.not_lt_of_ge (Nat.succ_pos _))
  · intro hCar
    have hRS := (carried_multi_step_cond_iff_rising_supermodular d₁ d₂ c r t s₁ s₂ 1 1 hs₁ hs₂ apart).mp hCar
    have hSup := hRS.2.2 0 0 Nat.one_pos Nat.one_pos
    exact absurd hSup (show ¬ (1 + 1 ≤ 0 + 1) by decide)

/-- **Multi-Condition Confounding Wall (`multi_condition_confounding_wall`):**
aggregating two distinct conditions `d₁ ≠ d₂` into a confounded sum `agg l := l t d₁ + l t d₂`
merges `(1, 0)` and `(0, 1)` while splitting asymmetric target `Target l := 1 ≤ l t d₁`,
refuting every `agg`-factored classifier (`Becoming.Kernel.Modal.agree_refutes_closed_cert`)
and every `agg`-factored typed judge (`Becoming.Kernel.Modal.merged_refutes_judge`). -/
theorem multi_condition_confounding_wall [DecidableEq C]
    {d₁ d₂ : C} (hNe : d₂ ≠ d₁) (t : Nat) :
    let agg : (Nat → C → Nat) → Nat := fun l => l t d₁ + l t d₂
    let Target : (Nat → C → Nat) → Prop := fun l => 1 ≤ l t d₁
    let l₁ := pairAt t d₁ t d₂ 1 0
    let l₂ := pairAt t d₁ t d₂ 0 1
    agg l₁ = agg l₂ ∧ Target l₁ ∧ ¬ Target l₂ ∧
    (∀ cert : (Nat → C → Nat) → Prop,
      Closed (fun a b => agg a = agg b) cert →
      ¬ ((∀ l, Target l → cert l) ∧ (∀ l, cert l → Target l))) := by
  intro agg Target l₁ l₂
  have apart : ¬ (t = t ∧ d₂ = d₁) := fun ⟨_, hd⟩ => hNe hd
  have hAgg : agg l₁ = agg l₂ := by
    dsimp only [agg, l₁, l₂]
    rw [pairAt_fst, pairAt_snd _ _ _ _ apart, pairAt_fst, pairAt_snd _ _ _ _ apart]
  have hYes : Target l₁ := by
    dsimp only [Target, l₁]
    rw [pairAt_fst]
    exact Nat.le_refl 1
  have hNo : ¬ Target l₂ := by
    dsimp only [Target, l₂]
    rw [pairAt_fst]
    exact Nat.not_succ_le_zero 0
  refine ⟨hAgg, hYes, hNo, fun cert hClosed => ?_⟩
  exact (agree_refutes_closed_cert
    (Agree := fun a b => agg a = agg b) (PropU := Target)
    hAgg hYes hNo cert hClosed).2.2

end MultiLevelCarrying

end ReturningPersistenceAndMultiLevel

end EvaluativeLegitimacy

