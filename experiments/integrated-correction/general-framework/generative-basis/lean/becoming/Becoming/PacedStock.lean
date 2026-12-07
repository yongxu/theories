import Becoming.Pace
import Becoming.Sampling
import Becoming.Granularity
import Becoming.Viability
import Becoming.JointKeeping
import Becoming.WayStepCore
import Becoming.MultiScaleViability
import Becoming.CoreHelpers
import Becoming.Diagonal

/-!
# PacedStock: fine-step stock/unit dynamics under coarse rule cadences

Milestone 1A, 23 November 2026.

This module joins fine-step unit/stock dynamics (`Becoming.LineOnAStock`, `Becoming.RegimeMargin`)
with coarse rule-update cadences (`Becoming.Pace`, `Becoming.Sampling`) and intra-span block
guards (`Becoming.Granularity.Frame.blocks`, `Becoming.Viability`, `Becoming.JointKeeping`),
proving the Pace–Margin Sandwich.

* **Pillar 1 (`StockState`, `fineStep`, `ReadAtSpanEnd`, `pacedCourse`, `paced_held_on_span`,
  `paced_block_transition`).** Between reading steps at span ends `σ (j + 1) - 1`, the rule stays
  fixed at `(pacedCourse ... c (σ j)).2`, and the stock/unit state evolves as the `LineOnAStock`
  orbit under that held rule. At `σ (j + 1)` the state advances by `σ (j + 1) - σ j` fine steps
  and the rule updates by `h` from the pre-boundary state at `σ (j + 1) - 1`.
* **Pillar 2 (`CoveredByBlocks`, `SpanGuard`, `blocks_kernel_iff_fine_kernel`,
  `blocks_certificate_to_fine_kernel`, `blocks_keepable_to_fine_*`,
  `slack_certifies_fine_kernel`, `slack_iff_of_drop_realized`, `SlackShortWitness`).**
  Intra-span viability of a fine guard matches block-level viability of `SpanGuard` under
  `CoveredByBlocks`. Because `Trace` is in `Prop` while `Run` carries `Type`-level state trajectories,
  constructive transport of `Keepable` without `Classical.choice` is stated for deterministic step
  laws (`blocks_keepable_to_fine_of_map`), singleton blocks (`blocks_keepable_to_fine_of_singleton`),
  and general processes under an explicit countable/dependent choice premise
  (`blocks_keepable_to_fine_of_choice`, `blocks_keepable_to_fine_of_dc`). Under a per-step drop
  bound along reachable fine transitions, an intra-span slack `stepDrop * (L - 1)` above `thr` at
  block boundaries certifies `Kernel` of `thr ≤ stock` everywhere; `SlackShortWitness` demonstrates
  that block-boundary `Kernel` and `Keepable` at `([true], 5)` both fail on the fine process,
  while `([true], 6)` is certified by `slack_certifies_fine_kernel`.
* **Pillar 3 (`UpperDraw`, `LowerDrawWhileMet`, `line_envelope`,
  `pace_margin_feasibility_window`, `pace_margin_feasibility_window_exact`,
  `unrecoverable_cadence_impossibility`, `coupled_two_rule_impossibility`, `SandwichWitness`).**
  `line_envelope` bounds `LineOnAStock` stock levels from below (under `UpperDraw`, needing no
  monotonicity of `giving`) and from above (under `AtMost` and `LowerDrawWhileMet`). For
  `2N - 1 ≤ L` and initial buffer `H₂ + y₂ + H₁ * (L + 1) ≤ x₀ ≤ hi` (plus either
  `H₂ + H₂ + y₂ ≤ hi` when safe draw closure gives `taken ≤ H₂`, or exact draw `taken = H₂`),
  `pace_margin_feasibility_window` guarantees survival for all `t ≥ L + 1`. Conversely, when
  `x₀ < (H₂ + y₂) + (H₁ - Y) * (2N - 1)`, `unrecoverable_cadence_impossibility` and
  `coupled_two_rule_impossibility` prove the Pace–Margin Sandwich: short cadences `L < 2N - 1`
  cannot distinguish the two `N`-state `lassoStep` rules across `span σ 0`, while long cadences
  `2N - 1 ≤ L` cannot rescue the bad start by switching to `g_safe` at `σ 1 = L`.

Every declaration compiles from Lean's prelude alone with an empty axiom report (`0` axioms,
`0` `sorry`).
-/

namespace Becoming
namespace PacedStock

open Generative

universe u v v' w

/-! ## Arithmetic helpers (prelude-only, empty axiom report) -/

/-! ## Pillar 1: Fine-step stock/unit evolution under coarse rule cadence -/

/-- State of a fast subsystem coupled with a `LineOnAStock` way-and-level configuration. -/
abbrev StockState (A U : Type) : Type := A × (List U × Nat)

/-- One fine step of the coupled state under rule `g`: the subsystem `A` steps by `fA` and
the stock/unit state steps by `LineOnAStock.step` under `kids g`. -/
def fineStep {A U R : Type}
    (fA : A → R → A) (need : U → Nat) (kids : R → U → List U)
    (giving : Nat → Nat) (use : U → Nat)
    (s : StockState A U) (g : R) : StockState A U :=
  (fA s.1 g, LineOnAStock.step need (kids g) giving use s.2)

/-- Reading cadence aligned with the end of every sampling span `span σ j`:
within `σ j ≤ t < σ (j + 1)`, `reads t = true` holds iff `t + 1 = σ (j + 1)`. -/
def ReadAtSpanEnd (σ : Nat → Nat) (reads : Nat → Bool) : Prop :=
  ∀ j t, σ j ≤ t → t < σ (j + 1) → (reads t = true ↔ t + 1 = σ (j + 1))

/-- The paced coupled course under `fineStep`, rule update `h`, and reading schedule `reads`. -/
abbrev pacedCourse {A U R : Type}
    (fA : A → R → A) (need : U → Nat) (kids : R → U → List U)
    (giving : Nat → Nat) (use : U → Nat)
    (h : StockState A U → R → R) (reads : Nat → Bool)
    (c : StockState A U × R) (t : Nat) : StockState A U × R :=
  Pace.paced (fineStep fA need kids giving use) h reads c t

section Pillar1

variable {A U R : Type}
  {fA : A → R → A} {need : U → Nat} {kids : R → U → List U}
  {giving : Nat → Nat} {use : U → Nat}

theorem fineStep_orbit_fst (s : StockState A U) (g : R) :
    ∀ k, (Law.orbit (fun y => fineStep fA need kids giving use y g) s k).1 =
      Law.orbit (fun a => fA a g) s.1 k
  | 0 => rfl
  | k + 1 => congrArg (fun a => fA a g) (fineStep_orbit_fst s g k)

theorem fineStep_orbit_snd (s : StockState A U) (g : R) :
    ∀ k, (Law.orbit (fun y => fineStep fA need kids giving use y g) s k).2 =
      Law.orbit (LineOnAStock.step need (kids g) giving use) s.2 k
  | 0 => rfl
  | k + 1 => congrArg (LineOnAStock.step need (kids g) giving use) (fineStep_orbit_snd s g k)

private theorem span_end_decomp {σ : Nat → Nat} (strict : Becoming.Strict σ) (j : Nat) :
    ∃ m, σ (j + 1) = σ j + m + 1 :=
  match le_dest (Nat.succ_le_of_lt (strict j)) with
  | ⟨m, same⟩ => ⟨m, same.trans ((Nat.add_assoc (σ j) 1 m).trans
      ((congrArg (σ j + ·) (Nat.add_comm 1 m)).trans (Nat.add_assoc (σ j) m 1).symm))⟩

private theorem reads_false_on_span_prefix {σ : Nat → Nat} {reads : Nat → Bool}
    (cadence : ReadAtSpanEnd σ reads) {j m : Nat} (atEnd : σ (j + 1) = σ j + m + 1)
    {i : Nat} (lt : i < m) : reads (σ j + i) = false :=
  have inSpan : σ j + i < σ (j + 1) :=
    Eq.subst (motive := fun x => σ j + i < x) atEnd.symm
      (Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.le_of_lt lt) (σ j)))
  have notEnd : σ j + i + 1 ≠ σ (j + 1) :=
    Naturals.ne_of_lt (Eq.subst (motive := fun x => σ j + i + 1 < x) atEnd.symm
      (Nat.add_lt_add_right (Nat.add_lt_add_left lt (σ j)) 1))
  ListTests.false_of_not_true fun yes =>
    notEnd ((cadence j (σ j + i) (Nat.le_add_right _ _) inSpan).mp yes)

/-- Auxiliary span characterization: on any `t ∈ span σ j`, `pacedCourse` equals the held-rule
orbit of `fineStep` for `t - σ j` steps. -/
theorem paced_held_on_span_state
    {h : StockState A U → R → R} {reads : Nat → Bool} {σ : Nat → Nat}
    (strict : Becoming.Strict σ) (cadence : ReadAtSpanEnd σ reads)
    (c : StockState A U × R) {j t : Nat} (mem : t ∈ Becoming.span σ j) :
    pacedCourse fA need kids giving use h reads c t =
      (Law.orbit (fun y => fineStep fA need kids giving use y
          (pacedCourse fA need kids giving use h reads c (σ j)).2)
        (pacedCourse fA need kids giving use h reads c (σ j)).1 (t - σ j),
       (pacedCourse fA need kids giving use h reads c (σ j)).2) :=
  match Becoming.mem_span strict mem, span_end_decomp strict j with
  | ⟨hle, hlt⟩, ⟨m, atEnd⟩ =>
    have below : t - σ j ≤ m :=
      Nat.le_of_lt_succ (Naturals.lt_of_add_lt_add_left (k := σ j)
        (Eq.subst (motive := fun x => x < σ j + (m + 1)) (add_sub_of_le hle).symm
          (Eq.subst (motive := fun x => t < x) (atEnd.trans (Nat.add_assoc (σ j) m 1)) hlt)))
    have stretched := Pace.paced_stretch (f := fineStep fA need kids giving use) (h := h)
      (reads := reads) (c := c) (a := σ j) (k := m)
      (fun _ lt => reads_false_on_span_prefix cadence atEnd lt) (t - σ j) below
    Eq.subst (motive := fun n =>
      pacedCourse fA need kids giving use h reads c n =
        (Law.orbit (fun y => fineStep fA need kids giving use y
            (pacedCourse fA need kids giving use h reads c (σ j)).2)
          (pacedCourse fA need kids giving use h reads c (σ j)).1 (t - σ j),
         (pacedCourse fA need kids giving use h reads c (σ j)).2))
      (add_sub_of_le hle) stretched

/-- **Theorem 1A (`paced_held_on_span`).** Under `Strict σ` and `ReadAtSpanEnd σ reads`, for every
span `j` and fine step `t ∈ span σ j`:
1. the active rule equals the rule at the start of the span `(pacedCourse ... c (σ j)).2`;
2. the stock/unit component equals the `LineOnAStock` orbit under that held rule for `t - σ j` steps. -/
theorem paced_held_on_span
    {h : StockState A U → R → R} {reads : Nat → Bool} {σ : Nat → Nat}
    (strict : Becoming.Strict σ) (cadence : ReadAtSpanEnd σ reads)
    (c : StockState A U × R) {j t : Nat} (mem : t ∈ Becoming.span σ j) :
    (pacedCourse fA need kids giving use h reads c t).2 =
        (pacedCourse fA need kids giving use h reads c (σ j)).2 ∧
      (pacedCourse fA need kids giving use h reads c t).1.2 =
        Law.orbit (LineOnAStock.step need
            (kids (pacedCourse fA need kids giving use h reads c (σ j)).2) giving use)
          (pacedCourse fA need kids giving use h reads c (σ j)).1.2 (t - σ j) :=
  have eqState := paced_held_on_span_state strict cadence c mem
  have eq2 := congrArg Prod.snd eqState
  ⟨eq2,
   (congrArg (fun p : StockState A U × R => p.1.2) eqState).trans
     (fineStep_orbit_snd _ _ (t - σ j))⟩

/-- **Theorem 1B (`paced_block_transition`).** Under `Strict σ` and `ReadAtSpanEnd σ reads`, at the
next sampling boundary `σ (j + 1)`:
1. the fast coupled state equals the `fineStep` orbit for `σ (j + 1) - σ j` steps under the rule
   held across span `j`;
2. the rule updates via `h` applied to the fast state at `σ (j + 1) - 1` and the held rule. -/
theorem paced_block_transition
    {h : StockState A U → R → R} {reads : Nat → Bool} {σ : Nat → Nat}
    (strict : Becoming.Strict σ) (cadence : ReadAtSpanEnd σ reads)
    (c : StockState A U × R) (j : Nat) :
    (pacedCourse fA need kids giving use h reads c (σ (j + 1))).1 =
        Law.orbit (fun y => fineStep fA need kids giving use y
            (pacedCourse fA need kids giving use h reads c (σ j)).2)
          (pacedCourse fA need kids giving use h reads c (σ j)).1 (σ (j + 1) - σ j) ∧
      (pacedCourse fA need kids giving use h reads c (σ (j + 1))).2 =
        h (pacedCourse fA need kids giving use h reads c (σ (j + 1) - 1)).1
          (pacedCourse fA need kids giving use h reads c (σ j)).2 :=
  match span_end_decomp strict j with
  | ⟨m, atEnd⟩ =>
    have predEq : σ (j + 1) - 1 = σ j + m :=
      (congrArg (· - 1) atEnd).trans (Naturals.add_sub_cancel (σ j + m) 1)
    have spanLen : σ (j + 1) - σ j = m + 1 :=
      (congrArg (· - σ j) (atEnd.trans (Nat.add_assoc (σ j) m 1))).trans
        (Naturals.add_sub_cancel_left (σ j) (m + 1))
    have atPre := Pace.paced_stretch (f := fineStep fA need kids giving use) (h := h)
      (reads := reads) (c := c) (a := σ j) (k := m)
      (fun _ lt => reads_false_on_span_prefix cadence atEnd lt) m (Nat.le_refl m)
    have readsEnd : reads (σ j + m) = true :=
      (cadence j (σ j + m) (Nat.le_add_right _ _)
        (Eq.subst (motive := fun x => σ j + m < x) atEnd.symm (Nat.lt_succ_self _))).mpr
        atEnd.symm
    have stepEnd : pacedCourse fA need kids giving use h reads c (σ (j + 1)) =
        Pace.turn (fineStep fA need kids giving use) h true
          (pacedCourse fA need kids giving use h reads c (σ j + m)) :=
      (congrArg (pacedCourse fA need kids giving use h reads c) atEnd).trans
        ((Pace.paced_succ (f := fineStep fA need kids giving use) (h := h) (reads := reads) c
          (σ j + m)).trans
          (congrArg (fun b => Pace.turn (fineStep fA need kids giving use) h b
              (pacedCourse fA need kids giving use h reads c (σ j + m))) readsEnd))
    ⟨(congrArg Prod.fst stepEnd).trans
       ((congrArg (fun p : StockState A U × R =>
           fineStep fA need kids giving use p.1 p.2) atPre).trans
         (congrArg (Law.orbit (fun y => fineStep fA need kids giving use y
             (pacedCourse fA need kids giving use h reads c (σ j)).2)
           (pacedCourse fA need kids giving use h reads c (σ j)).1) spanLen.symm)),
     (congrArg Prod.snd stepEnd).trans
       ((congrArg (fun n => h (pacedCourse fA need kids giving use h reads c n).1
           (pacedCourse fA need kids giving use h reads c (σ j + m)).2) predEq.symm).trans
         (congrArg (h (pacedCourse fA need kids giving use h reads c (σ (j + 1) - 1)).1)
           (have atPre2 := congrArg Prod.snd atPre; atPre2)))⟩

end Pillar1

/-! ## Pillar 2: Intra-span slack & block guards (`Frame.blocks` × `Viability`) -/

section Pillar2

variable {S : Type u} {A : Type v} {B : Type v'} {C : Type w}

/-- Every fine configuration reachable from `s` lies along some prefix `pre` of a block
`expand b` starting from a block-reachable configuration `v`. -/
def CoveredByBlocks (F : Frame S A C) (expand : B → List A) (s : S) : Prop :=
  ∀ t, Reach F.P s t →
    ∃ v, Reach (F.blocks expand).P s v ∧
      ∃ b pre post, expand b = pre ++ post ∧ Trace F.P v pre t

/-- Intra-span block guard: `guard` holds at `v` and at every intermediate state reached along
any prefix `pre` of any block `expand b` from `v`. -/
def SpanGuard (F : Frame S A C) (expand : B → List A) (guard : S → Prop) (v : S) : Prop :=
  guard v ∧ ∀ b pre post m, expand b = pre ++ post → Trace F.P v pre m → guard m

theorem blocks_reach_to_fine (F : Frame S A C) (expand : B → List A) {s v : S}
    (reach : Reach (F.blocks expand).P s v) : Reach F.P s v :=
  match reach with
  | ⟨word, path⟩ => ⟨Segmentation.encode expand word, (F.blocks_trace_iff expand word).mp path⟩

/-- **Theorem 2A (Kernel equivalence).** Under `CoveredByBlocks F expand s`, fine-grained
invariance of `guard` from `s` holds iff block-grained invariance of `SpanGuard F expand guard`
from `s` holds. -/
theorem blocks_kernel_iff_fine_kernel (F : Frame S A C) (expand : B → List A)
    (guard : S → Prop) {s : S} (covered : CoveredByBlocks F expand s) :
    Viability.Kernel F.P guard s ↔
      Viability.Kernel (F.blocks expand).P (SpanGuard F expand guard) s :=
  ⟨fun fineKernel v reachB =>
     have reachF := blocks_reach_to_fine F expand reachB
     ⟨fineKernel v reachF,
      fun _ _ _ _ _ path => fineKernel _ (reachF.trans ⟨_, path⟩)⟩,
   fun blockKernel t reachF =>
     match covered t reachF with
     | ⟨v, reachB, b, pre, post, eq, path⟩ =>
       (blockKernel v reachB).2 b pre post t eq path⟩

/-- **Theorem 2A (Certificate transport).** A block-level `Certificate` for `SpanGuard F expand guard`
containing `s` certifies fine-level `Viability.Kernel F.P guard s` under `CoveredByBlocks`. -/
theorem blocks_certificate_to_fine_kernel (F : Frame S A C) (expand : B → List A)
    (guard : S → Prop) {s : S} (covered : CoveredByBlocks F expand s)
    {K : S → Prop} (cert : Viability.Certificate (F.blocks expand).P (SpanGuard F expand guard) K)
    (held : K s) : Viability.Kernel F.P guard s :=
  (blocks_kernel_iff_fine_kernel F expand guard covered).mpr (cert.kernel held)

section KeepableTransport

private def consumeWord {S : Type u} {A : Type v}
    (next : S → A → S) (k : Nat) (curr : S) : List A → Nat × List A × S
  | [] => (k + 1, [], curr)
  | [a] => (k + 1, [], next curr a)
  | a :: b :: rest => (k, b :: rest, next curr a)

private def flattenStep {S : Type u} {A : Type v} {B : Type v'}
    (next : S → A → S) (act : Nat → B) (expand : B → List A) :
    Nat × List A × S → Nat × List A × S
  | (k, [], curr) => consumeWord next k curr (expand (act k))
  | (k, a :: rest, curr) => consumeWord next k curr (a :: rest)

private def flattenAct {S : Type u} {A : Type v} {B : Type v'}
    (act : Nat → B) (expand : B → List A) (dflt : A) : Nat × List A × S → A
  | (k, [], _) => match expand (act k) with
    | [] => dflt
    | a :: _ => a
  | (_, a :: _, _) => a

private def FlattenInv {S : Type u} {A : Type v} {B : Type v'} {C : Type w}
    (F : Frame S A C) (expand : B → List A) (r : Run (F.blocks expand).P)
    (p : Nat × List A × S) : Prop :=
  (p.2.1 = [] ∧ p.2.2 = r.state p.1) ∨
    ∃ pre, expand (r.act p.1) = pre ++ p.2.1 ∧ p.2.1 ≠ [] ∧
      Trace F.P (r.state p.1) pre p.2.2 ∧ Trace F.P p.2.2 p.2.1 (r.state (p.1 + 1))

private theorem flatten_step_inv
    {F : Frame S A C} {expand : B → List A}
    (next : S → A → S) (law : ∀ x a y, F.P.step x a y → y = next x a)
    (nonempty : ∀ b, expand b ≠ [])
    (r : Run (F.blocks expand).P) (dflt : A)
    {p : Nat × List A × S} (inv : FlattenInv F expand r p) :
    FlattenInv F expand r (flattenStep next r.act expand p) ∧
      F.P.step p.2.2 (flattenAct r.act expand dflt p)
        (flattenStep next r.act expand p).2.2 := by
  rcases p with ⟨k, rest, curr⟩
  dsimp [FlattenInv] at inv
  cases rest with
  | nil =>
    rcases inv with ⟨_, eqCurr⟩ | ⟨_, _, neNil, _, _⟩
    · subst eqCurr
      cases hw : expand (r.act k) with
      | nil => exact absurd hw (nonempty (r.act k))
      | cons a ws =>
        have trace0 : Trace F.P (r.state k) (a :: ws) (r.state (k + 1)) := by
          have hs := r.step k
          change Trace F.P (r.state k) (expand (r.act k)) (r.state (k + 1)) at hs
          rw [hw] at hs
          exact hs
        rcases trace_cons_iff.mp trace0 with ⟨m, stepA, tail⟩
        have eqM : m = next (r.state k) a := law _ _ _ stepA
        subst eqM
        cases ws with
        | nil =>
          have eqEnd : next (r.state k) a = r.state (k + 1) := trace_nil_iff.mp tail
          have stepEq : flattenStep next r.act expand (k, [], r.state k) =
              (k + 1, [], next (r.state k) a) := by
            show consumeWord next k (r.state k) (expand (r.act k)) = _
            rw [hw]
            rfl
          have actEq : flattenAct r.act expand dflt (k, [], r.state k) = a := by
            show (match expand (r.act k) with | [] => dflt | x :: _ => x) = a
            rw [hw]
          rw [stepEq, actEq]
          exact ⟨Or.inl ⟨rfl, eqEnd⟩, stepA⟩
        | cons b ws' =>
          have stepEq : flattenStep next r.act expand (k, [], r.state k) =
              (k, b :: ws', next (r.state k) a) := by
            show consumeWord next k (r.state k) (expand (r.act k)) = _
            rw [hw]
            rfl
          have actEq : flattenAct r.act expand dflt (k, [], r.state k) = a := by
            show (match expand (r.act k) with | [] => dflt | x :: _ => x) = a
            rw [hw]
          rw [stepEq, actEq]
          exact ⟨Or.inr ⟨[a], hw, List.cons_ne_nil b ws',
            trace_singleton_iff.mpr stepA, tail⟩, stepA⟩
    · exact absurd rfl neNil
  | cons a ws =>
    rcases inv with ⟨eqNil, _⟩ | ⟨pre, eqWord, _, tracePre, traceRest⟩
    · exact absurd eqNil (List.cons_ne_nil a ws)
    · rcases trace_cons_iff.mp traceRest with ⟨m, stepA, tail⟩
      have eqM : m = next curr a := law _ _ _ stepA
      subst eqM
      cases ws with
      | nil =>
        have eqEnd : next curr a = r.state (k + 1) := trace_nil_iff.mp tail
        exact ⟨Or.inl ⟨rfl, eqEnd⟩, stepA⟩
      | cons b ws' =>
        have eqAssoc : expand (r.act k) = (pre ++ [a]) ++ (b :: ws') :=
          eqWord.trans (ListTests.append_assoc pre [a] (b :: ws')).symm
        have tracePre' : Trace F.P (r.state k) (pre ++ [a]) (next curr a) :=
          trace_append_iff.mpr ⟨curr, tracePre, trace_singleton_iff.mpr stepA⟩
        exact ⟨Or.inr ⟨pre ++ [a], eqAssoc, List.cons_ne_nil b ws', tracePre', tail⟩, stepA⟩

private theorem flatten_orbit_inv
    {F : Frame S A C} {expand : B → List A}
    (next : S → A → S) (law : ∀ x a y, F.P.step x a y → y = next x a)
    (nonempty : ∀ b, expand b ≠ [])
    (r : Run (F.blocks expand).P) (dflt : A) :
    ∀ n, FlattenInv F expand r
      (Law.orbit (flattenStep next r.act expand) (0, [], r.state 0) n)
  | 0 => Or.inl ⟨rfl, rfl⟩
  | n + 1 => (flatten_step_inv next law nonempty r dflt (flatten_orbit_inv next law nonempty r dflt n)).1

/-- **Theorem 2A (Sound one-way `Keepable`, deterministic fine step).** If every block is
non-empty and `F.P` follows a deterministic step map `next`, block-level `Keepable` of
`SpanGuard F expand guard` implies fine-level `Keepable F.P guard`. -/
theorem blocks_keepable_to_fine_of_map (F : Frame S A C) (expand : B → List A)
    (guard : S → Prop) {s : S}
    (next : S → A → S) (law : ∀ x a y, F.P.step x a y → y = next x a)
    (nonempty : ∀ b, expand b ≠ [])
    (kept : Viability.Keepable (F.blocks expand).P (SpanGuard F expand guard) s) :
    Viability.Keepable F.P guard s := by
  rcases kept with ⟨r, r0, spanHeld⟩
  cases h0 : expand (r.act 0) with
  | nil => exact absurd h0 (nonempty (r.act 0))
  | cons dflt _ =>
    let orb := Law.orbit (flattenStep next r.act expand) (0, [], r.state 0)
    refine ⟨⟨fun n => (orb n).2.2,
             fun n => flattenAct r.act expand dflt (orb n),
             fun n => (flatten_step_inv next law nonempty r dflt
               (flatten_orbit_inv next law nonempty r dflt n)).2⟩,
            r0, fun n => ?_⟩
    rcases flatten_orbit_inv next law nonempty r dflt n with ⟨_, eqSt⟩ | ⟨pre, eqWord, _, tracePre, _⟩
    · exact Eq.subst (motive := guard) eqSt.symm (spanHeld (orb n).1).1
    · exact (spanHeld (orb n).1).2 (r.act (orb n).1) pre (orb n).2.1 (orb n).2.2 eqWord tracePre

private def headOfNeNil {α : Type v} : ∀ l : List α, l ≠ [] → α
  | a :: _, _ => a
  | [], h => False.elim (h rfl)

private theorem headOfNeNil_singleton {α : Type v} :
    ∀ (l : List α) (h : l ≠ []) (a : α), l = [a] → headOfNeNil l h = a
  | [_], _, _, rfl => rfl
  | [], h, _, _ => absurd rfl h
  | _ :: _ :: _, _, _, eq => nomatch eq

/-- **Theorem 2A (Sound one-way `Keepable`, singleton blocks).** When every block has length 1,
no intermediate fine states exist and block-level `Keepable` transports directly for any `F`. -/
theorem blocks_keepable_to_fine_of_singleton (F : Frame S A C) (expand : B → List A)
    (guard : S → Prop) {s : S}
    (single : ∀ b, ∃ a, expand b = [a])
    (kept : Viability.Keepable (F.blocks expand).P (SpanGuard F expand guard) s) :
    Viability.Keepable F.P guard s := by
  rcases kept with ⟨r, r0, spanHeld⟩
  have neNil : ∀ b, expand b ≠ [] := fun b e =>
    match single b with
    | ⟨_, eq⟩ => nomatch (e.symm.trans eq)
  let pick : B → A := fun b => headOfNeNil (expand b) (neNil b)
  have pickEq : ∀ b, expand b = [pick b] := fun b =>
    match single b with
    | ⟨a, eq⟩ => eq.trans (congrArg (fun x => [x]) (headOfNeNil_singleton (expand b) (neNil b) a eq).symm)
  refine ⟨⟨r.state, fun n => pick (r.act n), fun n => ?_⟩, r0, fun n => (spanHeld n).1⟩
  have stepN := r.step n
  change Trace F.P (r.state n) (expand (r.act n)) (r.state (n + 1)) at stepN
  rw [pickEq (r.act n)] at stepN
  exact trace_singleton_iff.mp stepN

private inductive PathStates (P : Process S A) : S → List A → S → List S → Prop where
  | nil (s : S) : PathStates P s [] s []
  | cons {s m t : S} {a : A} {as : List A} {rest : List S} :
      P.step s a m → PathStates P m as t rest → PathStates P s (a :: as) t (m :: rest)

private theorem pathStates_nil {P : Process S A} {s t : S} {ms : List S} :
    PathStates P s [] t ms → s = t
  | .nil _ => rfl

private theorem pathStates_cons {P : Process S A} {s t : S} {a : A} {as : List A} {ms : List S} :
    PathStates P s (a :: as) t ms →
      ∃ m rest, ms = m :: rest ∧ P.step s a m ∧ PathStates P m as t rest
  | .cons h tail => ⟨_, _, rfl, h, tail⟩

private theorem trace_exists_pathStates {P : Process S A} :
    ∀ {s : S} {word : List A} {t : S}, Trace P s word t → ∃ ms, PathStates P s word t ms
  | _, [], _, .nil s => ⟨[], .nil s⟩
  | _, _ :: _, _, .cons step tail =>
    match trace_exists_pathStates tail with
    | ⟨rest, ps⟩ => ⟨_ :: rest, .cons step ps⟩

private def consumeChoiceWord {S : Type u} {A : Type v}
    (k : Nat) (curr : S) : List A → List S → Nat × List A × List S × S
  | [], _ => (k + 1, [], [], curr)
  | _ :: ws, ms =>
    match ms with
    | [] => (k + 1, [], [], curr)
    | m :: ms' =>
      match ws with
      | [] => (k + 1, [], [], m)
      | b :: ws' => (k, b :: ws', ms', m)

private def flattenChoiceStep {S : Type u} {A : Type v} {B : Type v'}
    (act : Nat → B) (expand : B → List A) (mids : Nat → List S) :
    Nat × List A × List S × S → Nat × List A × List S × S
  | (k, [], _, curr) => consumeChoiceWord k curr (expand (act k)) (mids k)
  | (k, a :: ws, ms, curr) => consumeChoiceWord k curr (a :: ws) ms

private def flattenChoiceAct {S : Type u} {A : Type v} {B : Type v'}
    (act : Nat → B) (expand : B → List A) (dflt : A) : Nat × List A × List S × S → A
  | (k, [], _, _) => match expand (act k) with
    | [] => dflt
    | a :: _ => a
  | (_, a :: _, _, _) => a

private def FlattenChoiceInv {S : Type u} {A : Type v} {B : Type v'} {C : Type w}
    (F : Frame S A C) (expand : B → List A) (r : Run (F.blocks expand).P)
    (p : Nat × List A × List S × S) : Prop :=
  (p.2.1 = [] ∧ p.2.2.2 = r.state p.1) ∨
    ∃ pre, expand (r.act p.1) = pre ++ p.2.1 ∧ p.2.1 ≠ [] ∧
      Trace F.P (r.state p.1) pre p.2.2.2 ∧
      PathStates F.P p.2.2.2 p.2.1 (r.state (p.1 + 1)) p.2.2.1

private theorem flattenChoice_step_inv
    {F : Frame S A C} {expand : B → List A}
    (nonempty : ∀ b, expand b ≠ [])
    (r : Run (F.blocks expand).P) (mids : Nat → List S)
    (valid : ∀ k, PathStates F.P (r.state k) (expand (r.act k)) (r.state (k + 1)) (mids k))
    (dflt : A) {p : Nat × List A × List S × S}
    (inv : FlattenChoiceInv F expand r p) :
    FlattenChoiceInv F expand r (flattenChoiceStep r.act expand mids p) ∧
      F.P.step p.2.2.2 (flattenChoiceAct r.act expand dflt p)
        (flattenChoiceStep r.act expand mids p).2.2.2 := by
  rcases p with ⟨k, rest, ms, curr⟩
  dsimp [FlattenChoiceInv] at inv
  cases rest with
  | nil =>
    rcases inv with ⟨_, eqCurr⟩ | ⟨_, _, neNil, _, _⟩
    · subst eqCurr
      cases hw : expand (r.act k) with
      | nil => exact absurd hw (nonempty (r.act k))
      | cons a ws =>
        have ps0 := valid k
        rw [hw] at ps0
        rcases pathStates_cons ps0 with ⟨m, restMs, eqMids, stepA, tailPs⟩
        have actEq : flattenChoiceAct r.act expand dflt (k, [], ms, r.state k) = a := by
          show (match expand (r.act k) with | [] => dflt | x :: _ => x) = a
          rw [hw]
        cases ws with
        | nil =>
          have eqEnd : m = r.state (k + 1) := pathStates_nil tailPs
          have stepEq : flattenChoiceStep r.act expand mids (k, [], ms, r.state k) =
              (k + 1, [], [], m) := by
            show consumeChoiceWord k (r.state k) (expand (r.act k)) (mids k) = _
            rw [hw, eqMids]
            rfl
          rw [stepEq, actEq]
          exact ⟨Or.inl ⟨rfl, eqEnd⟩, stepA⟩
        | cons b ws' =>
          have stepEq : flattenChoiceStep r.act expand mids (k, [], ms, r.state k) =
              (k, b :: ws', restMs, m) := by
            show consumeChoiceWord k (r.state k) (expand (r.act k)) (mids k) = _
            rw [hw, eqMids]
            rfl
          rw [stepEq, actEq]
          exact ⟨Or.inr ⟨[a], hw, List.cons_ne_nil b ws', trace_singleton_iff.mpr stepA, tailPs⟩,
            stepA⟩
    · exact absurd rfl neNil
  | cons a ws =>
    rcases inv with ⟨eqNil, _⟩ | ⟨pre, eqWord, _, tracePre, psRest⟩
    · exact absurd eqNil (List.cons_ne_nil a ws)
    · rcases pathStates_cons psRest with ⟨m, restMs, eqMs, stepA, tailPs⟩
      subst eqMs
      cases ws with
      | nil =>
        have eqEnd : m = r.state (k + 1) := pathStates_nil tailPs
        exact ⟨Or.inl ⟨rfl, eqEnd⟩, stepA⟩
      | cons b ws' =>
        have eqAssoc : expand (r.act k) = (pre ++ [a]) ++ (b :: ws') :=
          eqWord.trans (ListTests.append_assoc pre [a] (b :: ws')).symm
        have tracePre' : Trace F.P (r.state k) (pre ++ [a]) m :=
          trace_append_iff.mpr ⟨curr, tracePre, trace_singleton_iff.mpr stepA⟩
        exact ⟨Or.inr ⟨pre ++ [a], eqAssoc, List.cons_ne_nil b ws', tracePre', tailPs⟩, stepA⟩

private theorem flattenChoice_orbit_inv
    {F : Frame S A C} {expand : B → List A}
    (nonempty : ∀ b, expand b ≠ [])
    (r : Run (F.blocks expand).P) (mids : Nat → List S)
    (valid : ∀ k, PathStates F.P (r.state k) (expand (r.act k)) (r.state (k + 1)) (mids k))
    (dflt : A) :
    ∀ n, FlattenChoiceInv F expand r
      (Law.orbit (flattenChoiceStep r.act expand mids) (0, [], [], r.state 0) n)
  | 0 => Or.inl ⟨rfl, rfl⟩
  | n + 1 => (flattenChoice_step_inv nonempty r mids valid dflt
      (flattenChoice_orbit_inv nonempty r mids valid dflt n)).1

/-- **Theorem 2A (Sound one-way `Keepable`, general process under countable choice).**
For any (possibly non-deterministic) frame `F`, given an explicit countable-choice witness for
sequences of intermediate `List S` paths, block-level `Keepable` of `SpanGuard F expand guard`
implies fine-level `Keepable F.P guard`. -/
theorem blocks_keepable_to_fine_of_choice (F : Frame S A C) (expand : B → List A)
    (guard : S → Prop) {s : S}
    (cc : ∀ R : Nat → List S → Prop, (∀ n, ∃ xs, R n xs) → ∃ f : Nat → List S, ∀ n, R n (f n))
    (nonempty : ∀ b, expand b ≠ [])
    (kept : Viability.Keepable (F.blocks expand).P (SpanGuard F expand guard) s) :
    Viability.Keepable F.P guard s := by
  rcases kept with ⟨r, r0, spanHeld⟩
  rcases cc (fun k ms => PathStates F.P (r.state k) (expand (r.act k)) (r.state (k + 1)) ms)
      (fun k => trace_exists_pathStates (r.step k)) with ⟨mids, valid⟩
  cases h0 : expand (r.act 0) with
  | nil => exact absurd h0 (nonempty (r.act 0))
  | cons dflt _ =>
    let orb := Law.orbit (flattenChoiceStep r.act expand mids) (0, [], [], r.state 0)
    refine ⟨⟨fun n => (orb n).2.2.2,
             fun n => flattenChoiceAct r.act expand dflt (orb n),
             fun n => (flattenChoice_step_inv nonempty r mids valid dflt
               (flattenChoice_orbit_inv nonempty r mids valid dflt n)).2⟩,
            r0, fun n => ?_⟩
    rcases flattenChoice_orbit_inv nonempty r mids valid dflt n with
      ⟨_, eqSt⟩ | ⟨pre, eqWord, _, tracePre, _⟩
    · exact Eq.subst (motive := guard) eqSt.symm (spanHeld (orb n).1).1
    · exact (spanHeld (orb n).1).2 (r.act (orb n).1) pre (orb n).2.1 (orb n).2.2.2 eqWord tracePre

/-- **Theorem 2A (Sound one-way `Keepable`, general process under `DependentChoice`).** -/
theorem blocks_keepable_to_fine_of_dc (F : Frame S A C) (expand : B → List A)
    (guard : S → Prop) {s : S}
    (dc : ∀ (α : Type u) (R : α → α → Prop), (∀ x, ∃ y, R x y) →
      ∀ x, ∃ f : Nat → α, f 0 = x ∧ ∀ n, R (f n) (f (n + 1)))
    (nonempty : ∀ b, expand b ≠ [])
    (kept : Viability.Keepable (F.blocks expand).P (SpanGuard F expand guard) s) :
    Viability.Keepable F.P guard s := by
  refine blocks_keepable_to_fine_of_choice F expand guard (fun R hex => ?_) nonempty kept
  rcases hex 0 with ⟨xs0, h0⟩
  rcases dc (Nat × List S) (fun p q => q.1 = p.1 + 1 ∧ R q.1 q.2)
      (fun p => match hex (p.1 + 1) with | ⟨xs, hxs⟩ => ⟨(p.1 + 1, xs), rfl, hxs⟩)
      (0, xs0) with ⟨f, f0, hstep⟩
  have fstEq : ∀ n, (f n).1 = n := fun n => by
    induction n with
    | zero => exact congrArg Prod.fst f0
    | succ k ih => exact (hstep k).1.trans (congrArg Nat.succ ih)
  refine ⟨fun n => (f n).2, fun n => ?_⟩
  cases n with
  | zero =>
    have eq2 : (f 0).2 = xs0 := congrArg Prod.snd f0
    show R 0 (f 0).2
    rw [eq2]
    exact h0
  | succ k =>
    have hk := (hstep k).2
    have h1 : (f (k + 1)).1 = k + 1 := fstEq (k + 1)
    rw [h1] at hk
    exact hk

end KeepableTransport

private theorem trace_drop {P : Process S A} {stock : S → Nat} {stepDrop : Nat} {s : S}
    (drop : ∀ {u a w}, Reach P s u → P.step u a w → stock u ≤ stock w + stepDrop) :
    ∀ {v : S} {word : List A} {t : S},
      Reach P s v → Trace P v word t → stock v ≤ stock t + stepDrop * word.length
  | v, [], _, _, .nil _ => Nat.le_trans (Nat.le_refl _) (Nat.le_add_right (stock v) 0)
  | _, _ :: word, t, reachV, .cons step tail =>
    have reachM := reachV.trans (Reach.of_step step)
    have ih := trace_drop drop reachM tail
    have hStep := drop reachV step
    Nat.le_trans hStep
      (Nat.le_trans (Nat.add_le_add_right ih stepDrop)
        (Nat.le_of_eq ((Nat.add_assoc (stock t) (stepDrop * word.length) stepDrop).trans
          (congrArg (stock t + ·) (Nat.mul_succ stepDrop word.length).symm))))

/-- **Theorem 2B (`slack_certifies_fine_kernel`).** Under `CoveredByBlocks F expand s`, a per-step
stock drop bound `stepDrop` along reachable fine steps from `s`, and block length bound `L`,
maintaining the buffered guard `thr + stepDrop * (L - 1) ≤ stock v` at block boundaries
certifies `Viability.Kernel F.P (fun v => thr ≤ stock v) s`. -/
theorem slack_certifies_fine_kernel (F : Frame S A C) (expand : B → List A)
    (stock : S → Nat) (thr stepDrop L : Nat) {s : S}
    (covered : CoveredByBlocks F expand s)
    (drop : ∀ {u a w}, Reach F.P s u → F.P.step u a w → stock u ≤ stock w + stepDrop)
    (lenBound : ∀ blk, (expand blk).length ≤ L)
    (blockKernel : Viability.Kernel (F.blocks expand).P
      (fun v => thr + stepDrop * (L - 1) ≤ stock v) s) :
    Viability.Kernel F.P (fun v => thr ≤ stock v) s := by
  intro t reachT
  rcases covered t reachT with ⟨v, reachB, blk, pre, post, eqWord, tracePre⟩
  cases post with
  | nil =>
    have eqPre : expand blk = pre := eqWord.trans (ListTests.append_nil pre)
    have stepB : (F.blocks expand).P.step v blk t :=
      Eq.subst (motive := fun w => Trace F.P v w t) eqPre.symm tracePre
    have reachBt : Reach (F.blocks expand).P s t := reachB.trans (Reach.of_step stepB)
    exact Naturals.le_of_add_le_right (blockKernel t reachBt)
  | cons a rest =>
    have lenEq : (expand blk).length = pre.length + (rest.length + 1) :=
      (congrArg List.length eqWord).trans (ListTests.length_append pre (a :: rest))
    have preSucc : pre.length + 1 ≤ L :=
      Nat.le_trans
        (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rest.length)) pre.length)
          (Nat.le_of_eq lenEq.symm))
        (lenBound blk)
    have preLe : pre.length ≤ L - 1 := CoreHelpers.le_pred_of_succ_le preSucc
    have mulLe : stepDrop * pre.length ≤ stepDrop * (L - 1) := Nat.mul_le_mul_left stepDrop preLe
    have hV : thr + stepDrop * (L - 1) ≤ stock v := blockKernel v reachB
    have hDrop := trace_drop drop (blocks_reach_to_fine F expand reachB) tracePre
    have hSum : thr + stepDrop * (L - 1) ≤ stock t + stepDrop * (L - 1) :=
      Nat.le_trans hV (Nat.le_trans hDrop (Nat.add_le_add_left mulLe (stock t)))
    exact le_of_add_le_add_right (stepDrop * (L - 1)) hSum

/-- Global-drop corollary of `slack_certifies_fine_kernel` when the drop bound holds at all states. -/
theorem slack_certifies_fine_kernel_global (F : Frame S A C) (expand : B → List A)
    (stock : S → Nat) (thr stepDrop L : Nat) {s : S}
    (covered : CoveredByBlocks F expand s)
    (drop : ∀ {u a w}, F.P.step u a w → stock u ≤ stock w + stepDrop)
    (lenBound : ∀ blk, (expand blk).length ≤ L)
    (blockKernel : Viability.Kernel (F.blocks expand).P
      (fun v => thr + stepDrop * (L - 1) ≤ stock v) s) :
    Viability.Kernel F.P (fun v => thr ≤ stock v) s :=
  slack_certifies_fine_kernel F expand stock thr stepDrop L covered
    (fun _ h => drop h) lenBound blockKernel

/-- **Theorem 2B (`slack_iff_of_drop_realized`).** The buffered block kernel and fine kernel
are equivalent when every reachable above-threshold block boundary can realize the worst-case
intra-span drop `stepDrop * (L - 1)`. -/
theorem slack_iff_of_drop_realized (F : Frame S A C) (expand : B → List A)
    (stock : S → Nat) (thr stepDrop L : Nat) {s : S}
    (covered : CoveredByBlocks F expand s)
    (drop : ∀ {u a w}, Reach F.P s u → F.P.step u a w → stock u ≤ stock w + stepDrop)
    (lenBound : ∀ blk, (expand blk).length ≤ L)
    (realizesDrop : ∀ v, thr ≤ stock v → Reach (F.blocks expand).P s v →
      ∃ blk pre post, expand blk = pre ++ post ∧
        ∃ m, Trace F.P v pre m ∧ stock m + stepDrop * (L - 1) ≤ stock v) :
    Viability.Kernel (F.blocks expand).P (fun v => thr + stepDrop * (L - 1) ≤ stock v) s ↔
      Viability.Kernel F.P (fun v => thr ≤ stock v) s :=
  ⟨slack_certifies_fine_kernel F expand stock thr stepDrop L covered drop lenBound,
   fun fineKernel v reachB =>
     have reachFv := blocks_reach_to_fine F expand reachB
     match realizesDrop v (fineKernel v reachFv) reachB with
     | ⟨_, _, _, _, m, tracePre, dropM⟩ =>
       have reachFm : Reach F.P s m := reachFv.trans ⟨_, tracePre⟩
       Nat.le_trans (Nat.add_le_add_right (fineKernel m reachFm) (stepDrop * (L - 1))) dropM⟩

end Pillar2

section LaxSimBridge

private theorem list_split_at {α : Type v} : ∀ (n : Nat) (l : List α),
    n ≤ l.length → ∃ u w, l = u ++ w ∧ u.length = n
  | 0, l, _ => ⟨[], l, rfl, rfl⟩
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, a :: l, h =>
    match list_split_at n l (Nat.le_of_succ_le_succ h) with
    | ⟨u, w, heq, hu⟩ => ⟨a :: u, w, congrArg (a :: ·) heq, congrArg (· + 1) hu⟩

/-- Coarse stock-level projection of `(F.blocks expand).P` from `s₀` on `Q := Nat`. -/
def blockStockProcess {S : Type u} {A : Type v} {B : Type v'} {C : Type w}
    (F : Frame S A C) (expand : B → List A) (stock : S → Nat) (s₀ : S) :
    Process Nat Unit :=
  ⟨fun _ _ q' => ∃ v, Reach (F.blocks expand).P s₀ v ∧ stock v = q'⟩

private theorem blockStockProcess_trace_end {S : Type u} {A : Type v} {B : Type v'} {C : Type w}
    {F : Frame S A C} {expand : B → List A} {stock : S → Nat} {s₀ : S} :
    ∀ {q : Nat} {word : List Unit} {q' : Nat},
      (∃ v, Reach (F.blocks expand).P s₀ v ∧ stock v = q) →
      Trace (blockStockProcess F expand stock s₀) q word q' →
      ∃ v, Reach (F.blocks expand).P s₀ v ∧ stock v = q'
  | _, [], _, hq, .nil _ => hq
  | _, _ :: _, _, _, .cons step tail =>
    blockStockProcess_trace_end step tail

theorem blockStockProcess_kernel_iff {S : Type u} {A : Type v} {B : Type v'} {C : Type w}
    (F : Frame S A C) (expand : B → List A)
    (stock : S → Nat) (thrB : Nat) (s₀ : S) :
    Viability.Kernel (blockStockProcess F expand stock s₀) (fun q => thrB ≤ q) (stock s₀) ↔
      Viability.Kernel (F.blocks expand).P (fun v => thrB ≤ stock v) s₀ :=
  ⟨fun kQ v reachV => kQ (stock v) (Reach.of_step (a := ()) ⟨v, reachV, rfl⟩),
   fun kB _ ⟨_, tr⟩ =>
     match blockStockProcess_trace_end ⟨s₀, Reach.refl _ s₀, rfl⟩ tr with
     | ⟨v, rv, hv⟩ => hv ▸ kB v rv⟩

/-- Fine traces from `s₀` align to `expand` along strict cadence `σ`: every fine trace spanning
    `[σ k, σ (k + 1))` from a state reached in `σ k` steps is some block `expand blk`. -/
def SpanAlignedBlocks {S : Type u} {A : Type v} {B : Type v'} {C : Type w}
    (F : Frame S A C) (expand : B → List A) (σ : Nat → Nat) (s₀ : S) : Prop :=
  σ 0 = 0 ∧
  ∀ k s w s', (∃ u, u.length = σ k ∧ Trace F.P s₀ u s) →
    w.length = σ (k + 1) - σ k → Trace F.P s w s' → ∃ blk, expand blk = w

/-- Uniform-length special case (`σ k = L * k`, `0 < L`): every fine trace of length `L`
    from a reachable state is some `expand blk`. -/
theorem spanAligned_of_uniform {S : Type u} {A : Type v} {B : Type v'} {C : Type w}
    (F : Frame S A C) (expand : B → List A) {L : Nat} (_hL : 0 < L)
    {s₀ : S} (unif : ∀ s w s', Reach F.P s₀ s → w.length = L → Trace F.P s w s' → ∃ blk, expand blk = w) :
    SpanAlignedBlocks F expand (fun k => L * k) s₀ :=
  ⟨Nat.mul_zero L, fun k s w s' ⟨u, _, tru⟩ wlen trw =>
    unif s w s' ⟨u, tru⟩ (wlen.trans
      (Eq.subst (motive := fun x => x - L * k = L) (Nat.mul_succ L k).symm
        (Nat.add_comm (L * k) L ▸ Naturals.add_sub_cancel L (L * k)))) trw⟩

private theorem blocks_reach_of_spanAligned {S : Type u} {A : Type v} {B : Type v'} {C : Type w}
    {F : Frame S A C} {expand : B → List A} {σ : Nat → Nat} {s₀ : S}
    (strict : Becoming.Strict σ) (aligned : SpanAlignedBlocks F expand σ s₀) :
    ∀ k u s, u.length = σ k → Trace F.P s₀ u s → Reach (F.blocks expand).P s₀ s
  | 0, [], _, _, .nil _ => Reach.refl _ s₀
  | 0, _ :: _, _, hlen, _ =>
    False.elim (Nat.noConfusion (hlen.trans aligned.1))
  | k + 1, u, s, hlen, tr =>
    have hsk : σ k ≤ u.length :=
      Nat.le_trans (Nat.le_of_lt (strict k)) (Nat.le_of_eq hlen.symm)
    match list_split_at (σ k) u hsk with
    | ⟨u₁, u₂, hu, hu1⟩ =>
      match trace_append_iff.mp (hu ▸ tr) with
      | ⟨m, tr1, tr2⟩ =>
        have rMid := blocks_reach_of_spanAligned strict aligned k u₁ m hu1 tr1
        have hlenAdd : σ k + u₂.length = σ (k + 1) :=
          (congrArg (· + u₂.length) hu1.symm).trans
            ((ListTests.length_append u₁ u₂).symm.trans ((congrArg List.length hu.symm).trans hlen))
        have hu2 : u₂.length = σ (k + 1) - σ k :=
          (Nat.add_comm (σ k) u₂.length ▸ Naturals.add_sub_cancel u₂.length (σ k)).symm.trans
            (congrArg (· - σ k) hlenAdd)
        match aligned.2 k m u₂ s ⟨u₁, hu1, tr1⟩ hu2 tr2 with
        | ⟨_, hblk⟩ => rMid.trans (Reach.of_step (hblk.symm ▸ tr2))

/-- **Pillar 2 → `MultiScaleViability.LaxSim`**: builds an exact `(stock, σ)` lax simulation
    with `M := SlackDist.drop`, `α := fun _ => 0`, `ε := 0`, `β := id`, `η := stepDrop * (L - 1)`. -/
def blocksLaxSim {S : Type u} {A : Type v} {B : Type v'} {C : Type w}
    (F : Frame S A C) (expand : B → List A)
    (stock : S → Nat) (stepDrop L : Nat) (σ : Nat → Nat) (strict : Becoming.Strict σ) {s₀ : S}
    (aligned : SpanAlignedBlocks F expand σ s₀)
    (spanBound : ∀ k, σ (k + 1) - σ k ≤ L)
    (drop : ∀ {u a w}, Reach F.P s₀ u → F.P.step u a w → stock u ≤ stock w + stepDrop) :
    LaxSim F.P (blockStockProcess F expand stock s₀) stock σ SlackDist.drop where
  strict := strict
  Epoch t s := ∃ u, u.length = t ∧ Trace F.P s₀ u s
  EpochQ _ _ := True
  epoch_step _ s a s' ep step :=
    match ep with
    | ⟨u, hu, tru⟩ =>
      ⟨u ++ [a], (ListTests.length_append u [a]).trans (congrArg (· + 1) hu),
       trace_append_iff.mpr ⟨s, tru, .cons step (.nil s')⟩⟩
  epoch_proj _ _ _ := trivial
  α _ := 0
  β := id
  α_mono _ := Nat.le_refl 0
  β_mono h := h
  β_ge_id _ := Nat.le_refl _
  ε := 0
  η := stepDrop * (L - 1)
  sim_block k s _ _ w s' ep _ _ wlen trw :=
    match ep with
    | ⟨u, hu, tru⟩ =>
      have reachS := blocks_reach_of_spanAligned strict aligned k u s hu tru
      match aligned.2 k s w s' ⟨u, hu, tru⟩ wlen trw with
      | ⟨_, hblk⟩ =>
        ⟨(), stock s', ⟨s', reachS.trans (Reach.of_step (hblk.symm ▸ trw)), rfl⟩,
          trivial, Nat.le_of_eq (sub_eq_zero_of_le (Nat.le_refl _))⟩
  excursion k s q r w₁ u ep _ hd hlt trw₁ :=
    match ep with
    | ⟨pre, _, trPre⟩ =>
      have hdrop : stock s ≤ stock u + stepDrop * w₁.length :=
        trace_drop drop ⟨pre, trPre⟩ trw₁
      have wLe : w₁.length ≤ L - 1 :=
        CoreHelpers.le_pred_of_succ_le (Nat.le_trans hlt (spanBound k))
      have hdiff : SlackDist.drop.d (stock u) (stock s) ≤ stepDrop * (L - 1) :=
        Naturals.sub_le_of_le_add
          (Nat.le_trans hdrop (Nat.add_le_add_left (Nat.mul_le_mul_left stepDrop wLe) (stock u)))
      Nat.le_trans (SlackDist.drop.tri (stock u) (stock s) q)
        (Nat.le_trans (Nat.add_le_add hdiff hd) (Nat.add_comm _ r ▸ Nat.le_refl _))

/-- Intra-span slack kernel certification directly via `MultiScaleViability.lax_kernel_of_kernel` (`Δ := 0`). -/
theorem slack_certifies_fine_kernel_via_laxSim {S : Type u} {A : Type v} {B : Type v'} {C : Type w}
    (F : Frame S A C) (expand : B → List A)
    (stock : S → Nat) (thr stepDrop L : Nat) (σ : Nat → Nat) (strict : Becoming.Strict σ) {s₀ : S}
    (aligned : SpanAlignedBlocks F expand σ s₀)
    (spanBound : ∀ k, σ (k + 1) - σ k ≤ L)
    (drop : ∀ {u a w}, Reach F.P s₀ u → F.P.step u a w → stock u ≤ stock w + stepDrop)
    (blockKernel : Viability.Kernel (F.blocks expand).P
      (fun v => thr + stepDrop * (L - 1) ≤ stock v) s₀) :
    Viability.Kernel F.P (fun v => thr ≤ stock v) s₀ :=
  lax_kernel_of_kernel
    (blocksLaxSim F expand stock stepDrop L σ strict aligned spanBound drop)
    (guardQ := fun q => thr + stepDrop * (L - 1) ≤ q)
    (guardS := fun u => thr ≤ stock u)
    0 (Nat.le_refl 0)
    (fun q u gq hd =>
      have hd' : q - stock u ≤ stepDrop * (L - 1) :=
        Nat.le_trans hd (Nat.le_of_eq (Nat.zero_add _))
      le_of_add_le_add_right (stepDrop * (L - 1))
        (Nat.le_trans gq
          (Nat.le_trans (CoreHelpers.le_sub_add_nat q (stock u))
            (Nat.le_trans (Nat.add_le_add_right hd' (stock u))
              (Nat.le_of_eq (Nat.add_comm _ (stock u)))))))
    ⟨[], aligned.1.symm, .nil s₀⟩
    ((blockStockProcess_kernel_iff F expand stock (thr + stepDrop * (L - 1)) s₀).mpr blockKernel)

end LaxSimBridge

/-! ## Witness: `SlackShortWitness` -/

namespace SlackShortWitness

def need (_ : Bool) : Nat := 1

def use : Bool → Nat
  | true => 4
  | false => 2

def kids (_ : Unit) (b : Bool) : List Bool := [!b]

def giving (z : Nat) : Nat := cond (decide (1 ≤ z)) 3 0

def fineStep : List Bool × Nat → List Bool × Nat :=
  LineOnAStock.step need (kids ()) giving use

def frame : Frame (List Bool × Nat) Unit Unit :=
  ⟨Law.process fineStep, fun _ _ => True⟩

def expand (_ : Unit) : List Unit := [(), ()]

def thr : Nat := 5

theorem step_five_true : fineStep ([true], 5) = ([false], 4) := rfl
theorem step_four_false : fineStep ([false], 4) = ([true], 5) := rfl
theorem step_six_true : fineStep ([true], 6) = ([false], 5) := rfl
theorem step_five_false : fineStep ([false], 5) = ([true], 6) := rfl

private theorem blocks_step_iff {s t : List Bool × Nat} :
    (frame.blocks expand).P.step s () t ↔ t = fineStep (fineStep s) :=
  ⟨fun tr => match trace_cons_iff.mp tr with
    | ⟨m, s1, tail⟩ =>
      have s2 : t = fineStep m := trace_singleton_iff.mp tail
      s2.trans (congrArg fineStep s1),
   fun eq => eq ▸ .cons rfl (.cons rfl (.nil _))⟩

private theorem atFive_block_trace :
    ∀ {word : List Unit} {t : List Bool × Nat},
      Trace (frame.blocks expand).P ([true], 5) word t → t = ([true], 5) :=
  fun path => Invariant.trace (I := fun t => t = ([true], 5))
    (fun s _ _ step hs => by subst s; exact blocks_step_iff.mp step) path rfl

private theorem atSix_block_trace :
    ∀ {word : List Unit} {t : List Bool × Nat},
      Trace (frame.blocks expand).P ([true], 6) word t → t = ([true], 6) :=
  fun path => Invariant.trace (I := fun t => t = ([true], 6))
    (fun s _ _ step hs => by subst s; exact blocks_step_iff.mp step) path rfl

private theorem covered_pair_blocks {S : Type} (next : S → S) :
    ∀ (as : List Unit) (s t : S),
      Trace (Law.process next) s as t →
      ∃ v, Reach (Frame.blocks (Frame.mk (C := Unit) (Law.process next) (fun _ _ => True)) expand).P s v ∧
        ∃ b pre post, expand b = pre ++ post ∧ Trace (Law.process next) v pre t
  | [], s, _, tr =>
    ⟨s, Reach.refl _ s, (), [], [(), ()], rfl, tr⟩
  | [()], s, _, tr =>
    ⟨s, Reach.refl _ s, (), [()], [()], rfl, tr⟩
  | () :: () :: rest, s, t, tr =>
    match trace_cons_iff.mp tr with
    | ⟨_, s1, tail1⟩ => match trace_cons_iff.mp tail1 with
      | ⟨m2, s2, tail2⟩ =>
        have stepB : (Frame.blocks (Frame.mk (C := Unit) (Law.process next) (fun _ _ => True)) expand).P.step s () m2 :=
          .cons s1 (.cons s2 (.nil m2))
        match covered_pair_blocks next rest m2 t tail2 with
        | ⟨v, reachV, b, pre, post, eqWord, tracePre⟩ =>
          ⟨v, (Reach.of_step stepB).trans reachV, b, pre, post, eqWord, tracePre⟩

theorem atFive_block_kernel :
    Viability.Kernel (frame.blocks expand).P (fun s => thr ≤ s.2) ([true], 5) :=
  fun _ ⟨_, path⟩ => (atFive_block_trace path).symm ▸ Nat.le_refl 5

theorem atFive_block_keepable :
    Viability.Keepable (frame.blocks expand).P (fun s => thr ≤ s.2) ([true], 5) :=
  ⟨⟨fun _ => ([true], 5), fun _ => (), fun _ => blocks_step_iff.mpr rfl⟩,
   rfl, fun _ => Nat.le_refl 5⟩

theorem atFive_not_fine_kernel :
    ¬ Viability.Kernel frame.P (fun s => thr ≤ s.2) ([true], 5) :=
  fun k => absurd (k ([false], 4) (Reach.of_step (a := ()) step_five_true)) (by decide)

theorem atFive_not_fine_keepable :
    ¬ Viability.Keepable frame.P (fun s => thr ≤ s.2) ([true], 5) :=
  fun ⟨r, r0, held⟩ =>
    have eq1 : r.state 1 = ([false], 4) := (r.step 0).trans (congrArg fineStep r0)
    have h54 : 5 ≤ 4 := Eq.subst (motive := fun s => 5 ≤ s.2) eq1 (held 1)
    absurd h54 (by decide)

private theorem atSix_fine_reach_cases :
    ∀ {as : List Unit} {t : List Bool × Nat},
      Trace frame.P ([true], 6) as t → t = ([true], 6) ∨ t = ([false], 5) := by
  have closed : Invariant frame.P (fun t => t = ([true], 6) ∨ t = ([false], 5)) := by
    intro u _ t step hu
    rcases hu with rfl | rfl
    · exact Or.inr (step.trans step_six_true)
    · exact Or.inl (step.trans step_five_false)
  intro word t path
  exact closed.trace path (Or.inl rfl)

theorem atSix_fine_kernel_by_slack :
    Viability.Kernel frame.P (fun s => thr ≤ s.2) ([true], 6) :=
  slack_certifies_fine_kernel frame expand Prod.snd thr 1 2
    (fun t ⟨as, path⟩ => covered_pair_blocks fineStep as ([true], 6) t path)
    (fun {u _ w} reachU step =>
      match reachU with
      | ⟨_, tr⟩ =>
        match atSix_fine_reach_cases tr with
        | .inl hu => by
          subst hu
          have hw : w = ([false], 5) := step.trans step_six_true
          rw [hw]
          exact Nat.le_refl 6
        | .inr hu => by
          subst hu
          have hw : w = ([true], 6) := step.trans step_five_false
          rw [hw]
          exact Nat.le_succ_of_le (Nat.le_succ 5))
    (fun _ => Nat.le_refl 2)
    (fun _ ⟨_, path⟩ => (atSix_block_trace path).symm ▸ Nat.le_refl 6)

/-- Companion `LaxSim` proof of `atSix_fine_kernel_by_slack` via `slack_certifies_fine_kernel_via_laxSim`. -/
theorem atSix_fine_kernel_via_laxSim :
    Viability.Kernel frame.P (fun s => thr ≤ s.2) ([true], 6) :=
  slack_certifies_fine_kernel_via_laxSim frame expand Prod.snd thr 1 2 (fun k => 2 * k)
    (fun k => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
      (Nat.le_of_eq (Nat.mul_succ 2 k).symm))
    (spanAligned_of_uniform frame expand (by decide : 0 < 2) fun _ w _ _ =>
      match w with
      | [(), ()] => fun _ _ => ⟨(), rfl⟩
      | [] => fun h _ => False.elim (Nat.noConfusion h)
      | [_] => fun h _ => False.elim (Nat.noConfusion (Nat.succ.inj h))
      | _ :: _ :: _ :: _ => fun h _ => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))))
    (fun k => Nat.le_of_eq
      (Eq.subst (motive := fun x => x - 2 * k = 2) (Nat.mul_succ 2 k).symm
        (Nat.add_comm (2 * k) 2 ▸ Naturals.add_sub_cancel 2 (2 * k))))
    (fun {u _ w} reachU step =>
      match reachU with
      | ⟨_, tr⟩ =>
        match atSix_fine_reach_cases tr with
        | .inl hu => by
          subst hu
          have hw : w = ([false], 5) := step.trans step_six_true
          rw [hw]; exact Nat.le_refl 6
        | .inr hu => by
          subst hu
          have hw : w = ([true], 6) := step.trans step_five_false
          rw [hw]; exact Nat.le_succ_of_le (Nat.le_succ 5))
    (fun _ ⟨_, path⟩ => (atSix_block_trace path).symm ▸ Nat.le_refl 6)

/-- Combined `SlackShortWitness` summary: at `([true], 5)` both `Kernel` and `Keepable` hold on
`(frame.blocks expand).P` while both fail on `frame.P`; at `([true], 6)` `Kernel` holds on
`frame.P` via `slack_certifies_fine_kernel`. -/
theorem witness_summary :
    Viability.Kernel (frame.blocks expand).P (fun s => thr ≤ s.2) ([true], 5) ∧
      Viability.Keepable (frame.blocks expand).P (fun s => thr ≤ s.2) ([true], 5) ∧
      ¬ Viability.Kernel frame.P (fun s => thr ≤ s.2) ([true], 5) ∧
      ¬ Viability.Keepable frame.P (fun s => thr ≤ s.2) ([true], 5) ∧
      Viability.Kernel frame.P (fun s => thr ≤ s.2) ([true], 6) :=
  ⟨atFive_block_kernel, atFive_block_keepable,
   atFive_not_fine_kernel, atFive_not_fine_keepable,
   atSix_fine_kernel_by_slack⟩

end SlackShortWitness

/-! ## Pillar 3: The Pace–Margin Sandwich -/

section Pillar3

/-- Every step `t < k` along the `LineOnAStock` course under `kids g` draws at most `H`. -/
def UpperDraw {U R : Type} (need use : U → Nat) (kids : R → U → List U)
    (giving : Nat → Nat) (H : Nat) (g : R) (w : List U) (x k : Nat) : Prop :=
  ∀ t, t < k →
    LineOnAStock.taken use (LineOnAStock.course need (kids g) giving use (w, x) t).1 ≤ H

/-- While all needs along the course up to step `t < k` are met, the draw at step `t` is at
least `H₁`. -/
def LowerDrawWhileMet {U R : Type} (H₁ : Nat) (need : U → Nat) (kids : R → U → List U)
    (giving : Nat → Nat) (use : U → Nat) (g : R) (w : List U) (x k : Nat) : Prop :=
  ∀ t, t < k →
    (∀ j, j ≤ t → ∀ u, u ∈ (LineOnAStock.course need (kids g) giving use (w, x) j).1 →
      need u ≤ (LineOnAStock.course need (kids g) giving use (w, x) j).2) →
    H₁ ≤ LineOnAStock.taken use (LineOnAStock.course need (kids g) giving use (w, x) t).1

/-- Lower envelope of `line_envelope`: under `UpperDraw H g w x k` (with NO monotonicity of
`giving` assumed), the stock level at step `j ≤ k` is at least the zero-giving `RegimeMargin`
orbit under draw `H`. -/
theorem line_envelope_lower {U R : Type}
    {need use : U → Nat} {kids : R → U → List U} {giving : Nat → Nat}
    {H : Nat} {g : R} {w : List U} {x k : Nat}
    (upper : UpperDraw need use kids giving H g w x k) :
    ∀ j, j ≤ k →
      Law.orbit (RegimeMargin.step (fun _ => 0) H) x j ≤
        (LineOnAStock.course need (kids g) giving use (w, x) j).2
  | 0, _ => Nat.le_refl x
  | j + 1, le =>
    have jLt : j < k := Nat.lt_of_succ_le le
    have ih := line_envelope_lower upper j (Nat.le_of_lt jLt)
    have hDraw := upper j jLt
    have hSub : Law.orbit (RegimeMargin.step (fun _ => 0) H) x j - H ≤
        (LineOnAStock.course need (kids g) giving use (w, x) j).2 -
          LineOnAStock.taken use (LineOnAStock.course need (kids g) giving use (w, x) j).1 :=
      Nat.le_trans (Nat.sub_le_sub_right ih H)
        (Naturals.sub_antitone _ hDraw)
    Nat.le_trans hSub (Nat.le_add_right _ _)

/-- Upper envelope of `line_envelope`: under `FromNothing giving`, `AtMost giving Y`,
`LowerDrawWhileMet H₁ need g w x k`, and all steps `t < k` met, the stock level at step
`j ≤ k` is bounded above by the constant-`Y` `RegimeMargin` orbit under draw `H₁`. -/
theorem line_envelope_upper {U R : Type}
    {need use : U → Nat} {kids : R → U → List U} {giving : Nat → Nat}
    {Y H₁ : Nat} {g : R} {w : List U} {x k : Nat}
    (_nothing : RegimeMargin.FromNothing giving)
    (most : RegimeMargin.AtMost giving Y)
    (lower : LowerDrawWhileMet H₁ need kids giving use g w x k)
    (met : ∀ t, t < k → ∀ u,
      u ∈ (LineOnAStock.course need (kids g) giving use (w, x) t).1 →
      need u ≤ (LineOnAStock.course need (kids g) giving use (w, x) t).2) :
    ∀ j, j ≤ k →
      (LineOnAStock.course need (kids g) giving use (w, x) j).2 ≤
        Law.orbit (RegimeMargin.step (fun _ => Y) H₁) x j
  | 0, _ => Nat.le_refl x
  | j + 1, le =>
    have jLt : j < k := Nat.lt_of_succ_le le
    have ih := line_envelope_upper _nothing most lower met j (Nat.le_of_lt jLt)
    have hDraw := lower j jLt (fun i ile => met i (Nat.lt_of_le_of_lt ile jLt))
    have hSub :
        (LineOnAStock.course need (kids g) giving use (w, x) j).2 -
          LineOnAStock.taken use (LineOnAStock.course need (kids g) giving use (w, x) j).1 ≤
          Law.orbit (RegimeMargin.step (fun _ => Y) H₁) x j - H₁ :=
      Nat.le_trans (Naturals.sub_antitone _ hDraw) (Nat.sub_le_sub_right ih H₁)
    Nat.add_le_add hSub
      (most ((LineOnAStock.course need (kids g) giving use (w, x) j).2 -
        LineOnAStock.taken use (LineOnAStock.course need (kids g) giving use (w, x) j).1))

/-- **Line envelope (`line_envelope`)**: combines the lower envelope (with buffer consequence
`b + H * k ≤ x → b ≤ (orbit k).2`) and upper envelope. -/
theorem line_envelope {U R : Type}
    {need use : U → Nat} {kids : R → U → List U} {giving : Nat → Nat}
    {H Y H₁ : Nat} {g : R} {w : List U} {x k : Nat} :
    (UpperDraw need use kids giving H g w x k →
      Law.orbit (RegimeMargin.step (fun _ => 0) H) x k ≤
        (LineOnAStock.course need (kids g) giving use (w, x) k).2 ∧
      ∀ b, b + H * k ≤ x → b ≤ (LineOnAStock.course need (kids g) giving use (w, x) k).2) ∧
    (RegimeMargin.FromNothing giving → RegimeMargin.AtMost giving Y →
      LowerDrawWhileMet H₁ need kids giving use g w x k →
      (∀ t, t < k → ∀ u,
        u ∈ (LineOnAStock.course need (kids g) giving use (w, x) t).1 →
        need u ≤ (LineOnAStock.course need (kids g) giving use (w, x) t).2) →
      (LineOnAStock.course need (kids g) giving use (w, x) k).2 ≤
        Law.orbit (RegimeMargin.step (fun _ => Y) H₁) x k) :=
  ⟨fun upper =>
     ⟨line_envelope_lower upper k (Nat.le_refl k),
      fun _ early =>
        Nat.le_trans (RegimeMargin.not_before (fun _ => 0) early)
          (line_envelope_lower upper k (Nat.le_refl k))⟩,
   fun nothing most lower met =>
     line_envelope_upper nothing most lower met k (Nat.le_refl k)⟩

private theorem pacedCourse_cap_inv {A U R : Type}
    {fA : A → R → A} {need : U → Nat} {kids : R → U → List U}
    {giving : Nat → Nat} {use : U → Nat}
    {h : StockState A U → R → R} {reads : Nat → Bool}
    {hi : Nat} (keeps0 : RegimeMargin.Keeps giving 0 hi)
    (c : StockState A U × R) (high0 : c.1.2.2 ≤ hi) :
    ∀ t, (pacedCourse fA need kids giving use h reads c t).1.2.2 ≤ hi
  | 0 => high0
  | t + 1 =>
    have ih := pacedCourse_cap_inv keeps0 c high0 t
    have succEq := Pace.paced_succ (f := fineStep fA need kids giving use)
      (h := h) (reads := reads) c t
    have stepLevel : (pacedCourse fA need kids giving use h reads c (t + 1)).1.2.2 =
        RegimeMargin.step giving
          (LineOnAStock.taken use (pacedCourse fA need kids giving use h reads c t).1.2.1)
          (pacedCourse fA need kids giving use h reads c t).1.2.2 := by
      dsimp only [pacedCourse]
      rw [succEq]
      cases reads t <;> rfl
    Eq.subst (motive := (· ≤ hi)) stepLevel.symm
      (TurningInTime.kept_within keeps0 _ ih)

private theorem pacedCourse_rule_persists {A U R : Type}
    {fA : A → R → A} {need : U → Nat} {kids : R → U → List U}
    {giving : Nat → Nat} {use : U → Nat}
    {h : StockState A U → R → R} {reads : Nat → Bool}
    {c : StockState A U × R} {g_safe : R}
    (persists : ∀ s, h s g_safe = g_safe) {t0 : Nat}
    (atT0 : (pacedCourse fA need kids giving use h reads c t0).2 = g_safe) :
    ∀ m, (pacedCourse fA need kids giving use h reads c (t0 + m)).2 = g_safe
  | 0 => atT0
  | m + 1 => by
    have ih := pacedCourse_rule_persists persists atT0 m
    have succEq := Pace.paced_succ (f := fineStep fA need kids giving use)
      (h := h) (reads := reads) c (t0 + m)
    show (pacedCourse fA need kids giving use h reads c (t0 + m + 1)).2 = g_safe
    dsimp only [pacedCourse]
    rw [succEq]
    cases reads (t0 + m) with
    | false => exact ih
    | true =>
      show h (pacedCourse fA need kids giving use h reads c (t0 + m)).1
        (pacedCourse fA need kids giving use h reads c (t0 + m)).2 = g_safe
      rw [ih]
      exact persists _

private theorem safe_step_maintains_bounds {giving : Nat → Nat} {H₂ y₂ hi D x : Nat}
    (keeps0 : RegimeMargin.Keeps giving 0 hi)
    (meets2 : RegimeMargin.Meets giving H₂ y₂ hi)
    (room : H₂ + H₂ + y₂ ≤ hi)
    (dLe : D ≤ H₂) (low : H₂ + y₂ ≤ x) (high : x ≤ hi) :
    H₂ + y₂ ≤ RegimeMargin.step giving D x ∧ RegimeMargin.step giving D x ≤ hi := by
  refine ⟨?_, TurningInTime.kept_within keeps0 D high⟩
  rcases Nat.lt_or_ge hi ((x - D) + H₂) with over | within
  · have hRoom : H₂ + y₂ + H₂ ≤ (x - D) + H₂ :=
      Nat.le_trans
        (Nat.le_of_eq ((Nat.add_assoc H₂ y₂ H₂).trans
          ((congrArg (H₂ + ·) (Nat.add_comm y₂ H₂)).trans (Nat.add_assoc H₂ H₂ y₂).symm)))
        (Nat.le_trans room (Nat.le_of_lt over))
    exact Nat.le_trans (le_of_add_le_add_right H₂ hRoom) (Nat.le_add_right (x - D) _)
  · have hH2 : H₂ ≤ x := Nat.le_trans (Nat.le_add_right H₂ y₂) low
    have yLe : y₂ ≤ x - D :=
      Nat.le_trans
        (Naturals.le_of_add_le_add_left (k := H₂)
          (Nat.le_trans low (Nat.le_of_eq (Naturals.add_sub_of_le hH2).symm)))
        (Naturals.sub_antitone x dLe)
    have hGive : H₂ ≤ giving (x - D) := meets2 (x - D) yLe within
    have hDLeX : D ≤ x := Nat.le_trans dLe hH2
    calc H₂ + y₂ ≤ x := low
      _ = (x - D) + D := (Naturals.sub_add_cancel hDLeX).symm
      _ ≤ (x - D) + H₂ := Nat.add_le_add_left dLe (x - D)
      _ ≤ (x - D) + giving (x - D) := Nat.add_le_add_left hGive (x - D)

private theorem safe_step_maintains_bounds_exact {giving : Nat → Nat} {H₂ y₂ hi x : Nat}
    (meets2 : RegimeMargin.Meets giving H₂ y₂ hi)
    (keeps2 : RegimeMargin.Keeps giving H₂ hi)
    (low : H₂ + y₂ ≤ x) (high : x ≤ hi) :
    H₂ + y₂ ≤ RegimeMargin.step giving H₂ x ∧ RegimeMargin.step giving H₂ x ≤ hi :=
  have h1 := RegimeMargin.holds meets2 keeps2 low high 1
  ⟨Nat.le_trans low h1.1, h1.2⟩

private theorem course_prefix_all_met {U R : Type}
    {need use : U → Nat} {kids : R → U → List U} {giving : Nat → Nat}
    {H₁ H₂ y₂ L : Nat} {g : R} {w₀ : List U} {x₀ : Nat}
    (upper : UpperDraw need use kids giving H₁ g w₀ x₀ (L + 1))
    (budget : H₂ + y₂ + H₁ * (L + 1) ≤ x₀)
    (needsPos : ∀ u, 0 < need u ∧ need u ≤ H₂ + y₂) :
    ∀ t, t ≤ L →
      H₂ + y₂ ≤ (LineOnAStock.course need (kids g) giving use (w₀, x₀) t).2 ∧
      ∀ u, u ∈ (LineOnAStock.course need (kids g) giving use (w₀, x₀) t).1 →
        need u ≤ (LineOnAStock.course need (kids g) giving use (w₀, x₀) t).2 := by
  intro t tLe
  have hMul : H₁ * t ≤ H₁ * (L + 1) := Nat.mul_le_mul_left H₁ (Nat.le_succ_of_le tLe)
  have hEarly : H₂ + y₂ + H₁ * t ≤ x₀ := Nat.le_trans (Nat.add_le_add_left hMul (H₂ + y₂)) budget
  have hLvl : H₂ + y₂ ≤ (LineOnAStock.course need (kids g) giving use (w₀, x₀) t).2 :=
    Nat.le_trans (RegimeMargin.not_before (fun _ => 0) hEarly)
      (line_envelope_lower upper t (Nat.le_succ_of_le tLe))
  exact ⟨hLvl, fun u _ => Nat.le_trans (needsPos u).2 hLvl⟩

/-- **Theorem 3A (`pace_margin_feasibility_window`).** When the reading cadence satisfies
`2 * N - 1 ≤ L` (`Pace.StretchFixes O N L`), the initial level carries the lag-buffered margin
`H₂ + y₂ + H₁ * (L + 1) ≤ x₀ ≤ hi` with `H₂ + H₂ + y₂ ≤ hi`, the rule switches to `g_safe` at
`σ 1 = L` and persists, and the safe phase keeps `taken ≤ H₂` closed under `allKids (kids g_safe)`,
every fine step `t ≥ L + 1` stays in `[H₂ + y₂, hi]` and `LineOnAStock.Goes need (w_t, x_t)`. -/
theorem pace_margin_feasibility_window {A U R O : Type}
    {fA : A → R → A} {need : U → Nat} {kids : R → U → List U}
    {giving : Nat → Nat} {use : U → Nat}
    {h : StockState A U → R → R} {reads : Nat → Bool} {σ : Nat → Nat}
    {N L H₁ H₂ y₂ hi : Nat} {x_o y_o : O} (two : x_o ≠ y_o)
    (σ0 : σ 0 = 0) (σ1 : σ 1 = L)
    (strict : Becoming.Strict σ) (cadence : ReadAtSpanEnd σ reads)
    (paceOK : 2 * N - 1 ≤ L)
    {a₀ : A} {w₀ : List U} {x₀ : Nat} {g_bad g_safe : R}
    (high0 : x₀ ≤ hi)
    (keeps0 : RegimeMargin.Keeps giving 0 hi)
    (_short2 : RegimeMargin.Short giving H₂ y₂)
    (meets2 : RegimeMargin.Meets giving H₂ y₂ hi)
    (_keeps2 : RegimeMargin.Keeps giving H₂ hi)
    (room : H₂ + H₂ + y₂ ≤ hi)
    (needsPos : ∀ u, 0 < need u ∧ need u ≤ H₂ + y₂)
    (ne0 : w₀ ≠ [])
    (hasKids : ∀ g u, kids g u ≠ [])
    (safeEntry : LineOnAStock.taken use
      (LineOnAStock.allKids (kids g_safe) (LineOnAStock.generation (kids g_bad) L w₀)) ≤ H₂)
    (safeClose : ∀ w, LineOnAStock.taken use w ≤ H₂ →
      LineOnAStock.taken use (LineOnAStock.allKids (kids g_safe) w) ≤ H₂)
    (upperBad : UpperDraw need use kids giving H₁ g_bad w₀ x₀ (L + 1))
    (budget : H₂ + y₂ + H₁ * (L + 1) ≤ x₀)
    (switches : (pacedCourse fA need kids giving use h reads ((a₀, (w₀, x₀)), g_bad) (σ 1)).2 =
      g_safe)
    (persists : ∀ s, h s g_safe = g_safe) :
    Pace.StretchFixes O N L ∧
      ∀ t, L + 1 ≤ t →
        H₂ + y₂ ≤ (pacedCourse fA need kids giving use h reads ((a₀, (w₀, x₀)), g_bad) t).1.2.2 ∧
        (pacedCourse fA need kids giving use h reads ((a₀, (w₀, x₀)), g_bad) t).1.2.2 ≤ hi ∧
        LineOnAStock.Goes need
          (pacedCourse fA need kids giving use h reads ((a₀, (w₀, x₀)), g_bad) t).1.2 := by
  let c : StockState A U × R := ((a₀, (w₀, x₀)), g_bad)
  have stretchFixes : Pace.StretchFixes O N L :=
    (Pace.pace_law two N L).mpr ((congrArg (· - 1) (Naturals.two_mul N)).symm ▸ paceOK)
  have trans0 := paced_block_transition (fA := fA) (need := need) (kids := kids)
    (giving := giving) (use := use) (h := h) strict cadence c 0
  have at0 : (pacedCourse fA need kids giving use h reads c (σ 0)).2 = g_bad := by
    rw [σ0]; rfl
  have at0st : (pacedCourse fA need kids giving use h reads c (σ 0)).1 = (a₀, (w₀, x₀)) := by
    rw [σ0]; rfl
  have atL_stock : (pacedCourse fA need kids giving use h reads c L).1.2 =
      LineOnAStock.course need (kids g_bad) giving use (w₀, x₀) L := by
    have h1 := trans0.1
    rw [at0, at0st, σ1, σ0, Nat.sub_zero] at h1
    change (pacedCourse fA need kids giving use h reads c L).1.2 = _
    rw [h1]
    exact fineStep_orbit_snd (a₀, (w₀, x₀)) g_bad L
  have badMet : ∀ t, t ≤ L →
      H₂ + y₂ ≤ (LineOnAStock.course need (kids g_bad) giving use (w₀, x₀) t).2 ∧
      ∀ u, u ∈ (LineOnAStock.course need (kids g_bad) giving use (w₀, x₀) t).1 →
        need u ≤ (LineOnAStock.course need (kids g_bad) giving use (w₀, x₀) t).2 :=
    course_prefix_all_met upperBad budget needsPos
  have wL_eq : (pacedCourse fA need kids giving use h reads c L).1.2.1 =
      LineOnAStock.generation (kids g_bad) L w₀ :=
    (congrArg Prod.fst atL_stock).trans
      (LineOnAStock.way_while_met fun j lt => (badMet j (Nat.le_of_lt lt)).2)
  have wL_ne : (pacedCourse fA need kids giving use h reads c L).1.2.1 ≠ [] := by
    rw [wL_eq]
    rcases LineOnAStock.mem_of_ne_nil ne0 with ⟨v0, mv0⟩
    rcases LineOnAStock.generation_mem (hasKids g_bad) mv0 L with ⟨u, mu⟩
    exact fun e => nomatch (e ▸ mu)
  have xL_low : H₂ + y₂ ≤ (pacedCourse fA need kids giving use h reads c L).1.2.2 := by
    rw [atL_stock]
    exact (badMet L (Nat.le_refl L)).1
  have atL_rule : (pacedCourse fA need kids giving use h reads c L).2 = g_safe :=
    σ1 ▸ switches
  have succL : pacedCourse fA need kids giving use h reads c (L + 1) =
      Pace.turn (fineStep fA need kids giving use) h (reads L)
        (pacedCourse fA need kids giving use h reads c L) :=
    Pace.paced_succ c L
  have stepL_stock : (pacedCourse fA need kids giving use h reads c (L + 1)).1.2 =
      LineOnAStock.step need (kids g_safe) giving use
        (pacedCourse fA need kids giving use h reads c L).1.2 := by
    rw [succL]
    cases reads L with
    | false => show (fineStep fA need kids giving use _ _).2 = _; rw [atL_rule]; rfl
    | true => show (fineStep fA need kids giving use _ _).2 = _; rw [atL_rule]; rfl
  have xL1_eq : (pacedCourse fA need kids giving use h reads c (L + 1)).1.2.2 =
      (LineOnAStock.course need (kids g_bad) giving use (w₀, x₀) (L + 1)).2 := by
    rw [stepL_stock, atL_stock]
    rfl
  have xL1_low : H₂ + y₂ ≤ (pacedCourse fA need kids giving use h reads c (L + 1)).1.2.2 := by
    rw [xL1_eq]
    exact Nat.le_trans (RegimeMargin.not_before (fun _ => 0) budget)
      (line_envelope_lower upperBad (L + 1) (Nat.le_refl (L + 1)))
  have wL1_eq : (pacedCourse fA need kids giving use h reads c (L + 1)).1.2.1 =
      LineOnAStock.allKids (kids g_safe) (LineOnAStock.generation (kids g_bad) L w₀) := by
    rw [stepL_stock]
    show LineOnAStock.after need (kids g_safe)
      (pacedCourse fA need kids giving use h reads c L).1.2.1
      (pacedCourse fA need kids giving use h reads c L).1.2.2 = _
    rw [LineOnAStock.after_of_met (fun u mu => Nat.le_trans (needsPos u).2 xL_low), wL_eq]
  have wL1_ne : (pacedCourse fA need kids giving use h reads c (L + 1)).1.2.1 ≠ [] := by
    rcases LineOnAStock.mem_of_ne_nil wL_ne with ⟨u, mu⟩
    rcases LineOnAStock.mem_of_ne_nil (hasKids g_safe u) with ⟨k, mk⟩
    rw [wL1_eq, ← wL_eq]
    have memAll : k ∈ LineOnAStock.allKids (kids g_safe)
        (pacedCourse fA need kids giving use h reads c L).1.2.1 :=
      LineOnAStock.mem_allKids_iff.mpr ⟨u, mu, mk⟩
    exact fun e => nomatch (e ▸ memAll)
  have wL1_draw : LineOnAStock.taken use
      (pacedCourse fA need kids giving use h reads c (L + 1)).1.2.1 ≤ H₂ := by
    rw [wL1_eq]
    exact safeEntry
  have invSafe : ∀ m,
      (pacedCourse fA need kids giving use h reads c (L + 1 + m)).2 = g_safe ∧
      H₂ + y₂ ≤ (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2.2 ∧
      (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2.2 ≤ hi ∧
      (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2.1 ≠ [] ∧
      LineOnAStock.taken use
        (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2.1 ≤ H₂ := by
    intro m
    induction m with
    | zero =>
      exact ⟨pacedCourse_rule_persists persists atL_rule 1,
             xL1_low,
             pacedCourse_cap_inv keeps0 c high0 (L + 1),
             wL1_ne,
             wL1_draw⟩
    | succ m ih =>
      rcases ih with ⟨rEq, xLow, xHigh, wNe, wDraw⟩
      have ruleNext : (pacedCourse fA need kids giving use h reads c (L + 1 + (m + 1))).2 =
          g_safe :=
        Eq.subst (motive := fun n => (pacedCourse fA need kids giving use h reads c n).2 = g_safe)
          (Nat.add_assoc L 1 (m + 1)).symm
          (pacedCourse_rule_persists persists atL_rule (1 + (m + 1)))
      have succM := Pace.paced_succ (f := fineStep fA need kids giving use)
        (h := h) (reads := reads) c (L + 1 + m)
      have stepM : (pacedCourse fA need kids giving use h reads c (L + 1 + (m + 1))).1.2 =
          LineOnAStock.step need (kids g_safe) giving use
            (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2 := by
        show (pacedCourse fA need kids giving use h reads c (L + 1 + m + 1)).1.2 = _
        dsimp only [pacedCourse]
        rw [succM]
        cases reads (L + 1 + m) <;>
          (show (fineStep fA need kids giving use _ _).2 = _; rw [rEq]; rfl)
      have bounds := safe_step_maintains_bounds keeps0 meets2 room wDraw xLow xHigh
      have wNextEq : (pacedCourse fA need kids giving use h reads c (L + 1 + (m + 1))).1.2.1 =
          LineOnAStock.allKids (kids g_safe)
            (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2.1 := by
        rw [stepM]
        exact LineOnAStock.after_of_met (fun u _ => Nat.le_trans (needsPos u).2 xLow)
      have wNextNe : (pacedCourse fA need kids giving use h reads c (L + 1 + (m + 1))).1.2.1 ≠ [] := by
        rcases LineOnAStock.mem_of_ne_nil wNe with ⟨u, mu⟩
        rcases LineOnAStock.mem_of_ne_nil (hasKids g_safe u) with ⟨k, mk⟩
        rw [wNextEq]
        have mkAll := LineOnAStock.mem_allKids_iff.mpr ⟨u, mu, mk⟩
        exact fun e => nomatch (e ▸ mkAll)
      have wNextDraw : LineOnAStock.taken use
          (pacedCourse fA need kids giving use h reads c (L + 1 + (m + 1))).1.2.1 ≤ H₂ := by
        rw [wNextEq]
        exact safeClose _ wDraw
      have xNextLow : H₂ + y₂ ≤
          (pacedCourse fA need kids giving use h reads c (L + 1 + (m + 1))).1.2.2 := by
        rw [stepM]
        exact bounds.1
      have xNextHigh :
          (pacedCourse fA need kids giving use h reads c (L + 1 + (m + 1))).1.2.2 ≤ hi := by
        rw [stepM]
        exact bounds.2
      exact ⟨ruleNext, xNextLow, xNextHigh, wNextNe, wNextDraw⟩
  refine ⟨stretchFixes, fun t tGe => ?_⟩
  rcases le_dest tGe with ⟨m, ht⟩
  rw [ht]
  rcases invSafe m with ⟨_, xLow, xHigh, wNe, _⟩
  rcases LineOnAStock.mem_of_ne_nil wNe with ⟨u, mu⟩
  exact ⟨xLow, xHigh, ⟨u, mu, Nat.le_trans (needsPos u).2 xLow⟩⟩

/-- Exact-draw variant of `pace_margin_feasibility_window` (without `H₂ + H₂ + y₂ ≤ hi`):
when the safe phase maintains exact draw `taken = H₂`, `RegimeMargin.Meets giving H₂ y₂ hi` and
`RegimeMargin.Keeps giving H₂ hi` directly preserve `[H₂ + y₂, hi]`. -/
theorem pace_margin_feasibility_window_exact {A U R O : Type}
    {fA : A → R → A} {need : U → Nat} {kids : R → U → List U}
    {giving : Nat → Nat} {use : U → Nat}
    {h : StockState A U → R → R} {reads : Nat → Bool} {σ : Nat → Nat}
    {N L H₁ H₂ y₂ hi : Nat} {x_o y_o : O} (two : x_o ≠ y_o)
    (σ0 : σ 0 = 0) (σ1 : σ 1 = L)
    (strict : Becoming.Strict σ) (cadence : ReadAtSpanEnd σ reads)
    (paceOK : 2 * N - 1 ≤ L)
    {a₀ : A} {w₀ : List U} {x₀ : Nat} {g_bad g_safe : R}
    (high0 : x₀ ≤ hi)
    (keeps0 : RegimeMargin.Keeps giving 0 hi)
    (_short2 : RegimeMargin.Short giving H₂ y₂)
    (meets2 : RegimeMargin.Meets giving H₂ y₂ hi)
    (keeps2 : RegimeMargin.Keeps giving H₂ hi)
    (needsPos : ∀ u, 0 < need u ∧ need u ≤ H₂ + y₂)
    (ne0 : w₀ ≠ [])
    (hasKids : ∀ g u, kids g u ≠ [])
    (safeEntry : LineOnAStock.taken use
      (LineOnAStock.allKids (kids g_safe) (LineOnAStock.generation (kids g_bad) L w₀)) = H₂)
    (safeClose : ∀ w, LineOnAStock.taken use w = H₂ →
      LineOnAStock.taken use (LineOnAStock.allKids (kids g_safe) w) = H₂)
    (upperBad : UpperDraw need use kids giving H₁ g_bad w₀ x₀ (L + 1))
    (budget : H₂ + y₂ + H₁ * (L + 1) ≤ x₀)
    (switches : (pacedCourse fA need kids giving use h reads ((a₀, (w₀, x₀)), g_bad) (σ 1)).2 =
      g_safe)
    (persists : ∀ s, h s g_safe = g_safe) :
    Pace.StretchFixes O N L ∧
      ∀ t, L + 1 ≤ t →
        H₂ + y₂ ≤ (pacedCourse fA need kids giving use h reads ((a₀, (w₀, x₀)), g_bad) t).1.2.2 ∧
        (pacedCourse fA need kids giving use h reads ((a₀, (w₀, x₀)), g_bad) t).1.2.2 ≤ hi ∧
        LineOnAStock.Goes need
          (pacedCourse fA need kids giving use h reads ((a₀, (w₀, x₀)), g_bad) t).1.2 := by
  let c : StockState A U × R := ((a₀, (w₀, x₀)), g_bad)
  have stretchFixes : Pace.StretchFixes O N L :=
    (Pace.pace_law two N L).mpr ((congrArg (· - 1) (Naturals.two_mul N)).symm ▸ paceOK)
  have trans0 := paced_block_transition (fA := fA) (need := need) (kids := kids)
    (giving := giving) (use := use) (h := h) strict cadence c 0
  have at0 : (pacedCourse fA need kids giving use h reads c (σ 0)).2 = g_bad := by
    rw [σ0]; rfl
  have at0st : (pacedCourse fA need kids giving use h reads c (σ 0)).1 = (a₀, (w₀, x₀)) := by
    rw [σ0]; rfl
  have atL_stock : (pacedCourse fA need kids giving use h reads c L).1.2 =
      LineOnAStock.course need (kids g_bad) giving use (w₀, x₀) L := by
    have h1 := trans0.1
    rw [at0, at0st, σ1, σ0, Nat.sub_zero] at h1
    change (pacedCourse fA need kids giving use h reads c L).1.2 = _
    rw [h1]
    exact fineStep_orbit_snd (a₀, (w₀, x₀)) g_bad L
  have badMet := course_prefix_all_met upperBad budget needsPos
  have wL_eq : (pacedCourse fA need kids giving use h reads c L).1.2.1 =
      LineOnAStock.generation (kids g_bad) L w₀ :=
    (congrArg Prod.fst atL_stock).trans
      (LineOnAStock.way_while_met fun j lt => (badMet j (Nat.le_of_lt lt)).2)
  have wL_ne : (pacedCourse fA need kids giving use h reads c L).1.2.1 ≠ [] := by
    rw [wL_eq]
    rcases LineOnAStock.mem_of_ne_nil ne0 with ⟨v0, mv0⟩
    rcases LineOnAStock.generation_mem (hasKids g_bad) mv0 L with ⟨u, mu⟩
    exact fun e => nomatch (e ▸ mu)
  have xL_low : H₂ + y₂ ≤ (pacedCourse fA need kids giving use h reads c L).1.2.2 := by
    rw [atL_stock]
    exact (badMet L (Nat.le_refl L)).1
  have atL_rule : (pacedCourse fA need kids giving use h reads c L).2 = g_safe :=
    σ1 ▸ switches
  have succL := Pace.paced_succ (f := fineStep fA need kids giving use) (h := h) (reads := reads) c L
  have stepL_stock : (pacedCourse fA need kids giving use h reads c (L + 1)).1.2 =
      LineOnAStock.step need (kids g_safe) giving use
        (pacedCourse fA need kids giving use h reads c L).1.2 := by
    dsimp only [pacedCourse]
    rw [succL]
    cases reads L <;> (show (fineStep fA need kids giving use _ _).2 = _; rw [atL_rule]; rfl)
  have xL1_low : H₂ + y₂ ≤ (pacedCourse fA need kids giving use h reads c (L + 1)).1.2.2 := by
    have xL1_eq : (pacedCourse fA need kids giving use h reads c (L + 1)).1.2.2 =
        (LineOnAStock.course need (kids g_bad) giving use (w₀, x₀) (L + 1)).2 := by
      rw [stepL_stock, atL_stock]; rfl
    rw [xL1_eq]
    exact Nat.le_trans (RegimeMargin.not_before (fun _ => 0) budget)
      (line_envelope_lower upperBad (L + 1) (Nat.le_refl (L + 1)))
  have wL1_eq : (pacedCourse fA need kids giving use h reads c (L + 1)).1.2.1 =
      LineOnAStock.allKids (kids g_safe) (LineOnAStock.generation (kids g_bad) L w₀) := by
    rw [stepL_stock]
    show LineOnAStock.after need (kids g_safe)
      (pacedCourse fA need kids giving use h reads c L).1.2.1
      (pacedCourse fA need kids giving use h reads c L).1.2.2 = _
    rw [LineOnAStock.after_of_met (fun u mu => Nat.le_trans (needsPos u).2 xL_low), wL_eq]
  have wL1_ne : (pacedCourse fA need kids giving use h reads c (L + 1)).1.2.1 ≠ [] := by
    rcases LineOnAStock.mem_of_ne_nil wL_ne with ⟨u, mu⟩
    rcases LineOnAStock.mem_of_ne_nil (hasKids g_safe u) with ⟨k, mk⟩
    rw [wL1_eq, ← wL_eq]
    have memAll := LineOnAStock.mem_allKids_iff.mpr ⟨u, mu, mk⟩
    exact fun e => nomatch (e ▸ memAll)
  have wL1_draw : LineOnAStock.taken use
      (pacedCourse fA need kids giving use h reads c (L + 1)).1.2.1 = H₂ := by
    rw [wL1_eq]
    exact safeEntry
  have invSafe : ∀ m,
      (pacedCourse fA need kids giving use h reads c (L + 1 + m)).2 = g_safe ∧
      H₂ + y₂ ≤ (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2.2 ∧
      (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2.2 ≤ hi ∧
      (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2.1 ≠ [] ∧
      LineOnAStock.taken use
        (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2.1 = H₂ := by
    intro m
    induction m with
    | zero =>
      exact ⟨pacedCourse_rule_persists persists atL_rule 1,
             xL1_low,
             pacedCourse_cap_inv keeps0 c high0 (L + 1),
             wL1_ne,
             wL1_draw⟩
    | succ m ih =>
      rcases ih with ⟨rEq, xLow, xHigh, wNe, wDraw⟩
      have ruleNext : (pacedCourse fA need kids giving use h reads c (L + 1 + (m + 1))).2 =
          g_safe :=
        Eq.subst (motive := fun n => (pacedCourse fA need kids giving use h reads c n).2 = g_safe)
          (Nat.add_assoc L 1 (m + 1)).symm
          (pacedCourse_rule_persists persists atL_rule (1 + (m + 1)))
      have succM := Pace.paced_succ (f := fineStep fA need kids giving use)
        (h := h) (reads := reads) c (L + 1 + m)
      have stepM : (pacedCourse fA need kids giving use h reads c (L + 1 + (m + 1))).1.2 =
          LineOnAStock.step need (kids g_safe) giving use
            (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2 := by
        show (pacedCourse fA need kids giving use h reads c (L + 1 + m + 1)).1.2 = _
        dsimp only [pacedCourse]
        rw [succM]
        cases reads (L + 1 + m) <;>
          (show (fineStep fA need kids giving use _ _).2 = _; rw [rEq]; rfl)
      have xStepEq : (LineOnAStock.step need (kids g_safe) giving use
          (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2).2 =
          RegimeMargin.step giving H₂
            (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2.2 := by
        show RegimeMargin.step giving (LineOnAStock.taken use _) _ = _
        rw [wDraw]
      have bounds := safe_step_maintains_bounds_exact meets2 keeps2 xLow xHigh
      have wNextEq : (pacedCourse fA need kids giving use h reads c (L + 1 + (m + 1))).1.2.1 =
          LineOnAStock.allKids (kids g_safe)
            (pacedCourse fA need kids giving use h reads c (L + 1 + m)).1.2.1 := by
        rw [stepM]
        exact LineOnAStock.after_of_met (fun u _ => Nat.le_trans (needsPos u).2 xLow)
      have wNextNe : (pacedCourse fA need kids giving use h reads c (L + 1 + (m + 1))).1.2.1 ≠ [] := by
        rcases LineOnAStock.mem_of_ne_nil wNe with ⟨u, mu⟩
        rcases LineOnAStock.mem_of_ne_nil (hasKids g_safe u) with ⟨k, mk⟩
        rw [wNextEq]
        have mkAll := LineOnAStock.mem_allKids_iff.mpr ⟨u, mu, mk⟩
        exact fun e => nomatch (e ▸ mkAll)
      have wNextDraw : LineOnAStock.taken use
          (pacedCourse fA need kids giving use h reads c (L + 1 + (m + 1))).1.2.1 = H₂ := by
        rw [wNextEq]
        exact safeClose _ wDraw
      exact ⟨ruleNext, by rw [stepM, xStepEq]; exact bounds.1,
             by rw [stepM, xStepEq]; exact bounds.2, wNextNe, wNextDraw⟩
  refine ⟨stretchFixes, fun t tGe => ?_⟩
  rcases le_dest tGe with ⟨m, ht⟩
  rw [ht]
  rcases invSafe m with ⟨_, xLow, xHigh, wNe, _⟩
  rcases LineOnAStock.mem_of_ne_nil wNe with ⟨u, mu⟩
  exact ⟨xLow, xHigh, ⟨u, mu, Nat.le_trans (needsPos u).2 xLow⟩⟩

/-- **Pace-margin `CutAt` turnaround window (`Kernel.FiniteCounting.CutAt`):**
for any positive threshold `0 < H₂ + y₂ ≤ x₀` and monotone per-step worst-case drain `t ↦ H₁ * t`,
surviving margin `H₂ + y₂ ≤ x₀ - H₁ * t` is antitone (`monotone_reserve_antitone`), admits a unique
`CutAt` deadline `K`, satisfies `H₂ + y₂ + H₁ * (t + δ) ≤ x₀ ↔ t + δ < K` (`CutAt.turn_in_time_iff`),
and breaches `x₀ - H₁ * (t + δ) < H₂ + y₂` whenever `K ≤ t + δ` (`CutAt.late_turn_fails` +
`late_margin_breach`). -/
theorem pace_margin_cutAt_window {H₁ H₂ y₂ x₀ : Nat}
    (hPosFloor : 0 < H₂ + y₂) (hInit : H₂ + y₂ ≤ x₀) (hPosDrain : 0 < H₁) :
    ∃ K, Kernel.FiniteCounting.CutAt (fun t => H₂ + y₂ ≤ x₀ - H₁ * t) K ∧
      (∀ t δ, H₂ + y₂ + H₁ * (t + δ) ≤ x₀ ↔ t + δ < K) ∧
      (∀ t δ, K ≤ t + δ → x₀ - H₁ * (t + δ) < H₂ + y₂) := by
  have hMono : Kernel.FiniteCounting.MonotoneNat (fun t => H₁ * t) :=
    fun _ _ hle => Nat.mul_le_mul_left H₁ hle
  have hAnti : Kernel.FiniteCounting.AntitoneNat (fun t => H₂ + y₂ ≤ x₀ - H₁ * t) :=
    Kernel.FiniteCounting.monotone_reserve_antitone hPosFloor hInit hMono
  have hPast : ¬ (H₂ + y₂ ≤ x₀ - H₁ * (x₀ + 1)) := by
    have hGt : x₀ < H₁ * (x₀ + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self x₀)
        (Nat.le_trans (Nat.le_of_eq (Nat.one_mul (x₀ + 1)).symm)
          (Nat.mul_le_mul_right (x₀ + 1) hPosDrain))
    have hZero : x₀ - H₁ * (x₀ + 1) = 0 := sub_eq_zero_of_le (Nat.le_of_lt hGt)
    exact fun h => Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hPosFloor (hZero ▸ h))
  obtain ⟨K, _, hCut⟩ := Kernel.FiniteCounting.cutAt_of_past
    (Rec := fun t => H₂ + y₂ ≤ x₀ - H₁ * t)
    (fun t => match Nat.decLe (H₂ + y₂) (x₀ - H₁ * t) with
      | isTrue h => .inl h
      | isFalse h => .inr h)
    hPast
  refine ⟨K, hCut, fun t δ => ?_, fun t δ hLate => ?_⟩
  · have hTurn := hCut.turn_in_time_iff hAnti t δ
    have hMarg := Kernel.FiniteCounting.reserve_margin_viable_iff (d := H₁ * (t + δ)) hPosFloor hInit
    exact ⟨fun hBud => hTurn.mp (hMarg.mpr (Naturals.le_sub_of_add_le (Nat.add_comm (H₂ + y₂) _ ▸ hBud))),
      fun hLt =>
        have hSub : H₁ * (t + δ) ≤ x₀ - (H₂ + y₂) := hMarg.mp (hTurn.mpr hLt)
        Nat.le_trans (Nat.add_le_add_left hSub (H₂ + y₂))
          (Nat.le_of_eq ((Nat.add_comm _ _).trans (Naturals.sub_add_cancel hInit)))⟩
  · have hFail := hCut.late_turn_fails hAnti hLate
    have hOver : x₀ - (H₂ + y₂) < H₁ * (t + δ) :=
      Nat.lt_of_not_ge fun h => hFail ((Kernel.FiniteCounting.reserve_margin_viable_iff hPosFloor hInit).mpr h)
    exact Kernel.FiniteCounting.late_margin_breach hPosFloor hInit hOver

private theorem not_goes_of_zero {U : Type} {need : U → Nat}
    (needsPos : ∀ u, 0 < need u) (w : List U) :
    ¬ LineOnAStock.Goes need (w, 0) :=
  fun ⟨u, _, le⟩ => Nat.not_le_of_gt (needsPos u) le

private theorem pacedCourse_ends_step {A U R : Type}
    {fA : A → R → A} {need : U → Nat} {kids : R → U → List U}
    {giving : Nat → Nat} {use : U → Nat}
    {h : StockState A U → R → R} {reads : Nat → Bool}
    {H₂ y₂ : Nat}
    (nothing : RegimeMargin.FromNothing giving)
    (short2 : RegimeMargin.Short giving H₂ y₂)
    (needsPos : ∀ u, 0 < need u)
    (floorDraw : ∀ w, w ≠ [] → H₂ ≤ LineOnAStock.taken use w)
    (c : StockState A U × R) (t : Nat)
    (under : (pacedCourse fA need kids giving use h reads c t).1.2.2 < H₂ + y₂) :
    (∃ n, ¬ LineOnAStock.Goes need (pacedCourse fA need kids giving use h reads c n).1.2) ∨
      ((pacedCourse fA need kids giving use h reads c (t + 1)).1.2.2 <
        (pacedCourse fA need kids giving use h reads c t).1.2.2 ∧
      (pacedCourse fA need kids giving use h reads c (t + 1)).1.2.2 < H₂ + y₂) :=
  match LineOnAStock.goesDecidable need (pacedCourse fA need kids giving use h reads c t).1.2 with
  | .isFalse noGoes => Or.inl ⟨t, noGoes⟩
  | .isTrue ⟨_, mu, _⟩ =>
    have wNe : (pacedCourse fA need kids giving use h reads c t).1.2.1 ≠ [] :=
      fun e => nomatch (e ▸ mu)
    have dGe : H₂ ≤ LineOnAStock.taken use
        (pacedCourse fA need kids giving use h reads c t).1.2.1 :=
      floorDraw _ wNe
    have succT := Pace.paced_succ (f := fineStep fA need kids giving use)
      (h := h) (reads := reads) c t
    have xNextEq : (pacedCourse fA need kids giving use h reads c (t + 1)).1.2.2 =
        RegimeMargin.step giving
          (LineOnAStock.taken use (pacedCourse fA need kids giving use h reads c t).1.2.1)
          (pacedCourse fA need kids giving use h reads c t).1.2.2 := by
      dsimp only [pacedCourse]
      rw [succT]
      cases reads t <;> rfl
    match LineOnAStock.step_lowers short2 nothing dGe under with
    | .inl zero =>
      Or.inl ⟨t + 1, fun ⟨v, _, le⟩ =>
        absurd (Nat.le_trans le (Nat.le_of_eq (xNextEq.trans zero)))
          (Nat.not_le_of_gt (needsPos v))⟩
    | .inr lower =>
      have ltNext : (pacedCourse fA need kids giving use h reads c (t + 1)).1.2.2 <
          (pacedCourse fA need kids giving use h reads c t).1.2.2 :=
        Eq.subst (motive := (· < _)) xNextEq.symm lower
      Or.inr ⟨ltNext, Nat.lt_trans ltNext under⟩

private theorem pacedCourse_ends_below_point {A U R : Type}
    {fA : A → R → A} {need : U → Nat} {kids : R → U → List U}
    {giving : Nat → Nat} {use : U → Nat}
    {h : StockState A U → R → R} {reads : Nat → Bool}
    {H₂ y₂ : Nat}
    (nothing : RegimeMargin.FromNothing giving)
    (short2 : RegimeMargin.Short giving H₂ y₂)
    (needsPos : ∀ u, 0 < need u)
    (floorDraw : ∀ w, w ≠ [] → H₂ ≤ LineOnAStock.taken use w)
    (c : StockState A U × R) :
    ∀ f t,
      (pacedCourse fA need kids giving use h reads c t).1.2.2 ≤ f →
      (pacedCourse fA need kids giving use h reads c t).1.2.2 < H₂ + y₂ →
      ∃ n, ¬ LineOnAStock.Goes need
        (pacedCourse fA need kids giving use h reads c n).1.2
  | 0, t, bound, under =>
    match pacedCourse_ends_step nothing short2 needsPos floorDraw c t under with
    | .inl found => found
    | .inr ⟨lower, _⟩ => absurd (Nat.lt_of_lt_of_le lower bound) (Nat.not_lt_zero _)
  | f + 1, t, bound, under =>
    match pacedCourse_ends_step nothing short2 needsPos floorDraw c t under with
    | .inl found => found
    | .inr ⟨lower, underNext⟩ =>
      pacedCourse_ends_below_point nothing short2 needsPos floorDraw c f (t + 1)
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lower bound)) underNext

private theorem course_bad_stays_below_aux {U : Type}
    {need use : U → Nat} {kids : U → List U} {giving : Nat → Nat}
    {H₂ y₂ : Nat}
    (nothing : RegimeMargin.FromNothing giving)
    (short2 : RegimeMargin.Short giving H₂ y₂)
    (floorDraw : ∀ w, w ≠ [] → H₂ ≤ LineOnAStock.taken use w)
    {w₀ : List U} {x₀ L : Nat}
    (allGoes : ∀ t, t < L →
      LineOnAStock.Goes need (LineOnAStock.course need kids giving use (w₀, x₀) t)) :
    ∀ d k, k + d ≤ L →
      (LineOnAStock.course need kids giving use (w₀, x₀) k).2 < H₂ + y₂ →
      (LineOnAStock.course need kids giving use (w₀, x₀) (k + d)).2 < H₂ + y₂
  | 0, _, _, under => under
  | d + 1, k, bound, under =>
    have kLt : k < L :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos d)) bound
    have wNe : (LineOnAStock.course need kids giving use (w₀, x₀) k).1 ≠ [] :=
      match allGoes k kLt with
      | ⟨_, mu, _⟩ => fun e => nomatch (e ▸ mu)
    have dGe : H₂ ≤ LineOnAStock.taken use
        (LineOnAStock.course need kids giving use (w₀, x₀) k).1 :=
      floorDraw _ wNe
    have underSucc : (LineOnAStock.course need kids giving use (w₀, x₀) (k + 1)).2 < H₂ + y₂ :=
      match LineOnAStock.step_lowers short2 nothing dGe under with
      | .inl zero => Nat.lt_of_le_of_lt (Nat.le_of_eq zero) (Nat.lt_of_le_of_lt (Nat.zero_le _) under)
      | .inr lt => Nat.lt_trans lt under
    have eqAdd : k + (d + 1) = (k + 1) + d :=
      ((Nat.add_assoc k 1 d).trans (congrArg (k + ·) (Nat.add_comm 1 d))).symm
    have k1Le : (k + 1) + d ≤ L :=
      Nat.le_trans (Nat.le_of_eq eqAdd.symm) bound
    eqAdd ▸ course_bad_stays_below_aux nothing short2 floorDraw allGoes d (k + 1) k1Le underSucc

private theorem course_bad_stays_below_while_goes {U : Type}
    {need use : U → Nat} {kids : U → List U} {giving : Nat → Nat}
    {H₂ y₂ : Nat}
    (nothing : RegimeMargin.FromNothing giving)
    (short2 : RegimeMargin.Short giving H₂ y₂)
    (floorDraw : ∀ w, w ≠ [] → H₂ ≤ LineOnAStock.taken use w)
    {w₀ : List U} {x₀ L : Nat}
    (allGoes : ∀ t, t < L →
      LineOnAStock.Goes need (LineOnAStock.course need kids giving use (w₀, x₀) t)) :
    ∀ k, k ≤ L →
      (LineOnAStock.course need kids giving use (w₀, x₀) k).2 < H₂ + y₂ →
      (LineOnAStock.course need kids giving use (w₀, x₀) L).2 < H₂ + y₂
  | k, le, under =>
    match le_dest le with
    | ⟨d, eq⟩ =>
      eq.symm ▸ course_bad_stays_below_aux nothing short2 floorDraw allGoes d k (Nat.le_of_eq eq.symm) under

private theorem dec_all_met_or_first_unmet {U : Type}
    (need : U → Nat) (kids : U → List U) (giving : Nat → Nat) (use : U → Nat)
    (w₀ : List U) (x₀ : Nat) :
    ∀ k, (∀ t, t < k → ∀ u, u ∈ (LineOnAStock.course need kids giving use (w₀, x₀) t).1 →
        need u ≤ (LineOnAStock.course need kids giving use (w₀, x₀) t).2) ∨
      ∃ t, t < k ∧ ∃ u, u ∈ (LineOnAStock.course need kids giving use (w₀, x₀) t).1 ∧
        (LineOnAStock.course need kids giving use (w₀, x₀) t).2 < need u
  | 0 => Or.inl fun _ lt => absurd lt (Nat.not_lt_zero _)
  | k + 1 =>
    match dec_all_met_or_first_unmet need kids giving use w₀ x₀ k with
    | .inr ⟨t, lt, u, mu, unmet⟩ => Or.inr ⟨t, Nat.lt_succ_of_lt lt, u, mu, unmet⟩
    | .inl before =>
      match LineOnAStock.met_or_unmet need
          (LineOnAStock.course need kids giving use (w₀, x₀) k).2
          (LineOnAStock.course need kids giving use (w₀, x₀) k).1 with
      | .inl atK => Or.inl fun t lt =>
          (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt)).elim (before t) fun eq => eq ▸ atK
      | .inr ⟨u, mu, unmet⟩ => Or.inr ⟨k, Nat.lt_succ_self k, u, mu, unmet⟩

/-- **Theorem 3B (`unrecoverable_cadence_impossibility`, general interface).**
Given `2 ≤ N`, two distinct observation values `x_o ≠ y_o : O`, `FromNothing giving`,
`AtMost giving Y`, `Y < H₁ ≤ H₂ + y₂`, `Short giving H₂ y₂`, `∀ u, 0 < need u ∧ need u ≤ H₂ + y₂`,
`LowerDrawWhileMet H₁ need g_bad w₀ x₀ (2 * N - 1)`, `∀ w, w ≠ [] → H₂ ≤ taken use w`, and
`x₀ < (H₂ + y₂) + (H₁ - Y) * (2 * N - 1)`:
1. If `L < 2 * N - 1`, `¬ Pace.StretchFixes O N L` and two `N`-state `lassoStep` held courses
   agree on `< L` (in fact `< 2 * N - 2`) and part at `2 * N - 2`.
2. If `2 * N - 1 ≤ L` (for any `σ 0 = 0`, `σ 1 = L`, `Strict σ`, `ReadAtSpanEnd σ reads`, and any
   update law `h`, e.g. switching unconditionally to `g_safe` at `σ 1 = L`), if the `g_bad`
   `pacedCourse` does not already break `LineOnAStock.Goes` before `L`, it arrives at `x_L < H₂ + y₂`;
   and in all cases `∃ t, ¬ LineOnAStock.Goes need (w_t, x_t)`. -/
theorem unrecoverable_cadence_impossibility {A U R O : Type}
    {fA : A → R → A} {need : U → Nat} {kids : R → U → List U}
    {giving : Nat → Nat} {use : U → Nat}
    {N Y H₁ H₂ y₂ : Nat} {x_o y_o : O}
    (nGe2 : 2 ≤ N) (two : x_o ≠ y_o)
    (nothing : RegimeMargin.FromNothing giving)
    (most : RegimeMargin.AtMost giving Y)
    (yLtH1 : Y < H₁)
    (h1Le : H₁ ≤ H₂ + y₂)
    (short2 : RegimeMargin.Short giving H₂ y₂)
    (needsPos : ∀ u, 0 < need u ∧ need u ≤ H₂ + y₂)
    {g_bad : R} {w₀ : List U} {x₀ : Nat}
    (lower : LowerDrawWhileMet H₁ need kids giving use g_bad w₀ x₀ (2 * N - 1))
    (floorDraw : ∀ w, w ≠ [] → H₂ ≤ LineOnAStock.taken use w)
    (underBudget : x₀ < (H₂ + y₂) + (H₁ - Y) * (2 * N - 1)) :
    (∀ L, L < 2 * N - 1 →
      ¬ Pace.StretchFixes O N L ∧
        StatesBelow (Pace.heldCourse Pace.lassoStep (0, (N - 2) + 1)
          (fun p => if p = (N - 2) + 1 then y_o else x_o) 0) N ∧
        StatesBelow (Pace.heldCourse Pace.lassoStep (1, N - 2)
          (fun p => if p = (N - 2) + 1 then y_o else x_o) 0) N ∧
        (∀ t, t < L →
          Pace.heldCourse Pace.lassoStep (0, (N - 2) + 1)
            (fun p => if p = (N - 2) + 1 then y_o else x_o) 0 t =
          Pace.heldCourse Pace.lassoStep (1, N - 2)
            (fun p => if p = (N - 2) + 1 then y_o else x_o) 0 t) ∧
        Pace.heldCourse Pace.lassoStep (0, (N - 2) + 1)
          (fun p => if p = (N - 2) + 1 then y_o else x_o) 0 (2 * N - 2) ≠
        Pace.heldCourse Pace.lassoStep (1, N - 2)
          (fun p => if p = (N - 2) + 1 then y_o else x_o) 0 (2 * N - 2)) ∧
    (∀ (L : Nat) (σ : Nat → Nat) (reads : Nat → Bool)
        (h : StockState A U → R → R) (a₀ : A),
      2 * N - 1 ≤ L → σ 0 = 0 → σ 1 = L →
      Becoming.Strict σ → ReadAtSpanEnd σ reads →
      let c : StockState A U × R := ((a₀, (w₀, x₀)), g_bad)
      ((∀ t, t < L →
          LineOnAStock.Goes need (pacedCourse fA need kids giving use h reads c t).1.2) →
        (pacedCourse fA need kids giving use h reads c L).1.2.2 < H₂ + y₂) ∧
      ∃ t, ¬ LineOnAStock.Goes need (pacedCourse fA need kids giving use h reads c t).1.2) := by
  refine ⟨fun L hL => ?_, fun L σ reads h a₀ hL σ0 σ1 strict cadence => ?_⟩
  · have notFixes : ¬ Pace.StretchFixes O N L := fun fixes =>
      Nat.not_le_of_gt hL
        (Eq.subst (motive := (· ≤ L)) (congrArg (· - 1) (Naturals.two_mul N)).symm ((Pace.pace_law two N L).mp fixes))
    have eqN : (N - 2) + 2 = N := Naturals.sub_add_cancel nGe2
    have eq2N2 : (N - 2) + (N - 2) + 2 = 2 * N - 2 := by
      have h2N : 2 * N = (N - 2) + (N - 2) + 4 := by
        rw [Naturals.two_mul, ← eqN]
        calc (N - 2 + 2) + (N - 2 + 2) = (N - 2) + (2 + (N - 2 + 2)) := Nat.add_assoc _ _ _
          _ = (N - 2) + ((N - 2 + 2) + 2) := congrArg ((N - 2) + ·) (Nat.add_comm 2 _)
          _ = (N - 2) + ((N - 2) + 4) := congrArg ((N - 2) + ·) (Nat.add_assoc (N - 2) 2 2)
          _ = (N - 2) + (N - 2) + 4 := (Nat.add_assoc _ _ _).symm
      rw [h2N]
      exact Naturals.add_sub_cancel ((N - 2) + (N - 2) + 2) 2
    have hL2 : L ≤ (N - 2) + (N - 2) + 2 := by
      have h2N1 : 2 * N - 1 = (N - 2) + (N - 2) + 3 := by
        rw [Naturals.two_mul, ← eqN]
        have hsum : (N - 2 + 2) + (N - 2 + 2) = (N - 2) + (N - 2) + 4 := by
          calc (N - 2 + 2) + (N - 2 + 2) = (N - 2) + (2 + (N - 2 + 2)) := Nat.add_assoc _ _ _
            _ = (N - 2) + ((N - 2 + 2) + 2) := congrArg ((N - 2) + ·) (Nat.add_comm 2 _)
            _ = (N - 2) + ((N - 2) + 4) := congrArg ((N - 2) + ·) (Nat.add_assoc (N - 2) 2 2)
            _ = (N - 2) + (N - 2) + 4 := (Nat.add_assoc _ _ _).symm
        rw [hsum]
        rfl
      rw [h2N1] at hL
      exact Nat.le_of_lt_succ hL
    have dis := Pace.dissolving two (N - 2)
    refine ⟨notFixes,
      eqN ▸ dis.1,
      eqN ▸ dis.2.1,
      fun t ht => dis.2.2.1 t (Nat.lt_of_lt_of_le ht hL2),
      eq2N2 ▸ dis.2.2.2⟩
  · let c : StockState A U × R := ((a₀, (w₀, x₀)), g_bad)
    have atSpan : ∀ t, t < L →
        (pacedCourse fA need kids giving use h reads c t).1.2 =
          LineOnAStock.course need (kids g_bad) giving use (w₀, x₀) t := by
      intro t ht
      have memSpan : t ∈ Becoming.span σ 0 :=
        Becoming.span_mem strict
          (Eq.subst (motive := (· ≤ t)) σ0.symm (Nat.zero_le t))
          (Eq.subst (motive := (t < ·)) σ1.symm ht)
      have hheld := (paced_held_on_span (fA := fA) (need := need) (kids := kids)
        (giving := giving) (use := use) (h := h) strict cadence c memSpan).2
      rw [σ0, Nat.sub_zero] at hheld
      exact hheld
    have atL : (pacedCourse fA need kids giving use h reads c L).1.2 =
        LineOnAStock.course need (kids g_bad) giving use (w₀, x₀) L := by
      have trans0 := paced_block_transition (fA := fA) (need := need) (kids := kids)
        (giving := giving) (use := use) (h := h) strict cadence c 0
      have h1 := trans0.1
      rw [σ1, σ0, Nat.sub_zero] at h1
      change (pacedCourse fA need kids giving use h reads c L).1.2 = _
      rw [h1]
      exact fineStep_orbit_snd (a₀, (w₀, x₀)) g_bad L
    have belowAtL :
        (∀ t, t < L →
          LineOnAStock.Goes need (pacedCourse fA need kids giving use h reads c t).1.2) →
        (pacedCourse fA need kids giving use h reads c L).1.2.2 < H₂ + y₂ := by
      intro allPacedGoes
      have allCourseGoes : ∀ t, t < L →
          LineOnAStock.Goes need (LineOnAStock.course need (kids g_bad) giving use (w₀, x₀) t) :=
        fun t ht => atSpan t ht ▸ allPacedGoes t ht
      rw [atL]
      rcases dec_all_met_or_first_unmet need (kids g_bad) giving use w₀ x₀ (2 * N - 1) with
        allMet | ⟨t, tLt, u, _, unmet⟩
      · have falls := RegimeMargin.falls_within (g := fun _ => Y) (H := H₁) (Y := Y)
          (b := H₂ + y₂) (x := x₀) (n := 2 * N - 1)
          (fun _ => Nat.le_refl Y) (Nat.le_of_lt yLtH1) h1Le underBudget
        rcases falls with ⟨k, kLe, kLt⟩
        have kLtCourse : (LineOnAStock.course need (kids g_bad) giving use (w₀, x₀) k).2 < H₂ + y₂ :=
          Nat.lt_of_le_of_lt
            (line_envelope_upper nothing most lower allMet k kLe) kLt
        exact course_bad_stays_below_while_goes nothing short2 floorDraw allCourseGoes
          k (Nat.le_trans kLe hL) kLtCourse
      · have tLtCourse : (LineOnAStock.course need (kids g_bad) giving use (w₀, x₀) t).2 < H₂ + y₂ :=
          Nat.lt_of_lt_of_le unmet (needsPos u).2
        exact course_bad_stays_below_while_goes nothing short2 floorDraw allCourseGoes
          t (Nat.le_trans (Nat.le_of_lt tLt) hL) tLtCourse
    refine ⟨belowAtL, ?_⟩
    have decL : (∀ t, t < L →
        LineOnAStock.Goes need (pacedCourse fA need kids giving use h reads c t).1.2) ∨
        ∃ t, t < L ∧ ¬ LineOnAStock.Goes need (pacedCourse fA need kids giving use h reads c t).1.2 := by
      have aux : ∀ m : Nat,
          (∀ t, t < m →
            LineOnAStock.Goes need (pacedCourse fA need kids giving use h reads c t).1.2) ∨
          ∃ t, t < m ∧ ¬ LineOnAStock.Goes need (pacedCourse fA need kids giving use h reads c t).1.2 := by
        intro m
        induction m with
        | zero => exact Or.inl fun _ lt => absurd lt (Nat.not_lt_zero _)
        | succ m ih =>
          rcases ih with allM | ⟨t, tLt, noM⟩
          · match (inferInstance : Decidable (LineOnAStock.Goes need
                (pacedCourse fA need kids giving use h reads c m).1.2)) with
            | .isTrue goM =>
              exact Or.inl fun t lt =>
                (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt)).elim (allM t) fun eq => eq ▸ goM
            | .isFalse noM => exact Or.inr ⟨m, Nat.lt_succ_self m, noM⟩
          · exact Or.inr ⟨t, Nat.lt_succ_of_lt tLt, noM⟩
      exact aux L
    rcases decL with allL | ⟨t, _, noT⟩
    · have xL_under := belowAtL allL
      exact pacedCourse_ends_below_point nothing short2 (fun u => (needsPos u).1) floorDraw c
        (pacedCourse fA need kids giving use h reads c L).1.2.2 L (Nat.le_refl _) xL_under
    · exact ⟨t, noT⟩

/-- **Theorem 3B (Coupled two-rule theorem on ONE `fineStep`).**
Specializing `fA := Pace.lassoStep`, `g_safe := (0, M + 1)`, `g_bad := (1, M)`, `N := M + 2`,
and observation map `o_M s := decide (s.1 = M + 1)` on the **exact same pair `(g_safe, g_bad)`**
embedded in `pacedCourse`:
1. For `L < 2 * (M + 2) - 1`: `¬ Pace.StretchFixes Bool (M + 2) L`, both actual `pacedCourse`s
   from `((0, (w₀, x₀)), g_safe)` and `((0, (w₀, x₀)), g_bad)` emit identical `o_M` observations
   across the entire first span `span σ 0`, while their held courses have at most `M + 2` states
   and separate at `2 * (M + 2) - 2 = M + M + 2`.
2. For `2 * (M + 2) - 1 ≤ L`: under the stock/draw hypotheses on `g_bad`, switching to `g_safe`
   at `σ 1 = L` (or any rule update `h`) cannot rescue the `g_bad` `pacedCourse`, which hits
   `¬ LineOnAStock.Goes`. -/
theorem coupled_two_rule_impossibility {U : Type}
    {need : U → Nat} {kids : (Nat × Nat) → U → List U}
    {giving : Nat → Nat} {use : U → Nat}
    (M : Nat)
    {Y H₁ H₂ y₂ : Nat}
    (nothing : RegimeMargin.FromNothing giving)
    (most : RegimeMargin.AtMost giving Y)
    (yLtH1 : Y < H₁)
    (h1Le : H₁ ≤ H₂ + y₂)
    (short2 : RegimeMargin.Short giving H₂ y₂)
    (needsPos : ∀ u, 0 < need u ∧ need u ≤ H₂ + y₂)
    {w₀ : List U} {x₀ : Nat}
    (lower : LowerDrawWhileMet H₁ need kids giving use (1, M) w₀ x₀ (2 * (M + 2) - 1))
    (floorDraw : ∀ w, w ≠ [] → H₂ ≤ LineOnAStock.taken use w)
    (underBudget : x₀ < (H₂ + y₂) + (H₁ - Y) * (2 * (M + 2) - 1)) :
    let g_safe : Nat × Nat := (0, M + 1)
    let g_bad : Nat × Nat := (1, M)
    let o_M : StockState Nat U → Bool := fun s => decide (s.1 = M + 1)
    let c_safe : StockState Nat U × (Nat × Nat) := ((0, (w₀, x₀)), g_safe)
    let c_bad : StockState Nat U × (Nat × Nat) := ((0, (w₀, x₀)), g_bad)
    (∀ (L : Nat) (σ : Nat → Nat) (reads_s reads_b : Nat → Bool)
        (h_s h_b : StockState Nat U → (Nat × Nat) → (Nat × Nat)),
      L < 2 * (M + 2) - 1 → σ 0 = 0 → σ 1 = L →
      Becoming.Strict σ → ReadAtSpanEnd σ reads_s → ReadAtSpanEnd σ reads_b →
      ¬ Pace.StretchFixes Bool (M + 2) L ∧
        (∀ t, t ∈ Becoming.span σ 0 →
          o_M (pacedCourse Pace.lassoStep need kids giving use h_s reads_s c_safe t).1 =
            o_M (pacedCourse Pace.lassoStep need kids giving use h_b reads_b c_bad t).1) ∧
        StatesBelow (Pace.heldCourse Pace.lassoStep g_safe (fun p => decide (p = M + 1)) 0) (M + 2) ∧
        StatesBelow (Pace.heldCourse Pace.lassoStep g_bad (fun p => decide (p = M + 1)) 0) (M + 2) ∧
        Pace.heldCourse Pace.lassoStep g_safe (fun p => decide (p = M + 1)) 0 (2 * (M + 2) - 2) ≠
          Pace.heldCourse Pace.lassoStep g_bad (fun p => decide (p = M + 1)) 0 (2 * (M + 2) - 2)) ∧
    (∀ (L : Nat) (σ : Nat → Nat) (reads : Nat → Bool)
        (h : StockState Nat U → (Nat × Nat) → (Nat × Nat)),
      2 * (M + 2) - 1 ≤ L → σ 0 = 0 → σ 1 = L →
      Becoming.Strict σ → ReadAtSpanEnd σ reads →
      ((∀ t, t < L →
          LineOnAStock.Goes need
            (pacedCourse Pace.lassoStep need kids giving use h reads c_bad t).1.2) →
        (pacedCourse Pace.lassoStep need kids giving use h reads c_bad L).1.2.2 < H₂ + y₂) ∧
      ∃ t, ¬ LineOnAStock.Goes need
        (pacedCourse Pace.lassoStep need kids giving use h reads c_bad t).1.2) := by
  have gen := unrecoverable_cadence_impossibility (A := Nat) (U := U) (R := Nat × Nat) (O := Bool)
    (fA := Pace.lassoStep) (need := need) (kids := kids) (giving := giving) (use := use)
    (N := M + 2) (Y := Y) (H₁ := H₁) (H₂ := H₂) (y₂ := y₂)
    (x_o := false) (y_o := true)
    (Nat.le_add_left 2 M) Bool.false_ne_true nothing most yLtH1 h1Le short2 needsPos
    lower floorDraw underBudget
  have mkEq : ∀ p, (if p = M + 1 then true else false) = decide (p = M + 1) := fun p => by
    cases hdec : decide (p = M + 1) with
    | false => exact if_neg (of_decide_eq_false hdec)
    | true => exact if_pos (of_decide_eq_true hdec)
  have dis := Pace.dissolving Bool.false_ne_true M
  have eq2N2 : M + M + 2 = 2 * (M + 2) - 2 := by
    have h1 : 2 * (M + 2) = M + M + 4 := by
      rw [Naturals.two_mul]
      calc (M + 2) + (M + 2) = M + (2 + (M + 2)) := Nat.add_assoc _ _ _
        _ = M + ((M + 2) + 2) := congrArg (M + ·) (Nat.add_comm 2 _)
        _ = M + (M + 4) := congrArg (M + ·) (Nat.add_assoc M 2 2)
        _ = M + M + 4 := (Nat.add_assoc M M 4).symm
    rw [h1]
    exact (Naturals.add_sub_cancel (M + M + 2) 2).symm
  refine ⟨fun L σ reads_s reads_b h_s h_b hL σ0 σ1 strict cad_s cad_b => ?_,
          fun L σ reads h hL σ0 σ1 strict cad =>
            gen.2 L σ reads h 0 hL σ0 σ1 strict cad⟩
  have hnotFixes := (gen.1 L hL).1
  have hObs : ∀ t, t ∈ Becoming.span σ 0 →
      decide ((pacedCourse Pace.lassoStep need kids giving use h_s reads_s
          ((0, (w₀, x₀)), (0, M + 1)) t).1.1 = M + 1) =
        decide ((pacedCourse Pace.lassoStep need kids giving use h_b reads_b
          ((0, (w₀, x₀)), (1, M)) t).1.1 = M + 1) := by
    intro t mem
    have hs := paced_held_on_span_state (fA := Pace.lassoStep) (need := need) (kids := kids)
      (giving := giving) (use := use) (h := h_s) (reads := reads_s) strict cad_s
      ((0, (w₀, x₀)), (0, M + 1)) mem
    have hb := paced_held_on_span_state (fA := Pace.lassoStep) (need := need) (kids := kids)
      (giving := giving) (use := use) (h := h_b) (reads := reads_b) strict cad_b
      ((0, (w₀, x₀)), (1, M)) mem
    have hs1 : (pacedCourse Pace.lassoStep need kids giving use h_s reads_s
        ((0, (w₀, x₀)), (0, M + 1)) t).1.1 =
        Law.orbit (fun p => Pace.lassoStep p (0, M + 1)) 0 t := by
      have e1 := congrArg (fun p => p.1.1) hs
      rw [σ0, Nat.sub_zero] at e1
      exact e1.trans (fineStep_orbit_fst (0, (w₀, x₀)) (0, M + 1) t)
    have hb1 : (pacedCourse Pace.lassoStep need kids giving use h_b reads_b
        ((0, (w₀, x₀)), (1, M)) t).1.1 =
        Law.orbit (fun p => Pace.lassoStep p (1, M)) 0 t := by
      have e1 := congrArg (fun p => p.1.1) hb
      rw [σ0, Nat.sub_zero] at e1
      exact e1.trans (fineStep_orbit_fst (0, (w₀, x₀)) (1, M) t)
    have tLtL : t < L := σ1 ▸ (Becoming.mem_span strict mem).2
    have h2N1 : 2 * (M + 2) - 1 = M + M + 3 := by
      rw [Naturals.two_mul]
      have hsum : (M + 2) + (M + 2) = M + M + 4 := by
        calc (M + 2) + (M + 2) = M + (2 + (M + 2)) := Nat.add_assoc _ _ _
          _ = M + ((M + 2) + 2) := congrArg (M + ·) (Nat.add_comm 2 _)
          _ = M + (M + 4) := congrArg (M + ·) (Nat.add_assoc M 2 2)
          _ = M + M + 4 := (Nat.add_assoc M M 4).symm
      rw [hsum]; rfl
    have tLtMM2 : t < M + M + 2 :=
      Nat.lt_of_lt_of_le tLtL (Nat.le_of_lt_succ (Eq.subst (motive := (L < ·)) h2N1 hL))
    rw [hs1, hb1]
    exact (mkEq _).symm.trans ((dis.2.2.1 t tLtMM2).trans (mkEq _))
  refine ⟨hnotFixes, hObs, ?_, ?_, ?_⟩
  · have sb := dis.1
    exact IdentificationRuns.statesBelow_congr (fun n => mkEq _) sb
  · have sb := dis.2.1
    exact IdentificationRuns.statesBelow_congr (fun n => mkEq _) sb
  · intro same
    apply dis.2.2.2
    rw [eq2N2]
    exact (mkEq _).trans (same.trans (mkEq _).symm)

end Pillar3

/-! ## Concrete `SandwichWitness` -/

namespace SandwichWitness

inductive UnitKind where
  | init
  | bad
  | safe

open UnitKind

def need (_ : UnitKind) : Nat := 1

def use : UnitKind → Nat
  | .init => 10
  | .bad => 10
  | .safe => 6

def kids (M : Nat) (g : Nat × Nat) (_ : UnitKind) : List UnitKind :=
  cond (decide (g.1 = 0) && decide (g.2 = M + 1)) [.safe] [.bad]

def giving (z : Nat) : Nat := CoreHelpers.natMin z (CoreHelpers.natMin 8 (60 - z))

def obs (M : Nat) (s : StockState Nat UnitKind) : Bool := decide (s.1 = M + 1)

theorem giving_fromNothing : RegimeMargin.FromNothing giving := rfl

theorem giving_atMost8 : RegimeMargin.AtMost giving 8 := fun z =>
  Nat.le_trans (CoreHelpers.natMin_le_right z (CoreHelpers.natMin 8 (60 - z)))
    (CoreHelpers.natMin_le_left 8 (60 - z))

theorem giving_short6 : RegimeMargin.Short giving 6 6 := fun z lt =>
  Nat.lt_of_le_of_lt (CoreHelpers.natMin_le_left z _) lt

theorem giving_meets6 : RegimeMargin.Meets giving 6 6 60 := fun z h6 htop => by
  have h1 : 6 ≤ CoreHelpers.natMin 8 (60 - z) := by
    have h60 : 6 ≤ 60 - z :=
      Naturals.le_of_add_le_add_left (k := z)
        (Nat.le_trans htop (Nat.le_of_eq (Naturals.add_sub_of_le
          (Nat.le_trans (Nat.le_add_right z 6) htop)).symm))
    exact CoreHelpers.le_natMin (by decide) h60
  exact CoreHelpers.le_natMin h6 h1

theorem giving_keeps0 : RegimeMargin.Keeps giving 0 60 := fun x hx => by
  show (x - 0) + giving (x - 0) ≤ 60
  have hgiv : giving x ≤ 60 - x :=
    Nat.le_trans (CoreHelpers.natMin_le_right x _) (CoreHelpers.natMin_le_right 8 (60 - x))
  exact Nat.le_trans (Nat.add_le_add_left hgiv x) (Nat.le_of_eq (Naturals.add_sub_of_le hx))

theorem giving_keeps6 : RegimeMargin.Keeps giving 6 60 := fun _ =>
  TurningInTime.kept_within giving_keeps0 6

private theorem floor6 : ∀ w : List UnitKind, w ≠ [] → 6 ≤ LineOnAStock.taken use w
  | [], ne => absurd rfl ne
  | u :: _, _ =>
    have hu : 6 ≤ use u := match u with | .init => by decide | .bad => by decide | .safe => by decide
    Nat.le_trans hu (Nat.le_add_right (use u) _)

private theorem bad_gen_form (M : Nat) :
    ∀ n, LineOnAStock.generation (kids M (1, M)) n [.init] = [.init] ∨
      LineOnAStock.generation (kids M (1, M)) n [.init] = [.bad]
  | 0 => Or.inl rfl
  | n + 1 =>
    match bad_gen_form M n with
    | .inl eqI => Or.inr (congrArg (LineOnAStock.allKids (kids M (1, M))) eqI)
    | .inr eqB => Or.inr (congrArg (LineOnAStock.allKids (kids M (1, M))) eqB)

private theorem bad_lower_draw_imp (M : Nat) (x₀ k : Nat) :
    LowerDrawWhileMet 10 need (kids M) giving use (1, M) [.init] x₀ k := by
  intro t _ allMet
  have wayEq : (LineOnAStock.course need (kids M (1, M)) giving use ([.init], x₀) t).1 =
      LineOnAStock.generation (kids M (1, M)) t [.init] :=
    LineOnAStock.way_while_met fun j lt => allMet j (Nat.le_of_lt lt)
  rw [wayEq]
  rcases bad_gen_form M t with eqI | eqB
  · rw [eqI]; exact Nat.le_refl 10
  · rw [eqB]; exact Nat.le_refl 10

private theorem len_le_one_taken_le_10 :
    ∀ w : List UnitKind, w.length ≤ 1 → LineOnAStock.taken use w ≤ 10
  | [], _ => Nat.zero_le 10
  | [u], _ => match u with
    | .init => Nat.le_refl 10
    | .bad => Nat.le_refl 10
    | .safe => Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 6)))
  | _ :: _ :: _, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)

private theorem kids_len_one (M : Nat) (g : Nat × Nat) (u : UnitKind) :
    (kids M g u).length = 1 := by
  show (cond (decide (g.1 = 0) && decide (g.2 = M + 1)) [UnitKind.safe] [UnitKind.bad]).length = 1
  cases decide (g.1 = 0) && decide (g.2 = M + 1) <;> rfl

private theorem after_len_le_one (M : Nat) (g : Nat × Nat) (x : Nat) :
    ∀ w : List UnitKind, w.length ≤ 1 →
      (LineOnAStock.after need (kids M g) w x).length ≤ 1
  | [], _ => Nat.zero_le 1
  | [u], _ => by
    show (cond (decide (need u ≤ x)) (kids M g u) [] ++ []).length ≤ 1
    rw [ListTests.append_nil]
    cases decide (need u ≤ x)
    · exact Nat.zero_le 1
    · exact Nat.le_of_eq (kids_len_one M g u)
  | _ :: _ :: _, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)

private theorem course_len_le_one (M : Nat) (g : Nat × Nat) (x₀ : Nat) :
    ∀ t, (LineOnAStock.course need (kids M g) giving use ([.init], x₀) t).1.length ≤ 1
  | 0 => Nat.le_refl 1
  | t + 1 => after_len_le_one M g _ _ (course_len_le_one M g x₀ t)

private theorem upper_draw_10 (M : Nat) (g : Nat × Nat) (x₀ k : Nat) :
    UpperDraw need use (kids M) giving 10 g [.init] x₀ k :=
  fun t _ => len_le_one_taken_le_10 _ (course_len_le_one M g x₀ t)

/-! ### Periodic span-end cadence (for any block length `p + 1`) -/

def cycleStep (p r : Nat) : Nat :=
  cond (decide (r = p)) 0 (r + 1)

def cycleMod (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cycleStep p (cycleMod p n)

private theorem cycleMod_mul_add (p : Nat) :
    ∀ j, cycleMod p ((p + 1) * j) = 0 ∧
      ∀ r, r ≤ p → cycleMod p ((p + 1) * j + r) = r
  | 0 =>
    ⟨rfl, fun r hr => by
      induction r with
      | zero => rfl
      | succ r ih =>
        have hrp : r ≤ p := Nat.le_of_lt hr
        have neq : r ≠ p := Naturals.ne_of_lt hr
        show cycleStep p (cycleMod p ((p + 1) * 0 + r)) = r + 1
        rw [ih hrp]
        show cond (decide (r = p)) 0 (r + 1) = r + 1
        rw [decide_eq_false neq]
        rfl⟩
  | j + 1 =>
    have ih := cycleMod_mul_add p j
    have stepBase : cycleMod p ((p + 1) * (j + 1)) = 0 := by
      have eq1 : (p + 1) * (j + 1) = ((p + 1) * j + p) + 1 :=
        (Nat.mul_succ (p + 1) j).trans (Nat.add_assoc ((p + 1) * j) p 1).symm
      rw [eq1]
      show cycleStep p (cycleMod p ((p + 1) * j + p)) = 0
      rw [ih.2 p (Nat.le_refl p)]
      show cond (decide (p = p)) 0 (p + 1) = 0
      rw [decide_eq_true rfl]
      rfl
    ⟨stepBase, fun r hr => by
      induction r with
      | zero => exact stepBase
      | succ r ihr =>
        have hrp : r ≤ p := Nat.le_of_lt hr
        have neq : r ≠ p := Naturals.ne_of_lt hr
        show cycleStep p (cycleMod p ((p + 1) * (j + 1) + r)) = r + 1
        rw [ihr hrp]
        show cond (decide (r = p)) 0 (r + 1) = r + 1
        rw [decide_eq_false neq]
        rfl⟩

def periodSigma (p j : Nat) : Nat := (p + 1) * j

def periodReads (p t : Nat) : Bool := decide (cycleMod p t = p)

theorem periodSigma_strict (p : Nat) : Becoming.Strict (periodSigma p) := fun j =>
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos p))
    (Nat.le_of_eq (Nat.mul_succ (p + 1) j).symm)

theorem periodReads_cadence (p : Nat) : ReadAtSpanEnd (periodSigma p) (periodReads p) :=
  fun j t hle hlt => by
    let r := t - (p + 1) * j
    have eqT : (p + 1) * j + r = t := add_sub_of_le hle
    have hlt' : (p + 1) * j + r < (p + 1) * j + (p + 1) :=
      Eq.subst (motive := (· < (p + 1) * j + (p + 1))) eqT.symm
        (Eq.subst (motive := (t < ·)) (Nat.mul_succ (p + 1) j) hlt)
    have hrLe : r ≤ p := Nat.le_of_lt_succ (Naturals.lt_of_add_lt_add_left hlt')
    have hmod : cycleMod p t = r := eqT ▸ (cycleMod_mul_add p j).2 r hrLe
    show decide (cycleMod p t = p) = true ↔ t + 1 = (p + 1) * (j + 1)
    rw [hmod]
    constructor
    · intro hp
      have rEq : r = p := of_decide_eq_true hp
      calc t + 1 = (p + 1) * j + r + 1 := congrArg (· + 1) eqT.symm
        _ = (p + 1) * j + p + 1 := by rw [rEq]
        _ = (p + 1) * j + (p + 1) := Nat.add_assoc _ p 1
        _ = (p + 1) * (j + 1) := (Nat.mul_succ (p + 1) j).symm
    · intro hend
      have sumEq : (p + 1) * j + (r + 1) = (p + 1) * j + (p + 1) :=
        (Nat.add_assoc _ r 1).symm.trans
          ((congrArg (· + 1) eqT).trans (hend.trans (Nat.mul_succ (p + 1) j)))
      have r1 : r + 1 = p + 1 := Naturals.add_left_cancel sumEq
      exact decide_eq_true (Nat.succ.inj r1)

/-! ### Impossibility witness (`N = 3`, `M = 1`, `x₀ = 20`) -/

def impBadStart : StockState Nat UnitKind × (Nat × Nat) := ((0, ([.init], 20)), (1, 1))
def impSafeStart : StockState Nat UnitKind × (Nat × Nat) := ((0, ([.safe], 20)), (0, 2))

def switchTo (g_safe : Nat × Nat) (_ : StockState Nat UnitKind) (_ : Nat × Nat) : Nat × Nat :=
  g_safe

theorem imp_trace_levels :
    (LineOnAStock.course need (kids 1 (1, 1)) giving use ([.init], 20) 0).2 = 20 ∧
    (LineOnAStock.course need (kids 1 (1, 1)) giving use ([.init], 20) 1).2 = 18 ∧
    (LineOnAStock.course need (kids 1 (1, 1)) giving use ([.init], 20) 2).2 = 16 ∧
    (LineOnAStock.course need (kids 1 (1, 1)) giving use ([.init], 20) 3).2 = 12 ∧
    (LineOnAStock.course need (kids 1 (1, 1)) giving use ([.init], 20) 4).2 = 4 ∧
    (LineOnAStock.course need (kids 1 (1, 1)) giving use ([.init], 20) 5).2 = 0 ∧
    ¬ LineOnAStock.Goes need (LineOnAStock.course need (kids 1 (1, 1)) giving use ([.init], 20) 5) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨_, _, le⟩ => Nat.not_le_of_gt (Nat.succ_pos 0) le⟩

theorem imp_coupled_witness :
    (∀ (L : Nat) (σ : Nat → Nat) (reads_s reads_b : Nat → Bool)
        (h_s h_b : StockState Nat UnitKind → (Nat × Nat) → (Nat × Nat)),
      L < 5 → σ 0 = 0 → σ 1 = L →
      Becoming.Strict σ → ReadAtSpanEnd σ reads_s → ReadAtSpanEnd σ reads_b →
      ¬ Pace.StretchFixes Bool 3 L ∧
        (∀ t, t ∈ Becoming.span σ 0 →
          obs 1 (pacedCourse Pace.lassoStep need (kids 1) giving use h_s reads_s
              ((0, ([.init], 20)), (0, 2)) t).1 =
            obs 1 (pacedCourse Pace.lassoStep need (kids 1) giving use h_b reads_b
              impBadStart t).1) ∧
        Pace.heldCourse Pace.lassoStep (0, 2) (fun p => decide (p = 2)) 0 4 ≠
          Pace.heldCourse Pace.lassoStep (1, 1) (fun p => decide (p = 2)) 0 4) ∧
    (∀ (L : Nat) (σ : Nat → Nat) (reads : Nat → Bool)
        (h : StockState Nat UnitKind → (Nat × Nat) → (Nat × Nat)),
      5 ≤ L → σ 0 = 0 → σ 1 = L →
      Becoming.Strict σ → ReadAtSpanEnd σ reads →
      ((∀ t, t < L →
          LineOnAStock.Goes need
            (pacedCourse Pace.lassoStep need (kids 1) giving use h reads impBadStart t).1.2) →
        (pacedCourse Pace.lassoStep need (kids 1) giving use h reads impBadStart L).1.2.2 < 12) ∧
      ∃ t, ¬ LineOnAStock.Goes need
        (pacedCourse Pace.lassoStep need (kids 1) giving use h reads impBadStart t).1.2) := by
  have hCoupled := coupled_two_rule_impossibility 1 (need := need) (kids := kids 1)
    (giving := giving) (use := use) (Y := 8) (H₁ := 10) (H₂ := 6) (y₂ := 6)
    giving_fromNothing giving_atMost8 (by decide) (by decide) giving_short6
    (fun _ => ⟨Nat.succ_pos 0, (by decide : 1 ≤ 6 + 6)⟩)
    (bad_lower_draw_imp 1 20 5) floor6 (by decide : 20 < (6 + 6) + (10 - 8) * 5)
  exact ⟨fun L σ rs rb hs hb hL σ0 σ1 strict cs cb =>
      let r := hCoupled.1 L σ rs rb hs hb hL σ0 σ1 strict cs cb
      ⟨r.1, r.2.1, r.2.2.2.2⟩,
    hCoupled.2⟩

theorem imp_safe_counterpart_lasts :
    ∀ t, 20 ≤ (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
        (fun _ => false) impSafeStart t).1.2.2 ∧
      (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
        (fun _ => false) impSafeStart t).1.2.2 ≤ 60 ∧
      LineOnAStock.Goes need (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
        (fun _ => false) impSafeStart t).1.2 := by
  have inv : ∀ t,
      (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
        (fun _ => false) impSafeStart t).2 = (0, 2) ∧
      (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
        (fun _ => false) impSafeStart t).1.2.1 = [.safe] ∧
      20 ≤ (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
        (fun _ => false) impSafeStart t).1.2.2 ∧
      (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
        (fun _ => false) impSafeStart t).1.2.2 ≤ 60 := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl, Nat.le_refl 20, by decide⟩
    | succ t ih =>
      rcases ih with ⟨rEq, wEq, xLow, xHigh⟩
      have succT := Pace.paced_succ (f := fineStep Pace.lassoStep need (kids 1) giving use)
        (h := switchTo (0, 2)) (reads := fun _ => false) impSafeStart t
      have rNext : (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
          (fun _ => false) impSafeStart (t + 1)).2 = (0, 2) := by
        dsimp only [pacedCourse]
        rw [succT]; exact rEq
      have stNext : (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
          (fun _ => false) impSafeStart (t + 1)).1.2 =
          LineOnAStock.step need (kids 1 (0, 2)) giving use
            (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
              (fun _ => false) impSafeStart t).1.2 := by
        dsimp only [pacedCourse]
        rw [succT]; show (fineStep _ _ _ _ _ _ _).2 = _; rw [rEq]; rfl
      have wNext : (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
          (fun _ => false) impSafeStart (t + 1)).1.2.1 = [.safe] := by
        rw [stNext]
        show LineOnAStock.after need (kids 1 (0, 2)) _ _ = [.safe]
        rw [wEq]
        have h1 : need .safe ≤
            (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
              (fun _ => false) impSafeStart t).1.2.2 :=
          Nat.le_trans (by decide) xLow
        show cond (decide (need .safe ≤ _)) (kids 1 (0, 2) .safe) [] ++ [] = [.safe]
        rw [decide_eq_true h1]
        rfl
      have bounds := RegimeMargin.holds giving_meets6 giving_keeps6
        (Nat.le_trans (by decide : 12 ≤ 20) xLow) xHigh 1
      have xEq : (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
          (fun _ => false) impSafeStart (t + 1)).1.2.2 =
          RegimeMargin.step giving 6
            (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
              (fun _ => false) impSafeStart t).1.2.2 := by
        rw [stNext]
        show RegimeMargin.step giving (LineOnAStock.taken use _) _ = _
        rw [wEq]
        rfl
      have xLow' : 20 ≤ (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
          (fun _ => false) impSafeStart (t + 1)).1.2.2 := by
        rw [xEq]
        exact Nat.le_trans xLow bounds.1
      have xHigh' : (pacedCourse Pace.lassoStep need (kids 1) giving use (switchTo (0, 2))
          (fun _ => false) impSafeStart (t + 1)).1.2.2 ≤ 60 := by
        rw [xEq]
        exact bounds.2
      exact ⟨rNext, wNext, xLow', xHigh'⟩
  intro t
  rcases inv t with ⟨_, wEq, xLow, xHigh⟩
  refine ⟨xLow, xHigh, ⟨.safe, ?_, Nat.le_trans (by decide) xLow⟩⟩
  rw [wEq]
  exact .head _

/-! ### Feasibility witness (`N = 2`, `M = 0`, `L = 3`, `x₀ = 52`) -/

def feasH (s : StockState Nat UnitKind) (g : Nat × Nat) : Nat × Nat :=
  cond (decide (g.1 = 0) && decide (g.2 = 1)) (0, 1)
    (cond (decide (s.1 = 1)) (0, 1) g)

def feasStart : StockState Nat UnitKind × (Nat × Nat) := ((0, ([.init], 52)), (1, 0))

def feasRun (t : Nat) : StockState Nat UnitKind × (Nat × Nat) :=
  pacedCourse Pace.lassoStep need (kids 0) giving use feasH (periodReads 2) feasStart t

theorem feas_trace_values :
    (feasRun 0).1.2.2 = 52 ∧
    (feasRun 1).1.2.2 = 50 ∧
    (feasRun 2).1.2.2 = 48 ∧
    (feasRun 3).1.2 = ([.bad], 46) ∧
    (feasRun 3).2 = (0, 1) ∧
    (feasRun 4).1.2 = ([.safe], 44) ∧
    (feasRun 5).1.2.2 = 46 ∧
    (feasRun 6).1.2.2 = 48 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem feas_safeEntry :
    LineOnAStock.taken use
      (LineOnAStock.allKids (kids 0 (0, 1)) (LineOnAStock.generation (kids 0 (1, 0)) 3 [.init])) = 6 := rfl

private theorem feas_safeClose_eq : ∀ w : List UnitKind, LineOnAStock.taken use w = 6 →
    LineOnAStock.taken use (LineOnAStock.allKids (kids 0 (0, 1)) w) = 6
  | [], h => absurd h (by decide)
  | [u], h => match u with
    | .init => absurd h (by decide)
    | .bad => absurd h (by decide)
    | .safe => rfl
  | u :: v :: ws, h => by
    have hu : 6 ≤ use u := match u with | .init => by decide | .bad => by decide | .safe => by decide
    have hv : 6 ≤ use v := match v with | .init => by decide | .bad => by decide | .safe => by decide
    have hGe12 : 12 ≤ LineOnAStock.taken use (u :: v :: ws) :=
      Nat.add_le_add hu (Nat.le_trans hv (Nat.le_add_right (use v) _))
    exact absurd (Nat.le_trans hGe12 (Nat.le_of_eq h)) (by decide)

private theorem feas_safeClose_le : ∀ w : List UnitKind, LineOnAStock.taken use w ≤ 6 →
    LineOnAStock.taken use (LineOnAStock.allKids (kids 0 (0, 1)) w) ≤ 6
  | [], _ => Nat.zero_le 6
  | [u], _ => match u with
    | .init => Nat.le_refl 6
    | .bad => Nat.le_refl 6
    | .safe => Nat.le_refl 6
  | u :: v :: ws, h => by
    have hu : 6 ≤ use u := match u with | .init => by decide | .bad => by decide | .safe => by decide
    have hv : 6 ≤ use v := match v with | .init => by decide | .bad => by decide | .safe => by decide
    have hGe12 : 12 ≤ LineOnAStock.taken use (u :: v :: ws) :=
      Nat.add_le_add hu (Nat.le_trans hv (Nat.le_add_right (use v) _))
    exact absurd (Nat.le_trans hGe12 h) (by decide)

theorem feas_witness :
    Pace.StretchFixes Bool 2 3 ∧
      ∀ t, 4 ≤ t →
        12 ≤ (feasRun t).1.2.2 ∧
        (feasRun t).1.2.2 ≤ 60 ∧
        LineOnAStock.Goes need (feasRun t).1.2 :=
  pace_margin_feasibility_window (N := 2) (L := 3) (H₁ := 10) (H₂ := 6) (y₂ := 6) (hi := 60)
    (σ := periodSigma 2) (reads := periodReads 2) (h := feasH)
    Bool.false_ne_true rfl rfl (periodSigma_strict 2) (periodReads_cadence 2) (by decide)
    (by decide) giving_keeps0 giving_short6 giving_meets6 giving_keeps6 (by decide)
    (fun _ => ⟨Nat.succ_pos 0, (by decide : 1 ≤ 6 + 6)⟩) (List.cons_ne_nil _ _)
    (fun g _ => by
      show cond (decide (g.1 = 0) && decide (g.2 = 1)) [UnitKind.safe] [UnitKind.bad] ≠ []
      cases decide (g.1 = 0) && decide (g.2 = 1) <;> exact List.cons_ne_nil _ _)
    (Nat.le_of_eq feas_safeEntry) feas_safeClose_le
    (upper_draw_10 0 (1, 0) 52 4) (by decide) rfl (fun _ => rfl)

end SandwichWitness

/-! ## Three-Phase Plant (`groove -> hold -> safe`, 27 November 2026) -/

section ThreePhasePlant

def phaseGroove : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
def phaseHold : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
def phaseSafe : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

/-- Parameters for a three-phase plant (`groove -> hold -> safe`). -/
structure ThreePhaseParams where
  floor : Nat
  lag : Nat
  dFast : Nat
  dHold : Nat
  dSafe : Nat
  dGate : Nat
  renewSafe : Nat

/-- State of a three-phase plant carrying phase mode, remaining lag, narrative counter, and reserve. -/
structure ThreePhaseState where
  mode : Fin 3
  remLag : Nat
  narr : Nat
  res : Nat

/-- Three-phase plant descriptor bundling parameters and whether early inhibitory hold is enabled. -/
structure ThreePhasePlant where
  params : ThreePhaseParams
  holdEnabled : Bool

def initThreePhaseState (p : ThreePhaseParams) (res₀ : Nat) : ThreePhaseState :=
  ⟨phaseGroove, p.lag, 0, res₀⟩

def threePhaseProcess (step : ThreePhaseState → ThreePhaseState) :
    Generative.Process ThreePhaseState Unit :=
  Viability.disturbed (fun st (_ : Unit) => step st) (fun _ => True)

def threePhaseOrbit (step : ThreePhaseState → ThreePhaseState) (s₀ : ThreePhaseState) :
    Nat → ThreePhaseState
  | 0 => s₀
  | t + 1 => step (threePhaseOrbit step s₀ t)

theorem threePhaseOrbit_shift (step : ThreePhaseState → ThreePhaseState) (s₀ : ThreePhaseState) :
    ∀ t : Nat, threePhaseOrbit step s₀ (t + 1) = threePhaseOrbit step (step s₀) t
  | 0 => rfl
  | t + 1 => congrArg step (threePhaseOrbit_shift step s₀ t)

theorem kernel_threePhaseOrbit (step : ThreePhaseState → ThreePhaseState)
    (guard : ThreePhaseState → Prop) :
    ∀ (t : Nat) (s₀ : ThreePhaseState),
      Viability.Kernel (threePhaseProcess step) guard s₀ →
      guard (threePhaseOrbit step s₀ t) :=
  fun t s₀ hK => Viability.Kernel.run (P := threePhaseProcess step)
    ⟨threePhaseOrbit step s₀, fun _ => (), fun _ => ⟨trivial, rfl⟩⟩ hK t

theorem threePhase_add_le_of_pos_le_sub {floor d res : Nat}
    (hPos : 0 < floor) (hLe : floor ≤ res - d) :
    floor + d ≤ res := by
  cases Nat.lt_or_ge res d with
  | inl hLt =>
    have hZero : res - d = 0 := sub_eq_zero_of_le (Nat.le_of_lt hLt)
    rw [hZero] at hLe
    exact absurd (Nat.lt_of_lt_of_le hPos hLe) (Nat.lt_irrefl 0)
  | inr hGe =>
    have hAdd := Nat.add_le_add_right hLe d
    rwa [Naturals.sub_add_cancel hGe] at hAdd

/-- Ungated groove-only step with arbitrary narrative update `nextNarr`. -/
def threePhaseUngatedStep (p : ThreePhaseParams) (nextNarr : ThreePhaseState → Nat)
    (st : ThreePhaseState) : ThreePhaseState :=
  ⟨phaseGroove, st.remLag - 1, nextNarr st, st.res - p.dFast⟩

def threePhaseReflexStep (p : ThreePhaseParams) : ThreePhaseState → ThreePhaseState :=
  threePhaseUngatedStep p (fun _ => 0)

def threePhaseEpiphenomenalStep (p : ThreePhaseParams) : ThreePhaseState → ThreePhaseState :=
  threePhaseUngatedStep p (fun st => st.narr + st.mode.val + 1)

def threePhaseReflexOrbit (p : ThreePhaseParams) (res₀ : Nat) : Nat → ThreePhaseState :=
  threePhaseOrbit (threePhaseReflexStep p) (initThreePhaseState p res₀)

def threePhaseEpiphenomenalOrbit (p : ThreePhaseParams) (res₀ : Nat) : Nat → ThreePhaseState :=
  threePhaseOrbit (threePhaseEpiphenomenalStep p) (initThreePhaseState p res₀)

theorem threePhase_ungated_closed_form (p : ThreePhaseParams)
    (nextNarr : ThreePhaseState → Nat) (res₀ : Nat) :
    ∀ t : Nat,
      (threePhaseOrbit (threePhaseUngatedStep p nextNarr) (initThreePhaseState p res₀) t).mode = phaseGroove ∧
      (threePhaseOrbit (threePhaseUngatedStep p nextNarr) (initThreePhaseState p res₀) t).res =
        res₀ - t * p.dFast
  | 0 => by
    rw [Nat.zero_mul, Nat.sub_zero]
    exact ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨_, hRes⟩ := threePhase_ungated_closed_form p nextNarr res₀ t
    have hSub : (res₀ - t * p.dFast) - p.dFast = res₀ - (t + 1) * p.dFast := by
      rw [Naturals.sub_sub, ← Nat.succ_mul]
    refine ⟨rfl, ?_⟩
    show (threePhaseOrbit (threePhaseUngatedStep p nextNarr) (initThreePhaseState p res₀) t).res - p.dFast =
      res₀ - (t + 1) * p.dFast
    rw [hRes, hSub]

theorem threePhase_epiphenomenal_narr (p : ThreePhaseParams) (res₀ : Nat) :
    ∀ t : Nat, (threePhaseEpiphenomenalOrbit p res₀ t).narr = t
  | 0 => rfl
  | t + 1 => by
    have hMode : (threePhaseEpiphenomenalOrbit p res₀ t).mode = phaseGroove :=
      (threePhase_ungated_closed_form p (fun st => st.narr + st.mode.val + 1) res₀ t).1
    have hNarr := threePhase_epiphenomenal_narr p res₀ t
    show (threePhaseEpiphenomenalOrbit p res₀ t).narr +
      (threePhaseEpiphenomenalOrbit p res₀ t).mode.val + 1 = t + 1
    rw [hNarr, hMode]
    rfl

theorem threePhase_epiphenomenal_breaches (p : ThreePhaseParams) (res₀ : Nat) :
    (∀ t : Nat,
      (threePhaseEpiphenomenalOrbit p res₀ t).mode = (threePhaseReflexOrbit p res₀ t).mode ∧
      (threePhaseEpiphenomenalOrbit p res₀ t).res = (threePhaseReflexOrbit p res₀ t).res ∧
      (threePhaseEpiphenomenalOrbit p res₀ t).narr = t) ∧
    (0 < p.floor → 0 < p.dFast →
      (threePhaseEpiphenomenalOrbit p res₀ (res₀ + 1)).res = 0 ∧
      (threePhaseEpiphenomenalOrbit p res₀ (res₀ + 1)).res < p.floor ∧
      ¬ Viability.Kernel (threePhaseProcess (threePhaseEpiphenomenalStep p))
          (fun st => p.floor ≤ st.res) (initThreePhaseState p res₀)) := by
  refine ⟨fun t => ?_, fun hFloor hFast => ?_⟩
  · obtain ⟨hRm, hRr⟩ := threePhase_ungated_closed_form p (fun _ => 0) res₀ t
    obtain ⟨hEm, hEr⟩ := threePhase_ungated_closed_form p (fun st => st.narr + st.mode.val + 1) res₀ t
    exact ⟨hEm.trans hRm.symm, hEr.trans hRr.symm, threePhase_epiphenomenal_narr p res₀ t⟩
  · have hForm := (threePhase_ungated_closed_form p (fun st => st.narr + st.mode.val + 1) res₀ (res₀ + 1)).2
    have hGe : res₀ ≤ (res₀ + 1) * p.dFast :=
      Nat.le_trans (Nat.le_succ res₀)
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_one (res₀ + 1)).symm)
          (Nat.mul_le_mul_left (res₀ + 1) hFast))
    have hZero : (threePhaseEpiphenomenalOrbit p res₀ (res₀ + 1)).res = 0 := by
      change (threePhaseOrbit (threePhaseUngatedStep p (fun st => st.narr + st.mode.val + 1))
        (initThreePhaseState p res₀) (res₀ + 1)).res = 0
      rw [hForm]
      exact sub_eq_zero_of_le hGe
    refine ⟨hZero, hZero.symm ▸ hFloor, fun hK => ?_⟩
    have hSafe : p.floor ≤ (threePhaseEpiphenomenalOrbit p res₀ (res₀ + 1)).res :=
      kernel_threePhaseOrbit (threePhaseEpiphenomenalStep p)
        (fun st => p.floor ≤ st.res) (res₀ + 1) (initThreePhaseState p res₀) hK
    rw [hZero] at hSafe
    exact absurd (Nat.lt_of_lt_of_le hFloor hSafe) (Nat.lt_irrefl 0)

/-- Unified gated transition: `holdEnabled = false` is unpaused direct steering (`groove -> safe`),
`holdEnabled = true` is inhibitory hold (`groove -> hold -> safe`). -/
def threePhaseStep (p : ThreePhaseParams) (holdEnabled : Bool) (st : ThreePhaseState) :
    ThreePhaseState :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => ⟨phaseSafe, 0, st.narr + 1, (st.res + p.renewSafe) - p.dSafe⟩
    | 1 => ⟨phaseSafe, 0, st.narr + 1, st.res - (p.dFast + p.dGate)⟩
    | k + 2 =>
      match holdEnabled with
      | false => ⟨phaseGroove, k + 1, st.narr + 1, st.res - p.dFast⟩
      | true => ⟨phaseHold, k + 1, st.narr + 1, st.res - p.dFast⟩
  | 1 =>
    match holdEnabled with
    | false => ⟨phaseSafe, 0, st.narr + 1, (st.res + p.renewSafe) - p.dSafe⟩
    | true =>
      match st.remLag with
      | 0 => ⟨phaseSafe, 0, st.narr + 1, (st.res + p.renewSafe) - p.dSafe⟩
      | 1 => ⟨phaseSafe, 0, st.narr + 1, st.res - (p.dHold + p.dGate)⟩
      | k + 2 => ⟨phaseHold, k + 1, st.narr + 1, st.res - p.dHold⟩
  | _ => ⟨phaseSafe, 0, st.narr + 1, (st.res + p.renewSafe) - p.dSafe⟩

def threePhaseRequired (p : ThreePhaseParams) (holdEnabled : Bool) (st : ThreePhaseState) : Nat :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => 0
    | 1 => p.dFast + p.dGate
    | k + 2 =>
      match holdEnabled with
      | false => (k + 2) * p.dFast + p.dGate
      | true => p.dFast + ((k + 1) * p.dHold + p.dGate)
  | 1 =>
    match holdEnabled with
    | false => 0
    | true =>
      match st.remLag with
      | 0 => 0
      | k + 1 => (k + 1) * p.dHold + p.dGate
  | _ => 0

def threePhaseInv (p : ThreePhaseParams) (holdEnabled : Bool) (st : ThreePhaseState) : Prop :=
  p.floor + threePhaseRequired p holdEnabled st ≤ st.res

def ThreePhasePlant.step (P : ThreePhasePlant) : ThreePhaseState → ThreePhaseState :=
  threePhaseStep P.params P.holdEnabled

def ThreePhasePlant.process (P : ThreePhasePlant) : Generative.Process ThreePhaseState Unit :=
  threePhaseProcess P.step

def ThreePhasePlant.orbit (P : ThreePhasePlant) (res₀ : Nat) : Nat → ThreePhaseState :=
  threePhaseOrbit P.step (initThreePhaseState P.params res₀)

def ThreePhasePlant.required (P : ThreePhasePlant) (st : ThreePhaseState) : Nat :=
  threePhaseRequired P.params P.holdEnabled st

def ThreePhasePlant.inv (P : ThreePhasePlant) (st : ThreePhaseState) : Prop :=
  threePhaseInv P.params P.holdEnabled st

theorem threePhaseInv_within (p : ThreePhaseParams) (holdEnabled : Bool) (st : ThreePhaseState)
    (hInv : threePhaseInv p holdEnabled st) : p.floor ≤ st.res :=
  Nat.le_trans (Nat.le_add_right p.floor (threePhaseRequired p holdEnabled st)) hInv

theorem threePhaseInv_step (p : ThreePhaseParams) (holdEnabled : Bool)
    (hSafe : p.dSafe ≤ p.renewSafe) (st : ThreePhaseState)
    (hInv : threePhaseInv p holdEnabled st) :
    threePhaseInv p holdEnabled (threePhaseStep p holdEnabled st) := by
  rcases st with ⟨mode, remLag, narr, res⟩
  unfold threePhaseInv threePhaseRequired at hInv
  unfold threePhaseInv threePhaseRequired threePhaseStep
  dsimp only at hInv ⊢
  cases hm : mode.val with
  | zero =>
    rw [hm] at hInv
    cases remLag with
    | zero =>
      dsimp only [threePhaseRequired, phaseSafe] at hInv ⊢
      exact Naturals.le_sub_of_add_le (Nat.add_comm p.floor p.dSafe ▸ Nat.add_le_add hInv hSafe)
    | succ rem1 =>
      cases rem1 with
      | zero =>
        dsimp only [threePhaseRequired, phaseSafe] at hInv ⊢
        exact Naturals.le_sub_of_add_le (Nat.add_comm p.floor _ ▸ hInv)
      | succ k =>
        cases holdEnabled with
        | false =>
          dsimp only [threePhaseRequired, phaseGroove] at hInv ⊢
          cases k with
          | zero =>
            have hSplit : p.dFast + (p.floor + (p.dFast + p.dGate)) ≤ res := by
              rw [Nat.succ_mul 1 p.dFast, Nat.one_mul,
                  Nat.add_right_comm p.dFast p.dFast p.dGate,
                  ← Nat.add_assoc p.floor, Nat.add_right_comm p.floor _ p.dFast,
                  Nat.add_comm _ p.dFast, Nat.add_assoc p.dFast p.floor] at hInv
              exact hInv
            exact Naturals.le_sub_of_add_le hSplit
          | succ k' =>
            have hSplit : p.dFast + (p.floor + ((k' + 2) * p.dFast + p.dGate)) ≤ res := by
              rw [Nat.succ_mul (k' + 2) p.dFast, Nat.add_right_comm ((k' + 2) * p.dFast) p.dFast p.dGate,
                  ← Nat.add_assoc p.floor, Nat.add_right_comm p.floor _ p.dFast,
                  Nat.add_comm _ p.dFast, Nat.add_assoc p.dFast p.floor] at hInv
              exact hInv
            exact Naturals.le_sub_of_add_le hSplit
        | true =>
          dsimp only [threePhaseRequired, phaseHold] at hInv ⊢
          have hSplit : p.dFast + (p.floor + ((k + 1) * p.dHold + p.dGate)) ≤ res := by
            rw [← Nat.add_assoc p.floor, Nat.add_comm p.floor p.dFast, Nat.add_assoc] at hInv
            exact hInv
          exact Naturals.le_sub_of_add_le hSplit
  | succ m1 =>
    cases m1 with
    | zero =>
      rw [hm] at hInv
      cases holdEnabled with
      | false =>
        dsimp only [threePhaseRequired, phaseSafe] at hInv ⊢
        exact Naturals.le_sub_of_add_le (Nat.add_comm p.floor p.dSafe ▸ Nat.add_le_add hInv hSafe)
      | true =>
        cases remLag with
        | zero =>
          dsimp only [threePhaseRequired, phaseSafe] at hInv ⊢
          exact Naturals.le_sub_of_add_le (Nat.add_comm p.floor p.dSafe ▸ Nat.add_le_add hInv hSafe)
        | succ rem1 =>
          cases rem1 with
          | zero =>
            dsimp only [threePhaseRequired, phaseSafe] at hInv ⊢
            rw [Nat.one_mul] at hInv
            exact Naturals.le_sub_of_add_le (Nat.add_comm p.floor _ ▸ hInv)
          | succ k =>
            dsimp only [threePhaseRequired, phaseHold] at hInv ⊢
            have hSplit : p.dHold + (p.floor + ((k + 1) * p.dHold + p.dGate)) ≤ res := by
              rw [Nat.succ_mul (k + 1) p.dHold, Nat.add_right_comm ((k + 1) * p.dHold) p.dHold p.dGate,
                  ← Nat.add_assoc p.floor, Nat.add_right_comm p.floor _ p.dHold,
                  Nat.add_comm _ p.dHold, Nat.add_assoc p.dHold p.floor] at hInv
              exact hInv
            exact Naturals.le_sub_of_add_le hSplit
    | succ m2 =>
      rw [hm] at hInv
      dsimp only [phaseSafe]
      exact Naturals.le_sub_of_add_le (Nat.add_comm p.floor p.dSafe ▸ Nat.add_le_add hInv hSafe)

theorem threePhaseInv_mono_res (p : ThreePhaseParams) (holdEnabled : Bool)
    {st₁ st₂ : ThreePhaseState}
    (hMode : st₁.mode = st₂.mode) (hLag : st₁.remLag = st₂.remLag) (hRes : st₁.res ≤ st₂.res)
    (hInv : threePhaseInv p holdEnabled st₁) :
    threePhaseInv p holdEnabled st₂ := by
  rcases st₁ with ⟨m₁, l₁, n₁, r₁⟩
  rcases st₂ with ⟨m₂, l₂, n₂, r₂⟩
  dsimp only at hMode hLag hRes
  subst hMode
  subst hLag
  exact Nat.le_trans hInv hRes

theorem threePhaseInv_certificate (p : ThreePhaseParams) (holdEnabled : Bool)
    (hSafe : p.dSafe ≤ p.renewSafe) :
    Viability.Certificate (threePhaseProcess (threePhaseStep p holdEnabled))
      (fun st => p.floor ≤ st.res) (threePhaseInv p holdEnabled) :=
  Viability.certificate_disturbed_iff.mpr
    ⟨threePhaseInv_within p holdEnabled,
     fun st _ _ hInv => threePhaseInv_step p holdEnabled hSafe st hInv⟩

theorem ThreePhasePlant.inv_certificate (P : ThreePhasePlant)
    (hSafe : P.params.dSafe ≤ P.params.renewSafe) :
    Viability.Certificate P.process (fun st => P.params.floor ≤ st.res) P.inv :=
  threePhaseInv_certificate P.params P.holdEnabled hSafe

/-- Sub-simulation bridge: any process over carrier `S` with an invariant `Side` and projection
`proj : S → ThreePhaseState` matching `(mode, remLag)` and dominating `.res` inherits a
`Viability.Certificate` directly from `ThreePhasePlant`. -/
theorem threePhase_subsimulation_certificate
    {S A : Type} (Proc : Generative.Process S A)
    (p : ThreePhaseParams) (holdEnabled : Bool)
    (Side : S → Prop) (hSideClosed : Becoming.Invariant Proc Side)
    (proj : S → ThreePhaseState) (resOf : S → Nat)
    (hResEq : ∀ s, (proj s).res = resOf s)
    (hModeLag : ∀ s a s', Side s → Proc.step s a s' →
      (proj s').mode = (threePhaseStep p holdEnabled (proj s)).mode ∧
      (proj s').remLag = (threePhaseStep p holdEnabled (proj s)).remLag)
    (hResDom : ∀ s a s', Side s → Proc.step s a s' →
      (threePhaseStep p holdEnabled (proj s)).res ≤ (proj s').res)
    (hSafe : p.dSafe ≤ p.renewSafe) :
    Viability.Certificate Proc (fun s => p.floor ≤ resOf s)
      (fun s => Side s ∧ threePhaseInv p holdEnabled (proj s)) where
  within s h := by
    rw [← hResEq s]
    exact threePhaseInv_within p holdEnabled (proj s) h.2
  closed s a s' hStep h := by
    refine ⟨hSideClosed s a s' hStep h.1, ?_⟩
    have ⟨hM, hL⟩ := hModeLag s a s' h.1 hStep
    have hR := hResDom s a s' h.1 hStep
    exact threePhaseInv_mono_res p holdEnabled hM.symm hL.symm hR
      (threePhaseInv_step p holdEnabled hSafe (proj s) h.2)

theorem threePhase_steer_at_lag (p : ThreePhaseParams) :
    ∀ (k narr res : Nat),
      (threePhaseOrbit (threePhaseStep p false) ⟨phaseGroove, k + 1, narr, res⟩ (k + 1)).res =
        res - ((k + 1) * p.dFast + p.dGate) ∧
      (threePhaseOrbit (threePhaseStep p false) ⟨phaseGroove, k + 1, narr, res⟩ (k + 1)).mode = phaseSafe
  | 0, narr, res => by
    show (threePhaseStep p false ⟨phaseGroove, 1, narr, res⟩).res = res - (1 * p.dFast + p.dGate) ∧
      (threePhaseStep p false ⟨phaseGroove, 1, narr, res⟩).mode = phaseSafe
    rw [Nat.one_mul]
    exact ⟨rfl, rfl⟩
  | m + 1, narr, res => by
    rw [threePhaseOrbit_shift]
    change (threePhaseOrbit (threePhaseStep p false) ⟨phaseGroove, m + 1, narr + 1, res - p.dFast⟩ (m + 1)).res =
        res - ((m + 2) * p.dFast + p.dGate) ∧
      (threePhaseOrbit (threePhaseStep p false) ⟨phaseGroove, m + 1, narr + 1, res - p.dFast⟩ (m + 1)).mode = phaseSafe
    obtain ⟨hRes, hMode⟩ := threePhase_steer_at_lag p m (narr + 1) (res - p.dFast)
    refine ⟨?_, hMode⟩
    rw [hRes, Naturals.sub_sub]
    have hEq : p.dFast + ((m + 1) * p.dFast + p.dGate) = (m + 2) * p.dFast + p.dGate := by
      rw [Nat.succ_mul (m + 1) p.dFast, Nat.add_comm ((m + 1) * p.dFast) p.dFast, Nat.add_assoc]
    rw [hEq]

theorem threePhase_steer_viable_iff (p : ThreePhaseParams) (res₀ : Nat)
    (hFloor : 0 < p.floor) (hLag : 1 ≤ p.lag) (hSafe : p.dSafe ≤ p.renewSafe) :
    (Viability.Kernel (threePhaseProcess (threePhaseStep p false))
      (fun st => p.floor ≤ st.res) (initThreePhaseState p res₀) ↔
      p.floor + (p.lag * p.dFast + p.dGate) ≤ res₀) ∧
    ((∀ t : Nat, p.floor ≤ (threePhaseOrbit (threePhaseStep p false) (initThreePhaseState p res₀) t).res) ↔
      p.floor + (p.lag * p.dFast + p.dGate) ≤ res₀) := by
  obtain ⟨k, hk⟩ := le_dest hLag
  have hLagEq : p.lag = k + 1 := hk.trans (Nat.add_comm 1 k)
  have hInitInv : p.floor + (p.lag * p.dFast + p.dGate) ≤ res₀ →
      threePhaseInv p false (initThreePhaseState p res₀) := by
    intro hHead
    unfold threePhaseInv initThreePhaseState threePhaseRequired
    dsimp only [phaseGroove]
    rw [hLagEq] at hHead ⊢
    cases k with
    | zero =>
      dsimp only
      rw [Nat.one_mul] at hHead
      exact hHead
    | succ k' =>
      exact hHead
  have hAtLag : (threePhaseOrbit (threePhaseStep p false) (initThreePhaseState p res₀) p.lag).res =
      res₀ - (p.lag * p.dFast + p.dGate) := by
    unfold initThreePhaseState
    rw [hLagEq]
    exact (threePhase_steer_at_lag p k 0 res₀).1
  have hFromOrb : (∀ t : Nat, p.floor ≤ (threePhaseOrbit (threePhaseStep p false) (initThreePhaseState p res₀) t).res) →
      p.floor + (p.lag * p.dFast + p.dGate) ≤ res₀ := by
    intro hAll
    have hL := hAll p.lag
    rw [hAtLag] at hL
    exact threePhase_add_le_of_pos_le_sub hFloor hL
  have hToKernel : p.floor + (p.lag * p.dFast + p.dGate) ≤ res₀ →
      Viability.Kernel (threePhaseProcess (threePhaseStep p false))
        (fun st => p.floor ≤ st.res) (initThreePhaseState p res₀) :=
    fun hHead => (threePhaseInv_certificate p false hSafe).kernel (hInitInv hHead)
  have hKernelToOrb : Viability.Kernel (threePhaseProcess (threePhaseStep p false))
        (fun st => p.floor ≤ st.res) (initThreePhaseState p res₀) →
      ∀ t : Nat, p.floor ≤ (threePhaseOrbit (threePhaseStep p false) (initThreePhaseState p res₀) t).res :=
    fun hK t => kernel_threePhaseOrbit (threePhaseStep p false) (fun st => p.floor ≤ st.res) t
      (initThreePhaseState p res₀) hK
  exact ⟨⟨fun hK => hFromOrb (hKernelToOrb hK), hToKernel⟩,
    ⟨hFromOrb, fun hHead => hKernelToOrb (hToKernel hHead)⟩⟩

theorem threePhase_holdPhase_at_lag (p : ThreePhaseParams) :
    ∀ (k narr res : Nat),
      (threePhaseOrbit (threePhaseStep p true) ⟨phaseHold, k + 1, narr, res⟩ (k + 1)).res =
        res - ((k + 1) * p.dHold + p.dGate) ∧
      (threePhaseOrbit (threePhaseStep p true) ⟨phaseHold, k + 1, narr, res⟩ (k + 1)).mode = phaseSafe
  | 0, narr, res => by
    show (threePhaseStep p true ⟨phaseHold, 1, narr, res⟩).res = res - (1 * p.dHold + p.dGate) ∧
      (threePhaseStep p true ⟨phaseHold, 1, narr, res⟩).mode = phaseSafe
    rw [Nat.one_mul]
    exact ⟨rfl, rfl⟩
  | m + 1, narr, res => by
    rw [threePhaseOrbit_shift]
    change (threePhaseOrbit (threePhaseStep p true) ⟨phaseHold, m + 1, narr + 1, res - p.dHold⟩ (m + 1)).res =
        res - ((m + 2) * p.dHold + p.dGate) ∧
      (threePhaseOrbit (threePhaseStep p true) ⟨phaseHold, m + 1, narr + 1, res - p.dHold⟩ (m + 1)).mode = phaseSafe
    obtain ⟨hRes, hMode⟩ := threePhase_holdPhase_at_lag p m (narr + 1) (res - p.dHold)
    refine ⟨?_, hMode⟩
    rw [hRes, Naturals.sub_sub]
    have hEq : p.dHold + ((m + 1) * p.dHold + p.dGate) = (m + 2) * p.dHold + p.dGate := by
      rw [Nat.succ_mul (m + 1) p.dHold, Nat.add_comm ((m + 1) * p.dHold) p.dHold, Nat.add_assoc]
    rw [hEq]

theorem threePhase_hold_widens_viability (p : ThreePhaseParams) (res₀ : Nat)
    (hFloor : 0 < p.floor) (hLag : 2 ≤ p.lag)
    (hHoldLt : p.dHold < p.dFast) (hSafe : p.dSafe ≤ p.renewSafe) :
    ((Viability.Kernel (threePhaseProcess (threePhaseStep p true))
        (fun st => p.floor ≤ st.res) (initThreePhaseState p res₀) ↔
        p.floor + (p.dFast + ((p.lag - 1) * p.dHold + p.dGate)) ≤ res₀) ∧
      ((∀ t : Nat, p.floor ≤ (threePhaseOrbit (threePhaseStep p true) (initThreePhaseState p res₀) t).res) ↔
        p.floor + (p.dFast + ((p.lag - 1) * p.dHold + p.dGate)) ≤ res₀)) ∧
    (p.dFast + ((p.lag - 1) * p.dHold + p.dGate) < p.lag * p.dFast + p.dGate) ∧
    (let resCrit := p.floor + (p.dFast + ((p.lag - 1) * p.dHold + p.dGate))
     Viability.Kernel (threePhaseProcess (threePhaseStep p true))
       (fun st => p.floor ≤ st.res) (initThreePhaseState p resCrit) ∧
     (∀ t : Nat, p.floor ≤ (threePhaseOrbit (threePhaseStep p true) (initThreePhaseState p resCrit) t).res) ∧
     (threePhaseOrbit (threePhaseStep p false) (initThreePhaseState p resCrit) p.lag).res < p.floor ∧
     ¬ Viability.Kernel (threePhaseProcess (threePhaseStep p false))
         (fun st => p.floor ≤ st.res) (initThreePhaseState p resCrit)) := by
  obtain ⟨m, hm⟩ := le_dest hLag
  have hLagEq : p.lag = m + 2 := hm.trans (Nat.add_comm 2 m)
  have hLagSub : p.lag - 1 = m + 1 := by
    rw [hLagEq]
    rfl
  have hIffOf : ∀ r₀ : Nat,
      (Viability.Kernel (threePhaseProcess (threePhaseStep p true))
        (fun st => p.floor ≤ st.res) (initThreePhaseState p r₀) ↔
        p.floor + (p.dFast + ((p.lag - 1) * p.dHold + p.dGate)) ≤ r₀) ∧
      ((∀ t : Nat, p.floor ≤ (threePhaseOrbit (threePhaseStep p true) (initThreePhaseState p r₀) t).res) ↔
        p.floor + (p.dFast + ((p.lag - 1) * p.dHold + p.dGate)) ≤ r₀) := by
    intro r₀
    have hInitInv : p.floor + (p.dFast + ((p.lag - 1) * p.dHold + p.dGate)) ≤ r₀ →
        threePhaseInv p true (initThreePhaseState p r₀) := by
      intro hHead
      unfold threePhaseInv initThreePhaseState threePhaseRequired
      dsimp only [phaseGroove]
      rw [hLagSub] at hHead
      rw [hLagEq]
      exact hHead
    have hAtLag : (threePhaseOrbit (threePhaseStep p true) (initThreePhaseState p r₀) p.lag).res =
        r₀ - (p.dFast + ((p.lag - 1) * p.dHold + p.dGate)) := by
      unfold initThreePhaseState
      rw [hLagSub, hLagEq, threePhaseOrbit_shift]
      change (threePhaseOrbit (threePhaseStep p true) ⟨phaseHold, m + 1, 1, r₀ - p.dFast⟩ (m + 1)).res =
        r₀ - (p.dFast + ((m + 1) * p.dHold + p.dGate))
      rw [(threePhase_holdPhase_at_lag p m 1 (r₀ - p.dFast)).1, Naturals.sub_sub]
    have hFromOrb : (∀ t : Nat, p.floor ≤ (threePhaseOrbit (threePhaseStep p true) (initThreePhaseState p r₀) t).res) →
        p.floor + (p.dFast + ((p.lag - 1) * p.dHold + p.dGate)) ≤ r₀ := by
      intro hAll
      have hL := hAll p.lag
      rw [hAtLag] at hL
      exact threePhase_add_le_of_pos_le_sub hFloor hL
    have hToKernel : p.floor + (p.dFast + ((p.lag - 1) * p.dHold + p.dGate)) ≤ r₀ →
        Viability.Kernel (threePhaseProcess (threePhaseStep p true))
          (fun st => p.floor ≤ st.res) (initThreePhaseState p r₀) :=
      fun hHead => (threePhaseInv_certificate p true hSafe).kernel (hInitInv hHead)
    have hKernelToOrb : Viability.Kernel (threePhaseProcess (threePhaseStep p true))
          (fun st => p.floor ≤ st.res) (initThreePhaseState p r₀) →
        ∀ t : Nat, p.floor ≤ (threePhaseOrbit (threePhaseStep p true) (initThreePhaseState p r₀) t).res :=
      fun hK t => kernel_threePhaseOrbit (threePhaseStep p true) (fun st => p.floor ≤ st.res) t
        (initThreePhaseState p r₀) hK
    exact ⟨⟨fun hK => hFromOrb (hKernelToOrb hK), hToKernel⟩,
      ⟨hFromOrb, fun hHead => hKernelToOrb (hToKernel hHead)⟩⟩
  have hSaving : p.dFast + ((p.lag - 1) * p.dHold + p.dGate) <
      p.lag * p.dFast + p.dGate := by
    rw [hLagSub, hLagEq]
    have hMulLt : (m + 1) * p.dHold < (m + 1) * p.dFast :=
      Naturals.mul_lt_mul_of_pos (Nat.succ_pos m) hHoldLt
    have hAdd1 : (m + 1) * p.dHold + p.dGate < (m + 1) * p.dFast + p.dGate :=
      Nat.add_lt_add_right hMulLt p.dGate
    have hAdd2 : p.dFast + ((m + 1) * p.dHold + p.dGate) <
        p.dFast + ((m + 1) * p.dFast + p.dGate) :=
      Nat.add_lt_add_left hAdd1 p.dFast
    have hRhs : p.dFast + ((m + 1) * p.dFast + p.dGate) = (m + 2) * p.dFast + p.dGate := by
      rw [Nat.succ_mul (m + 1) p.dFast, Nat.add_comm ((m + 1) * p.dFast) p.dFast, Nat.add_assoc]
    rwa [hRhs] at hAdd2
  refine ⟨hIffOf res₀, hSaving, ?_⟩
  let resCrit := p.floor + (p.dFast + ((p.lag - 1) * p.dHold + p.dGate))
  have hCritHold := hIffOf resCrit
  have hLag1 : 1 ≤ p.lag := Nat.le_trans (by decide : 1 ≤ 2) hLag
  have hSteerIff := threePhase_steer_viable_iff p resCrit hFloor hLag1 hSafe
  have hNotSteerHead : ¬ (p.floor + (p.lag * p.dFast + p.dGate) ≤ resCrit) :=
    Nat.not_le_of_lt (Nat.add_lt_add_left hSaving p.floor)
  have hNotSteerK : ¬ Viability.Kernel (threePhaseProcess (threePhaseStep p false))
      (fun st => p.floor ≤ st.res) (initThreePhaseState p resCrit) :=
    fun hK => hNotSteerHead (hSteerIff.1.mp hK)
  have hCrashAtLag : (threePhaseOrbit (threePhaseStep p false) (initThreePhaseState p resCrit) p.lag).res < p.floor := by
    cases Nat.lt_or_ge (threePhaseOrbit (threePhaseStep p false) (initThreePhaseState p resCrit) p.lag).res p.floor with
    | inl hLt => exact hLt
    | inr hGe =>
      have hSteerAtLag : (threePhaseOrbit (threePhaseStep p false) (initThreePhaseState p resCrit) p.lag).res =
          resCrit - (p.lag * p.dFast + p.dGate) := by
        unfold initThreePhaseState
        rw [hLagEq]
        exact (threePhase_steer_at_lag p (m + 1) 0 resCrit).1
      rw [hSteerAtLag] at hGe
      exact absurd (threePhase_add_le_of_pos_le_sub hFloor hGe) hNotSteerHead
  exact ⟨hCritHold.1.mpr (Nat.le_refl resCrit), hCritHold.2.mpr (Nat.le_refl resCrit),
    hCrashAtLag, hNotSteerK⟩

end ThreePhasePlant

/-! ## Derived `Diagonal` Reserve Growth (27 November 2026) -/

section DiagonalReserveGrowth

theorem upto_lt : ∀ {n i : Nat}, i ∈ Undecided.upto n → i < n
  | 0, _, mem => nomatch mem
  | n + 1, _, mem => match mem_cons_cases mem with
    | .inl eq => eq ▸ Nat.lt_succ_self n
    | .inr mem' => Nat.lt_succ_of_lt (upto_lt mem')

theorem upto_distinct : ∀ n : Nat, Distinct (Undecided.upto n)
  | 0 => trivial
  | n + 1 => ⟨fun mem => Nat.lt_irrefl n (upto_lt mem), upto_distinct n⟩

theorem upto_length : ∀ n : Nat, (Undecided.upto n).length = n :=
  Kernel.FiniteCounting.upto_length

/-- **Derived `Diagonal` covering-stock lower bound (general `Unfolds`):**
Any finite stock `rep : List Idx` whose readings cover the first `n` gaps (`k < n`) of an
unfolding family `U : Diagonal.Unfolds same f φ` has length at least `n`. -/
theorem diagonal_covering_stock_le
    {A : Type u} {B : Type v} {Idx : Type w}
    {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Diagonal.Unfolds same f φ) (moves : Diagonal.Moves same f)
    (symm : ∀ b b', same b b' → same b' b)
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (read : Idx → A → B) (rep : List Idx) (n : Nat)
    (hCov : ∀ k, k < n → ∃ idx, idx ∈ rep ∧ ∀ x, same (read idx x) (Diagonal.gap f (φ k) x)) :
    n ≤ rep.length := by
  let S : Nat → Idx → Prop := fun k idx => ∀ x, same (read idx x) (Diagonal.gap f (φ k) x)
  have hLen : (Undecided.upto n).length ≤ rep.length :=
    length_le_of_matched (S := S) (upto_distinct n)
      (fun k hk => hCov k (upto_lt hk))
      (fun k k' idx _ _ hk hk' =>
        match Nat.lt_or_ge k k' with
        | .inl lt =>
          match gap_of_lt lt with
          | ⟨d, e⟩ =>
            have hIdx : k + 1 + d = k' :=
              (Nat.add_right_comm k 1 d).trans ((Nat.add_assoc k d 1).trans e.symm)
            False.elim (U.gaps_differ moves trans k d fun x =>
              hIdx ▸ trans _ _ _ (symm _ _ (hk x)) (hk' x))
        | .inr ge =>
          match Nat.lt_or_ge k' k with
          | .inl lt' =>
            match gap_of_lt lt' with
            | ⟨d, e⟩ =>
              have hIdx : k' + 1 + d = k :=
                (Nat.add_right_comm k' 1 d).trans ((Nat.add_assoc k' d 1).trans e.symm)
              False.elim (U.gaps_differ moves trans k' d fun x =>
                hIdx ▸ trans _ _ _ (symm _ _ (hk' x)) (hk x))
          | .inr ge' => Nat.le_antisymm ge' ge)
  exact (upto_length n) ▸ hLen

/-- **Canonical `Diagonal.unfolding` covering-stock lower bound.** -/
theorem unfolding_covering_stock_le
    {Idx : Type w} (read : Idx → Nat → Bool) (rep : List Idx) (n : Nat)
    (hCov : ∀ k, k < n →
      ∃ idx, idx ∈ rep ∧ ∀ x, read idx x = Diagonal.gap (fun b => !b) (Diagonal.unfolding k) x) :
    n ≤ rep.length :=
  diagonal_covering_stock_le Diagonal.unfolding_unfolds Diagonal.flip_moves
    (fun _ _ e => e.symm) (fun _ _ _ e₁ e₂ => e₁.trans e₂) read rep n hCov

/-- Per-entry lower bound for total reserve draw over a list of active entries. -/
theorem total_ge_length_mul {Idx : Type} (stepDraw : Nat) (entryDraw : Idx → Nat) :
    ∀ (rep : List Idx), (∀ idx, idx ∈ rep → stepDraw ≤ entryDraw idx) →
      rep.length * stepDraw ≤ total rep entryDraw
  | [], _ => Nat.le_of_eq (Nat.zero_mul stepDraw)
  | idx :: rest, h => by
    have hHead : stepDraw ≤ entryDraw idx := h idx (.head rest)
    have hTail : rest.length * stepDraw ≤ total rest entryDraw :=
      total_ge_length_mul stepDraw entryDraw rest (fun x hx => h x (.tail idx hx))
    show (rest.length + 1) * stepDraw ≤ entryDraw idx + total rest entryDraw
    rw [Nat.succ_mul, Nat.add_comm (rest.length * stepDraw) stepDraw]
    exact Nat.add_le_add hHead hTail

/-- **Derived `Diagonal` reserve-draw lower bound (single stock):**
Eliminates exogenous `n * stepMetaDraw ≤ metaTowerDraw n` by deriving `n ≤ rep.length` and
`n * stepMetaDraw ≤ rep.length * stepMetaDraw` (and `≤ total rep entryDraw`) directly from
`Diagonal.Unfolds.gaps_differ`. -/
theorem diagonal_covering_draw_ge
    {A : Type u} {B : Type v} {Idx : Type}
    {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Diagonal.Unfolds same f φ) (moves : Diagonal.Moves same f)
    (symm : ∀ b b', same b b' → same b' b)
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (read : Idx → A → B) (rep : List Idx) (n stepMetaDraw : Nat)
    (entryDraw : Idx → Nat) (hEntry : ∀ idx, idx ∈ rep → stepMetaDraw ≤ entryDraw idx)
    (hCov : ∀ k, k < n → ∃ idx, idx ∈ rep ∧ ∀ x, same (read idx x) (Diagonal.gap f (φ k) x)) :
    n ≤ rep.length ∧
      n * stepMetaDraw ≤ rep.length * stepMetaDraw ∧
      n * stepMetaDraw ≤ total rep entryDraw :=
  have hLen : n ≤ rep.length := diagonal_covering_stock_le U moves symm trans read rep n hCov
  have hMul : n * stepMetaDraw ≤ rep.length * stepMetaDraw := Nat.mul_le_mul_right stepMetaDraw hLen
  ⟨hLen, hMul, Nat.le_trans hMul (total_ge_length_mul stepMetaDraw entryDraw rep hEntry)⟩

/-- **Derived `Diagonal` growing-stock ceiling breach (general `Unfolds`):**
Any sequence of finite covering stocks `rep : Nat → List Idx` forces linear-in-`n` representation
growth and breaches every finite ceiling `R_max` at `n = R_max + 1`. -/
theorem diagonal_growing_stock_breaches_ceiling
    {A : Type u} {B : Type v} {Idx : Type w}
    {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Diagonal.Unfolds same f φ) (moves : Diagonal.Moves same f)
    (symm : ∀ b b', same b b' → same b' b)
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (read : Idx → A → B) (rep : Nat → List Idx)
    (hCov : ∀ n k, k < n → ∃ idx, idx ∈ rep n ∧ ∀ x, same (read idx x) (Diagonal.gap f (φ k) x))
    (stepMetaDraw floor R_max : Nat) (hPos : 0 < stepMetaDraw) :
    (∀ n, n ≤ (rep n).length) ∧
      (∀ n, n * stepMetaDraw ≤ (rep n).length * stepMetaDraw) ∧
      (∃ n : Nat, R_max < floor + (rep n).length * stepMetaDraw) := by
  have hLen : ∀ n, n ≤ (rep n).length :=
    fun n => diagonal_covering_stock_le U moves symm trans read (rep n) n (hCov n)
  have hMul : ∀ n, n * stepMetaDraw ≤ (rep n).length * stepMetaDraw :=
    fun n => Nat.mul_le_mul_right stepMetaDraw (hLen n)
  have hBreach : R_max < floor + (rep (R_max + 1)).length * stepMetaDraw := by
    have h1 : R_max + 1 ≤ (R_max + 1) * stepMetaDraw :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one (R_max + 1)).symm)
        (Nat.mul_le_mul_left (R_max + 1) hPos)
    have h2 : R_max + 1 ≤ (rep (R_max + 1)).length * stepMetaDraw :=
      Nat.le_trans h1 (hMul (R_max + 1))
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self R_max) (Nat.le_trans h2 (Nat.le_add_left _ floor))
  exact ⟨hLen, hMul, ⟨R_max + 1, hBreach⟩⟩

/-- **Canonical `Diagonal.unfolding` growing-stock ceiling breach.** -/
theorem unfolding_growing_stock_breaches_ceiling
    {Idx : Type w} (read : Idx → Nat → Bool) (rep : Nat → List Idx)
    (hCov : ∀ n k, k < n →
      ∃ idx, idx ∈ rep n ∧ ∀ x, read idx x = Diagonal.gap (fun b => !b) (Diagonal.unfolding k) x)
    (stepMetaDraw floor R_max : Nat) (hPos : 0 < stepMetaDraw) :
    (∀ n, n ≤ (rep n).length) ∧
      (∀ n, n * stepMetaDraw ≤ (rep n).length * stepMetaDraw) ∧
      (∃ n : Nat, R_max < floor + (rep n).length * stepMetaDraw) :=
  diagonal_growing_stock_breaches_ceiling Diagonal.unfolding_unfolds Diagonal.flip_moves
    (fun _ _ e => e.symm) (fun _ _ _ e₁ e₂ => e₁.trans e₂) read rep hCov stepMetaDraw floor R_max hPos

/-- Non-vacuous `Undecided.upto` witness proving `unfolding_growing_stock_breaches_ceiling` is
inhabited (`Idx := Nat`, `rep n := Undecided.upto n`). -/
theorem unfolding_covering_witness (stepMetaDraw floor R_max : Nat) (hPos : 0 < stepMetaDraw) :
    (∀ n, n ≤ (Undecided.upto n).length) ∧
      (∀ n, n * stepMetaDraw ≤ (Undecided.upto n).length * stepMetaDraw) ∧
      (∃ n : Nat, R_max < floor + (Undecided.upto n).length * stepMetaDraw) :=
  unfolding_growing_stock_breaches_ceiling
    (fun k => Diagonal.gap (fun b => !b) (Diagonal.unfolding k))
    Undecided.upto (fun _ _ hk => ⟨_, Undecided.mem_upto hk, fun _ => rfl⟩)
    stepMetaDraw floor R_max hPos

end DiagonalReserveGrowth

end PacedStock
end Becoming
