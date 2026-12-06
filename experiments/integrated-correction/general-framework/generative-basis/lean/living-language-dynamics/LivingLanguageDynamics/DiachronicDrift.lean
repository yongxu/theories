import Init
import Becoming.Kernel.Modal
import LivingLanguageDynamics.OpenAnalogyRu

/-!
# Diachronic `idiom_drift` & Reversible Chunking (`LivingLanguageDynamics.DiachronicDrift`)

AI-written (Row `LD1`, 7 December 2026). Pure `0`-axiom (`[]`), `Init` + `Becoming.Kernel.Modal`
formalization of why `idiom_drift` (`INTACT → SEVERED`) is a dynamical necessity under bounded
interface reserve, why semi-transparent drift breaks static `SlotDisjoint` into hidden
`FiberSplit` collisions, and how reversible chunking with a premise-invalidation unfreeze gate
resolves the trade-off inside the viability cone:

1. **Time-Varying Polysemy (`DiachronicLexicon`):**
   - `SlotDisjointAt t`, `LosslessAt t`, and `slotDisjointAt_iff_losslessAt` (via
     `Becoming.Kernel.Modal.exactSummary_iff_fibers`).
2. **Compression Advantage (`chunking_strictly_lowers_ifaceDraw`):**
   - High-frequency chunking (`stepLen ≥ 2 → 1`) strictly lowers `ifaceDraw` (`freq * 1 < freq * stepLen`),
     witnessed inside the viability cone (`compositional_over_reserve_vs_chunked_viable`).
3. **Mid-Drift Semi-Transparent Collision (`t0_slotDisjoint_holds` vs `t1_drift_refutes_closed_cert`):**
   - Models a semi-transparent compound (`左右`-type `chiralPair` vs `approxBound`): at `t = 0`
     contexts stay disjoint (`SlotDisjointAt 0` holds silently even on a shared bare token);
     at `t = 1` context boundaries merge, destroying `SlotDisjointAt 1` and refuting every
     surface-factoring certificate via `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
4. **Irreversible `SEVERED` (`T2`) vs `ReversibleChunk` + Unfreeze Overhead Wall:**
   - `irreversible_chunk_drains_after_shift`: once diachronic lineage is severed (`T2`), post-shift
     world drift drains `reserve` to `0`.
   - `reversible_chunk_survives_shift`: `ReversibleChunk` with an explicit premise-invalidation
     unfreeze gate keeps low steady-state draw (`1`) before shift, unfreezes on premise mismatch,
     and maintains `floor ≤ reserve` forever.
   - `unfreeze_overhead_wall`: sharpness counterexample where unfreeze check overhead exceeds
     available headroom (`reserve < floor + checkDraw`), breaking even reversible chunking.
-/

namespace LivingLanguageDynamics.DiachronicDrift

open Becoming.Kernel.Modal
open LivingLanguageDynamics.OpenAnalogyRu

/-! ## Part 1: Time-Varying Lexicon & Fiber Disjointness at Epoch `t` -/

/-- Time-indexed lexical validity `t ↦ meaning ↦ context ↦ Prop`. -/
abbrev TimeValid (M C : Type) := Nat → M → C → Prop

/-- Time-indexed surface `(glyph, slot)` map `t ↦ meaning ↦ S`. -/
abbrev TimeSurface (M S : Type) := Nat → M → S

/-- At epoch `t`, no two distinct valid meanings share a surface `(glyph, slot)` in the same context. -/
def SlotDisjointAt {M C S : Type} (valid : TimeValid M C) (surf : TimeSurface M S) (t : Nat) : Prop :=
  ∀ m₁ m₂ c, surf t m₁ = surf t m₂ → valid t m₁ c → valid t m₂ c → m₁ = m₂

/-- Context-indexed live relation at epoch `t` for `Becoming.Kernel.Modal.ExactSummary`. -/
def slotLiveAt {M C : Type} (valid : TimeValid M C) (t : Nat) : M → (M × C) → Prop :=
  fun mTarget mc => valid t mc.1 mc.2 ∧ mc.1 = mTarget

/-- Surface-plus-context summary `(m, c) ↦ (surf t m, c)` at epoch `t`. -/
def slotSummaryAt {M C S : Type} (surf : TimeSurface M S) (t : Nat) : (M × C) → (S × C) :=
  fun mc => (surf t mc.1, mc.2)

/-- Lossless contextual decoding at epoch `t` via `Becoming.Kernel.Modal.ExactSummary`. -/
def LosslessAt {M C S : Type} (valid : TimeValid M C) (surf : TimeSurface M S) (t : Nat) : Prop :=
  ExactSummary (slotLiveAt valid t) (slotSummaryAt surf t)

/-- **Time-Indexed Exactness (`slotDisjointAt_iff_losslessAt`, `0` axioms):**
At any epoch `t`, `LosslessAt valid surf t` holds iff `surf t` preserves contextual equivalence
(`SlotDisjointAt` + cross-fiber validity agreement) via `exactSummary_iff_fibers`. -/
theorem slotDisjointAt_iff_losslessAt {M C S : Type}
    (valid : TimeValid M C) (surf : TimeSurface M S) (t : Nat) :
    LosslessAt valid surf t ↔
      ∀ m₁ m₂ c, surf t m₁ = surf t m₂ →
        ((valid t m₁ c ↔ valid t m₂ c) ∧ (valid t m₁ c → m₁ = m₂)) := by
  refine (exactSummary_iff_fibers (slotLiveAt valid t) (slotSummaryAt surf t)).trans ?_
  constructor
  · intro hFib m₁ m₂ c hSurfEq
    have hCtx := hFib (m₁, c) (m₂, c) (congrArg (fun s => (s, c)) hSurfEq)
    have h12 : valid t m₁ c → valid t m₂ c ∧ m₂ = m₁ := fun hv₁ =>
      (hCtx m₁).mp ⟨hv₁, rfl⟩
    have h21 : valid t m₂ c → valid t m₁ c := fun hv₂ =>
      ((hCtx m₂).mpr ⟨hv₂, rfl⟩).1
    exact ⟨⟨fun hv₁ => (h12 hv₁).1, h21⟩, fun hv₁ => (h12 hv₁).2.symm⟩
  · intro hAll mc₁ mc₂ hSumEq
    cases mc₁ with
    | mk m₁ c₁ =>
      cases mc₂ with
      | mk m₂ c₂ =>
        have hSurfEq : surf t m₁ = surf t m₂ := congrArg Prod.fst hSumEq
        have hcEq : c₁ = c₂ := congrArg Prod.snd hSumEq
        subst hcEq
        intro mTarget
        have hPair := hAll m₁ m₂ c₁ hSurfEq
        constructor
        · intro h1
          have hv2 : valid t m₂ c₁ := hPair.1.mp h1.1
          have hmEq : m₁ = m₂ := hPair.2 h1.1
          exact ⟨hv2, hmEq.symm.trans h1.2⟩
        · intro h2
          have hv1 : valid t m₁ c₁ := hPair.1.mpr h2.1
          have hmEq : m₁ = m₂ := hPair.2 hv1
          exact ⟨hv1, hmEq.trans h2.2⟩

theorem losslessAt_implies_slotDisjointAt {M C S : Type}
    (valid : TimeValid M C) (surf : TimeSurface M S) (t : Nat)
    (hLoss : LosslessAt valid surf t) : SlotDisjointAt valid surf t :=
  fun m₁ m₂ c hEq hv₁ _ =>
    ((slotDisjointAt_iff_losslessAt valid surf t).mp hLoss m₁ m₂ c hEq).2 hv₁

/-! ## Part 2: Steady-State Compression Advantage (`chunking_strictly_lowers_ifaceDraw`) -/

def compIfaceDraw (freq stepLen : Nat) : Nat := freq * stepLen
def chunkIfaceDraw (freq : Nat) : Nat := freq * 1

/-- Chunking a compositional phrase of `stepLen ≥ 2` at frequency `freq ≥ 1` strictly lowers
steady-state `ifaceDraw`. -/
theorem chunking_strictly_lowers_ifaceDraw {freq stepLen : Nat}
    (hFreq : 1 ≤ freq) (hLen : 2 ≤ stepLen) :
    chunkIfaceDraw freq < compIfaceDraw freq stepLen := by
  have hPos : 0 < freq := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hFreq
  have hStep : 1 < stepLen := Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) hLen
  exact Nat.mul_lt_mul_of_pos_left hStep hPos

/-- Concrete viability-cone witness: compositional expression (`stepLen = 3`, `freq = 2`) exceeds
`reserve = 7`, whereas chunked atom (`chunkIfaceDraw = 2`) stays inside `floor + actionDraw + ifaceDraw ≤ reserve`. -/
theorem compositional_over_reserve_vs_chunked_viable :
    let floor := 1
    let actionDraw := 2
    let reserve := 7
    let freq := 2
    let stepLen := 3
    reserve < floor + actionDraw + compIfaceDraw freq stepLen ∧
      floor + actionDraw + chunkIfaceDraw freq ≤ reserve :=
  ⟨by decide, by decide⟩

/-! ## Part 3: Semi-Transparent Drift Collision Phase Transition -/

inductive DriftMeaning where
  | chiralPair
  | approxBound
  deriving DecidableEq

inductive DriftContext where
  | geomCtx
  | quantityCtx
  deriving DecidableEq

inductive DriftSurface where
  | zuoYouToken
  deriving DecidableEq

/-- At `t = 0`, `chiralPair` only occurs in `geomCtx` and `approxBound` only in `quantityCtx`.
For `t ≥ 1`, semi-transparent drift lets `chiralPair` and `approxBound` co-occur in `quantityCtx`. -/
def driftValid : TimeValid DriftMeaning DriftContext
  | 0, .chiralPair, .geomCtx => True
  | 0, .chiralPair, .quantityCtx => False
  | 0, .approxBound, .geomCtx => False
  | 0, .approxBound, .quantityCtx => True
  | _ + 1, .chiralPair, .geomCtx => True
  | _ + 1, .chiralPair, .quantityCtx => True
  | _ + 1, .approxBound, .geomCtx => False
  | _ + 1, .approxBound, .quantityCtx => True

def driftSurf : TimeSurface DriftMeaning DriftSurface :=
  fun _ _ => .zuoYouToken

theorem t0_slotDisjoint_holds :
    SlotDisjointAt driftValid driftSurf 0 := by
  intro m₁ m₂ c _ hv₁ hv₂
  cases m₁ <;> cases m₂ <;> cases c <;>
    first | rfl | exact False.elim hv₁ | exact False.elim hv₂

/-- Same-surface-context agreement at `t = 1` on `DriftMeaning × DriftContext`. -/
def driftAgreeAt1 (mc₁ mc₂ : DriftMeaning × DriftContext) : Prop :=
  slotSummaryAt driftSurf 1 mc₁ = slotSummaryAt driftSurf 1 mc₂

def isChiralMeaning (mc : DriftMeaning × DriftContext) : Prop :=
  mc.1 = .chiralPair

/-- At `t = 1`, context drift merges both meanings into `(zuoYouToken, quantityCtx)`, breaking
`SlotDisjointAt 1` and refuting every closed certificate (`Becoming.Kernel.Modal.agree_refutes_closed_cert`). -/
theorem t1_drift_refutes_closed_cert :
    ¬ SlotDisjointAt driftValid driftSurf 1 ∧
      ∀ cert : (DriftMeaning × DriftContext) → Prop,
        Closed driftAgreeAt1 cert →
        ¬ ((∀ u, isChiralMeaning u → cert u) ∧ (∀ u, cert u → isChiralMeaning u)) := by
  constructor
  · intro hDisj
    have hEq := hDisj .chiralPair .approxBound .quantityCtx rfl trivial trivial
    exact DriftMeaning.noConfusion hEq
  · intro cert hClosed
    exact (agree_refutes_closed_cert
      (Agree := driftAgreeAt1)
      (PropU := isChiralMeaning)
      (u₁ := (.chiralPair, .quantityCtx))
      (u₂ := (.approxBound, .quantityCtx))
      rfl rfl (fun h => DriftMeaning.noConfusion h) cert hClosed).2.2

/-! ## Part 4: Irreversible `SEVERED` (`T2`) vs `ReversibleChunk` + Overhead Wall -/

set_option genInjectivity false in
/-- World state during chunk evolution: epoch `t` and current `reserve`. -/
structure DriftWorldState where
  epoch : Nat
  reserve : Nat
  deriving DecidableEq

/-- Irreversible severed chunk (`T2` lineage cut): before `tShift` draws `1` against inflow `1`;
after `tShift` continues using the stale atomic habit and suffers mis-action draw `4` vs inflow `2`. -/
def irrevStep (tShift : Nat) (st : DriftWorldState) : DriftWorldState :=
  match ltBool st.epoch tShift with
  | true => { epoch := st.epoch + 1, reserve := st.reserve + 1 - 1 }
  | false => { epoch := st.epoch + 1, reserve := st.reserve + 2 - 4 }

/-- `ReversibleChunk` carrying a premise-invalidation unfreeze gate: before `tShift` draws `1`; at
`tShift` draws unfreeze check `checkDraw` plus base `1`; once unfrozen (`tShift < epoch`) stays in
adapted compositional mode (`draw = 2` vs `inflow = 2`). -/
def revChunkStep (tShift checkDraw : Nat) (st : DriftWorldState) : DriftWorldState :=
  match ltBool st.epoch tShift with
  | true => { epoch := st.epoch + 1, reserve := st.reserve + 1 - 1 }
  | false =>
    match Nat.beq st.epoch tShift with
    | true => { epoch := st.epoch + 1, reserve := st.reserve + 2 - (1 + checkDraw) }
    | false => { epoch := st.epoch + 1, reserve := st.reserve + 2 - 2 }

def iterDrift (step : DriftWorldState → DriftWorldState) : Nat → DriftWorldState → DriftWorldState
  | 0, st => st
  | n + 1, st => iterDrift step n (step st)

theorem iterDrift_add (step : DriftWorldState → DriftWorldState) (a : Nat) :
    ∀ (b : Nat) (st : DriftWorldState),
      iterDrift step (a + b) st = iterDrift step a (iterDrift step b st)
  | 0, _ => rfl
  | b + 1, st => iterDrift_add step a b (step st)

/-- Witness: from `reserve = 4`, `tShift = 2`, irreversible `SEVERED` chunk drains `reserve` to `0`
by step `4`. -/
theorem irreversible_chunk_drains_after_shift :
    let st0 : DriftWorldState := { epoch := 0, reserve := 4 }
    (iterDrift (irrevStep 2) 4 st0).reserve = 0 :=
  rfl

theorem revChunk_step_ge_3 (t : Nat) (ht : 3 ≤ t) (r : Nat) :
    revChunkStep 2 1 { epoch := t, reserve := r } = { epoch := t + 1, reserve := r } := by
  have hNotLt : ltBool t 2 = false :=
    ltBool_false_of_le 2 t (Nat.le_trans (Nat.le_succ 2) ht)
  have hNotEq : Nat.beq t 2 = false := by
    cases h : Nat.beq t 2 with
    | false => rfl
    | true =>
      have hEq : t = 2 := Nat.eq_of_beq_eq_true h
      exact absurd (Nat.le_trans ht (Nat.le_of_eq hEq)) (Nat.not_succ_le_self 2)
  change (match ltBool t 2 with
    | true => DriftWorldState.mk (t + 1) (r + 1 - 1)
    | false =>
      match Nat.beq t 2 with
      | true => DriftWorldState.mk (t + 1) (r + 2 - (1 + 1))
      | false => DriftWorldState.mk (t + 1) (r + 2 - 2)) = DriftWorldState.mk (t + 1) r
  cases h1 : ltBool t 2 with
  | true => exact absurd (h1.symm.trans hNotLt) Bool.noConfusion
  | false =>
    cases h2 : Nat.beq t 2 with
    | true => exact absurd (h2.symm.trans hNotEq) Bool.noConfusion
    | false => rfl

theorem revChunk_invariant_ge_3 :
    ∀ k t r, 3 ≤ t → 2 ≤ r →
      2 ≤ (iterDrift (revChunkStep 2 1) k { epoch := t, reserve := r }).reserve
  | 0, _, _, _, hr => hr
  | k + 1, t, r, ht, hr => by
    change 2 ≤ (iterDrift (revChunkStep 2 1) k (revChunkStep 2 1 { epoch := t, reserve := r })).reserve
    have hEq : revChunkStep 2 1 { epoch := t, reserve := r } = { epoch := t + 1, reserve := r } :=
      revChunk_step_ge_3 t ht r
    exact hEq ▸ revChunk_invariant_ge_3 k (t + 1) r (Nat.le_succ_of_le ht) hr

/-- Constructive survival theorem: `ReversibleChunk` (`checkDraw = 1`) maintains `floor = 2 ≤ reserve`
at every step `k : Nat`. -/
theorem reversible_chunk_survives_shift :
    ∀ k : Nat, 2 ≤ (iterDrift (revChunkStep 2 1) k { epoch := 0, reserve := 4 }).reserve
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k + 3 => by
    have hSplit :
        iterDrift (revChunkStep 2 1) (k + 3) { epoch := 0, reserve := 4 } =
          iterDrift (revChunkStep 2 1) k (iterDrift (revChunkStep 2 1) 3 { epoch := 0, reserve := 4 }) :=
      iterDrift_add (revChunkStep 2 1) k 3 { epoch := 0, reserve := 4 }
    have hAt3 : iterDrift (revChunkStep 2 1) 3 { epoch := 0, reserve := 4 } =
        { epoch := 3, reserve := 4 } := rfl
    exact (hSplit.trans (congrArg (iterDrift (revChunkStep 2 1) k) hAt3)) ▸
      revChunk_invariant_ge_3 k 3 4 (Nat.le_refl 3) (by decide)

/-- Sharpness wall: when unfreeze check overhead `checkDraw = 4` exceeds available headroom
(`reserve = 4`, `floor = 2`), even a `ReversibleChunk` breaches `floor` at `tShift = 2`. -/
theorem unfreeze_overhead_wall :
    let st0 : DriftWorldState := { epoch := 0, reserve := 4 }
    (iterDrift (revChunkStep 2 4) 3 st0).reserve < 2 :=
  Nat.lt_succ_self 1

end LivingLanguageDynamics.DiachronicDrift
