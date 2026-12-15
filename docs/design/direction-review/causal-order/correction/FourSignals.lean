import SignalEquations

/-!
# FourSignals: One Fixed Four-Signal Rule Across the Expansion Template Family

Establishes that a single background-independent four-signal rule `(encode, readFour)` works for
every `B : Background T` in the `Expansion` template family:
- `Works up read B` states that the fixed update rule `up` and readout `read` admit a causal signal
  assignment over `immediate B.model` that follows `disputed B.model (.inr report) (.inr review)`
  along `Intrinsic.Repair.shared B.model`.
- `Mark` provides four messages (`root`, `low`, `plain`, `marked`), with `encode` classifying
  incoming message sets via `Classical` proposition decidability and `readFour` reading the four
  fixed endpoint codes.
- `high_of_gt_one` shows that in any presentation `H`, any event of causal height strictly above `1`
  emits `.marked` or `.plain` under `encode`.
- `four_suffice` combines `signals_exist`, `Background.wires`, `Background.levels`, and
  `values_suffice` to prove `Works encode readFour B` for every `B : Background T`.

Scope limit: this proves sufficiency of four fixed messages for the `Expansion` template family
using classical decidability of `Prop`; it does not claim learning, computable inference without
classical assumptions, or universality for arbitrary causal graphs.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

/-- A fixed anonymous update rule `up` and readout `read` succeed on `B` when they admit a causal
signal assignment over `immediate B.model` following `disputed B.model (.inr report) (.inr review)`
along `Intrinsic.Repair.shared B.model`. -/
def Works {M : Type u} (up : (M → Prop) → M) (read : M → (M → Prop) → Prop)
    {T : Type u} (B : Background T) : Prop :=
  ∃ v : Node T → M, Signals (immediate B.model) up v ∧
    Follows (immediate B.model) (Intrinsic.Repair.shared B.model) (.inr first) (.inr second)
      (disputed B.model (.inr report) (.inr review))
      (bySignals B.model (.inr first) (.inr second) v read)

/-- Four-element anonymous signal alphabet. -/
inductive Mark : Type u where
  | root | low | plain | marked

/-- Fixed background-independent update rule over `Mark` (using classical decidability on `Prop`). -/
noncomputable def encode (n : Mark.{u} → Prop) : Mark.{u} :=
  @ite Mark.{u} (n .low) (Classical.propDecidable _) .marked
    (@ite Mark.{u} (n .plain ∨ n .marked) (Classical.propDecidable _) .plain
      (@ite Mark.{u} (n .root) (Classical.propDecidable _) .low .root))

/-- Fixed local readout over `Mark` selecting `.low` vs `.marked` on `.marked` without `.plain`. -/
def readFour : Mark.{u} → (Mark.{u} → Prop) → Prop :=
  chooseBy .low .marked .marked .plain

theorem encode_of_low {n : Mark.{u} → Prop} (h : n .low) :
    encode n = .marked := by
  unfold encode
  exact if_pos h

theorem encode_of_high {n : Mark.{u} → Prop} (hnl : ¬ n .low)
    (hh : n .plain ∨ n .marked) :
    encode n = .plain := by
  unfold encode
  rw [if_neg hnl, if_pos hh]

theorem encode_of_root {n : Mark.{u} → Prop} (hnl : ¬ n .low)
    (hnh : ¬ (n .plain ∨ n .marked)) (hr : n .root) :
    encode n = .low := by
  unfold encode
  rw [if_neg hnl, if_neg hnh, if_pos hr]

theorem encode_of_empty {n : Mark.{u} → Prop} (hnl : ¬ n .low)
    (hnh : ¬ (n .plain ∨ n .marked)) (hnr : ¬ n .root) :
    encode n = .root := by
  unfold encode
  rw [if_neg hnl, if_neg hnh, if_neg hnr]

private theorem encode_ne_root {n : Mark.{u} → Prop} (hne : ∃ z, n z) :
    encode n ≠ .root := by
  rcases hne with ⟨z, hz⟩
  by_cases hl : n .low
  · rw [encode_of_low hl]
    intro h
    cases h
  · by_cases hh : n .plain ∨ n .marked
    · rw [encode_of_high hl hh]
      intro h
      cases h
    · cases z with
      | root =>
        rw [encode_of_root hl hh hz]
        intro h
        cases h
      | low => exact False.elim (hl hz)
      | plain => exact False.elim (hh (Or.inl hz))
      | marked => exact False.elim (hh (Or.inr hz))

private theorem encode_high_of_nonroot {n : Mark.{u} → Prop}
    (h : ∃ z, n z ∧ z ≠ .root) :
    encode n = .marked ∨ encode n = .plain := by
  rcases h with ⟨z, hz, hne⟩
  by_cases hl : n .low
  · exact Or.inl (encode_of_low hl)
  · cases z with
    | root => exact False.elim (hne rfl)
    | low => exact False.elim (hl hz)
    | plain => exact Or.inr (encode_of_high hl (Or.inl hz))
    | marked => exact Or.inr (encode_of_high hl (Or.inr hz))

private theorem bottom_encode : bottom encode.{u} = .root :=
  encode_of_empty (fun h => h) (by rintro (h | h) <;> exact h) (fun h => h)

private theorem nextMsg_encode : nextMsg encode.{u} = .low := by
  unfold nextMsg
  rw [bottom_encode]
  exact encode_of_root (by intro h; cases h) (by rintro (h | h) <;> cases h) rfl

private theorem pair_encode_low : pair encode.{u} .low = .marked := by
  unfold pair
  exact encode_of_low (Or.inr rfl)

private theorem triple_encode (m : Mark.{u}) : triple encode.{u} m = .marked := by
  unfold triple
  exact encode_of_low (Or.inr (Or.inl nextMsg_encode))

private theorem pair_encode_high {m : Mark.{u}} (hm : m = .marked ∨ m = .plain) :
    pair encode.{u} m = .plain := by
  unfold pair
  rw [bottom_encode]
  rcases hm with rfl | rfl
  · exact encode_of_high (by rintro (h | h) <;> cases h) (Or.inr (Or.inr rfl))
  · exact encode_of_high (by rintro (h | h) <;> cases h) (Or.inl (Or.inr rfl))

private theorem nonroot_of_pos {S E : Type u} {D : System S} {H : Presentation D E}
    {v : E → Mark.{u}} (hv : Signals (immediate H) encode.{u} v)
    {e : E} (hpos : 0 < height H e) :
    v e ≠ .root := by
  rcases height_cases H e with h0 | ⟨d, hde, hhd⟩
  · rw [h0] at hpos
    exact False.elim (Nat.lt_irrefl 0 hpos)
  · have himm : (immediate H).input d e := ⟨hde, height_cover hde hhd⟩
    rw [hv e]
    exact encode_ne_root ⟨v d, d, himm, rfl⟩

/-- Any event of causal height strictly greater than `1` emits `.marked` or `.plain` under
`encode` over the immediate-cover feed. -/
theorem high_of_gt_one {S E : Type u} {D : System S} {H : Presentation D E}
    {v : E → Mark.{u}} (hv : Signals (immediate H) encode.{u} v)
    {e : E} (hgt : 1 < height H e) :
    v e = .marked ∨ v e = .plain := by
  rcases height_cases H e with h0 | ⟨d, hde, hhd⟩
  · rw [h0] at hgt
    exact False.elim (Nat.not_lt_zero 1 hgt)
  · have hdpos : 0 < height H d := by
      rw [← hhd] at hgt
      exact Nat.lt_of_succ_lt_succ hgt
    have himm : (immediate H).input d e := ⟨hde, height_cover hde hhd⟩
    rw [hv e]
    exact encode_high_of_nonroot ⟨v d, ⟨d, himm, rfl⟩, nonroot_of_pos hv hdpos⟩

/-- The single fixed four-signal rule `(encode, readFour)` suffices for every expanded history
`B : Background T` in the `Expansion` template family. -/
theorem four_suffice {T : Type u} (B : Background T) : Works encode readFour B := by
  rcases signals_exist (immediate B.model) encode.{u} with ⟨v, hv⟩
  rcases B.wires hv with ⟨hfirst, hsecond, hreport, hreview⟩
  have hv1 : v (.inr first) = .low := hfirst.trans nextMsg_encode
  have hv2 : v (.inr second) = .marked := by
    rw [hsecond, nextMsg_encode, pair_encode_low]
  have hu : v (.inl B.u) = .marked ∨ v (.inl B.u) = .plain :=
    high_of_gt_one hv B.levels.2.2
  have hvq : v (.inr report) = .marked :=
    hreport.trans (triple_encode (v (.inl B.u)))
  have hvs : v (.inr review) = .plain :=
    hreview.trans (pair_encode_high hu)
  have h12 : v (.inr first) ≠ v (.inr second) := by
    rw [hv1, hv2]
    intro h
    cases h
  have hqs : v (.inr report) ≠ v (.inr review) := by
    rw [hvq, hvs]
    intro h
    cases h
  have hfol :
      Follows (immediate B.model) (Intrinsic.Repair.shared B.model)
        (.inr first) (.inr second) (disputed B.model (.inr report) (.inr review))
        (bySignals B.model (.inr first) (.inr second) v
          (chooseBy (v (.inr first)) (v (.inr second)) (v (.inr report)) (v (.inr review)))) :=
    values_suffice hv B.exclusive B.shared h12 hqs
  rw [hv1, hv2, hvq, hvs] at hfol
  exact ⟨v, hv, hfol⟩

end Intrinsic.Repair.Expansion
