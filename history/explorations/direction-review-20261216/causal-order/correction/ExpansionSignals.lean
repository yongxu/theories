import ExpansionSites

/-!
# ExpansionSignals: Causal Heights, View Separation, and Realizability over Expanded Histories

Over any finite causal background `B : Background T` extended by the four endpoints
`first`, `second`, `report`, and `review`:
- `Background.levels` fixes the causal heights of the three anchor events (`p` at `0`, `d` at `1`,
  and `u` strictly above `1`).
- `Background.equal_height` shows `report` and `review` share the same causal height
  `height B.model (.inl B.u) + 1`.
- `Background.separates` proves that the immediate-cover feed `immediate B.model` assigns distinct
  anonymous views to `first` vs `second` and to `report` vs `review`.
- `Background.acts` concludes that an anonymous local-feedback controller over `immediate B.model`
  and `Intrinsic.Repair.shared B.model` realizes an admit-revoke-restore `Turn`.
- `Background.fails` shows that no local-feedback controller over `allEarlier B.model` (for any
  record-sharing relation `C`) can follow `disputed B.model (.inr report) (.inr review)`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

variable {T : Type u}

/-- Causal heights of the three anchor events in `B.model`: `p` has height `0`, `d` has height `1`,
and `u` has height strictly greater than `1`. -/
theorem Background.levels (B : Background T) :
    height B.model (.inl B.p) = 0 ∧ height B.model (.inl B.d) = 1 ∧
      1 < height B.model (.inl B.u) := by
  have hp : height B.model (.inl B.p) = 0 := by
    rcases height_cases B.model (.inl B.p) with h0 | ⟨a, ha, _⟩
    · exact h0
    · cases a with
      | inl i => exact False.elim (B.source i ha)
      | inr _ => exact False.elim ha
  have hd : height B.model (.inl B.d) = 1 := by
    rcases B.hasD with ⟨v, hvd⟩
    have hvd' : B.model.net.prec (.inl v) (.inl B.d) := hvd
    have hpos : 0 < height B.model (.inl B.d) :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (height_lt hvd')
    rcases height_cases B.model (.inl B.d) with h0 | ⟨a, had, hha⟩
    · rw [h0] at hpos
      exact False.elim (Nat.lt_irrefl 0 hpos)
    · cases a with
      | inr _ => exact False.elim had
      | inl w =>
        rcases height_cases B.model (.inl w) with hw0 | ⟨b, hbw, _⟩
        · rw [hw0] at hha
          exact hha.symm
        · cases b with
          | inr _ => exact False.elim hbw
          | inl x => exact False.elim (B.shortD x w hbw had)
  have hu : 1 < height B.model (.inl B.u) := by
    rcases B.hasU with ⟨v, w, hvw, hwu⟩
    have hvw' : B.model.net.prec (.inl v) (.inl w) := hvw
    have hwu' : B.model.net.prec (.inl w) (.inl B.u) := hwu
    have h1 : 0 < height B.model (.inl w) :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (height_lt hvw')
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h1) (height_lt hwu')
  exact ⟨hp, hd, hu⟩

private theorem height_above_u (B : Background T) {t : EndPoint}
    (ht : t = report ∨ t = review) :
    height B.model (.inr t) = height B.model (.inl B.u) + 1 := by
  have hu_in : (immediate B.model).input (.inl B.u) (.inr t) :=
    (B.parent_iff B.u t).mpr (Or.inr (Or.inr ⟨ht, rfl⟩))
  have hge : height B.model (.inl B.u) + 1 ≤ height B.model (.inr t) :=
    Nat.succ_le_of_lt (height_lt ((immediate B.model).earlier hu_in))
  have hle : height B.model (.inr t) ≤ height B.model (.inl B.u) + 1 := by
    rcases height_cases B.model (.inr t) with h0 | ⟨a, hat, hha⟩
    · rw [h0]
      exact Nat.zero_le _
    · have himm : (immediate B.model).input a (.inr t) := ⟨hat, height_cover hat hha⟩
      cases a with
      | inr s => exact False.elim (B.no_output s (.inr t) himm)
      | inl i =>
        rcases B.levels with ⟨hp, hd, hu⟩
        rw [← hha]
        rcases (B.parent_iff i t).mp himm with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rw [hp]
          exact Nat.succ_le_succ (Nat.zero_le _)
        · rw [hd]
          exact Nat.succ_le_succ (Nat.le_of_lt hu)
        · exact Nat.le_refl _
  exact Nat.le_antisymm hle hge

/-- Both `report` and `review` sit immediately above `u` and therefore have equal causal height. -/
theorem Background.equal_height (B : Background T) :
    height B.model (.inr report) = height B.model (.inr review) :=
  (height_above_u B (Or.inl rfl)).trans (height_above_u B (Or.inr rfl)).symm

private theorem sep_by_d (B : Background T) (s t : EndPoint)
    (hs : s = second ∨ s = report) (ht : ¬(t = second ∨ t = report)) :
    (immediate B.model).view (.inr s) ≠ (immediate B.model).view (.inr t) := by
  intro heq
  have hd_in : (immediate B.model).input (.inl B.d) (.inr s) :=
    (B.parent_iff B.d s).mpr (Or.inr (Or.inl ⟨hs, rfl⟩))
  rcases Feed.match_inputs heq hd_in with ⟨c, hct, hcd⟩
  have hhc : height B.model c = height B.model (.inl B.d) :=
    height_eq_of_view (I := immediate B.model) (fun _ _ h => h) hcd
  rcases B.levels with ⟨hp, hd, hu⟩
  cases c with
  | inr r => exact B.no_output r (.inr t) hct
  | inl i =>
    rw [hd] at hhc
    rcases (B.parent_iff i t).mp hct with rfl | ⟨hbad, _⟩ | ⟨_, rfl⟩
    · rw [hp] at hhc
      cases hhc
    · exact ht hbad
    · rw [hhc] at hu
      exact Nat.lt_irrefl 1 hu

/-- The immediate-cover feed distinguishes `first` from `second` and `report` from `review`. -/
theorem Background.separates (B : Background T) :
    (immediate B.model).view (.inr first) ≠ (immediate B.model).view (.inr second) ∧
    (immediate B.model).view (.inr report) ≠ (immediate B.model).view (.inr review) :=
  ⟨Ne.symm (sep_by_d B second first (Or.inl rfl) (by rintro (h | h) <;> cases h)),
    sep_by_d B report review (Or.inr rfl) (by rintro (h | h) <;> cases h)⟩

/-- Over `immediate B.model` and `Intrinsic.Repair.shared B.model`, a local-feedback controller
follows `disputed B.model (.inr report) (.inr review)` and realizes a full `Turn`. -/
theorem Background.acts (B : Background T) :
    ∃ gate, Follows (immediate B.model) (Intrinsic.Repair.shared B.model) (.inr first) (.inr second)
      (disputed B.model (.inr report) (.inr review)) gate ∧
      ∃ x y v z, Turn B.model gate (.inr first) (.inr second) (.inr report) (.inr review) x y v z :=
  (intrinsic_turn_iff B.exclusive (by intro h; cases h) B.openPair B.shared).mpr B.separates

/-- Under `allEarlier B.model`, no local-feedback controller for any record-sharing relation `C`
can follow `disputed B.model (.inr report) (.inr review)`. -/
theorem Background.fails (B : Background T) (C : Node T → Node T → Prop) :
    ¬∃ gate, Follows (allEarlier B.model) C (.inr first) (.inr second)
      (disputed B.model (.inr report) (.inr review)) gate :=
  merged_impossible B.equal_height B.exclusive (by intro h; cases h) B.openPair C

end Intrinsic.Repair.Expansion
