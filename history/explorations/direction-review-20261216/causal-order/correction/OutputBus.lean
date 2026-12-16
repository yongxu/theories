import ExtraOpening
import ExpansionSignals

/-!
# OutputBus: Physical Output Channels and Causal Heights of the Grown Expansion

Characterizes the physical output-emitting sinks and causal heights of the grown expansion
`B.grow.model` over an anchored finite causal background `B : Background T`:
- `Anchored B` states that the only maximal elements of `B.net` are the three anchor events
  `B.p`, `B.d`, and `B.u`.
- `outputs H d _e` marks causal sinks (events with no strict causal successors in `H`).
- `Background.sinks` proves that over an anchored background, the causal sinks of `B.grow.model`
  are precisely `job T` and the four added endpoints.
- `Background.job_short` proves `height B.grow.model (job T) = 1`.
- `Background.endpoint_heights` fixes the causal heights of the four added endpoints (`first` at
  `1`, `second` at `2`, and `report`, `review` strictly above `2`).
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

variable {T : Type u}

/-- A background causal net is anchored when its only maximal elements are `p`, `d`, and `u`. -/
def Anchored (B : Background T) : Prop :=
  ∀ i, (∀ j, ¬B.net.prec i j) → i = B.p ∨ i = B.d ∨ i = B.u

/-- Physical output channel: `d` is a causal sink in `H` (has no strict causal successors). -/
def outputs {S E : Type u} {D : System S} (H : Presentation D E) (d _e : E) : Prop :=
  ∀ f, ¬ H.net.prec d f

private theorem no_after_job (B : Background T) (x : Plus T) :
    ¬ B.grow.net.prec (.inr .nextTask) x := by
  cases x with
  | inl _ => exact fun h => h
  | inr a =>
    cases a with
    | repair => exact B.fixup_source (job T)
    | nextTask => exact B.grow.net.precIrrefl (.inr .nextTask)

/-- The causal sinks of `B.grow.model` over an anchored background are precisely `job T` and the
four added endpoints. -/
theorem Background.sinks (B : Background T) (trim : Anchored B) (d e : Node (Plus T)) :
    outputs B.grow.model d e ↔ d = job T ∨ ∃ t : EndPoint, d = .inr t := by
  constructor
  · intro hout
    cases d with
    | inr t => exact Or.inr ⟨t, rfl⟩
    | inl x =>
      cases x with
      | inr a =>
        cases a with
        | repair =>
          exact False.elim (hout (job T) ((B.job_prior (fixup T)).mpr (Or.inl rfl)))
        | nextTask => exact Or.inl rfl
      | inl i =>
        by_cases hmax : ∀ j, ¬ B.net.prec i j
        · rcases trim i hmax with rfl | rfl | rfl
          · exact False.elim (hout (.inr first) ⟨B.grow.p, Or.inl rfl, Or.inl rfl⟩)
          · exact False.elim
              (hout (.inr second) ⟨B.grow.d, Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩), Or.inl rfl⟩)
          · exact False.elim
              (hout (.inr report) ⟨B.grow.u, Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩), Or.inl rfl⟩)
        · have hex : ∃ j, B.net.prec i j := Classical.byContradiction fun hno =>
            hmax fun j hij => hno ⟨j, hij⟩
          rcases hex with ⟨j, hij⟩
          exact False.elim (hout (.inl (.inl j)) hij)
  · rintro (rfl | ⟨_, rfl⟩) f hf
    · cases f with
      | inl x => exact no_after_job B x hf
      | inr t =>
        rcases hf with ⟨j, hj, hnj⟩
        rcases hnj with rfl | hlt
        · rcases hj with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · exact no_after_job B j hlt
    · exact hf

/-- `job T` has causal height `1`: it lies above `fixup T`, and every strict predecessor of `job T`
has causal height `0`. -/
theorem Background.job_short (B : Background T) : height B.grow.model (job T) = 1 := by
  have hfix : B.grow.model.net.prec (fixup T) (job T) :=
    (B.job_prior (fixup T)).mpr (Or.inl rfl)
  have hpos : 0 < height B.grow.model (job T) :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (height_lt hfix)
  rcases height_cases B.grow.model (job T) with h0 | ⟨a, ha, hha⟩
  · rw [h0] at hpos
    exact False.elim (Nat.lt_irrefl 0 hpos)
  · have ha0 : height B.grow.model a = 0 := by
      rcases (B.job_prior a).mp ha with rfl | ⟨i, rfl, hid⟩
      · rcases height_cases B.grow.model (fixup T) with hf0 | ⟨b, hbf, _⟩
        · exact hf0
        · exact False.elim (B.fixup_source b hbf)
      · rcases B.reserve.other (.inl (.inl i)) ha with hfixEq | ⟨hsec, _⟩
        · injection hfixEq with h
          cases h
        · rcases hsec with ⟨j, hj, hij⟩
          rcases hj with rfl | ⟨_, rfl⟩ | ⟨hbad, _⟩
          · rcases hij with heq | hlt
            · rw [heq]
              exact B.grow.levels.1
            · exact False.elim (B.grow.source (.inl i) hlt)
          · rcases hij with heq | hlt
            · injection heq with hi
              exact False.elim (B.net.precIrrefl B.d (hi ▸ hid))
            · have hprec : B.grow.model.net.prec (.inl (.inl i)) (.inl B.grow.d) := hlt
              have hlt' : height B.grow.model (.inl (.inl i)) <
                  height B.grow.model (.inl B.grow.d) := height_lt hprec
              rw [B.grow.levels.2.1] at hlt'
              cases h : height B.grow.model (.inl (.inl i)) with
              | zero => rfl
              | succ n =>
                rw [h] at hlt'
                exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ hlt'))
          · rcases hbad with h | h <;> cases h
    rw [ha0] at hha
    exact hha.symm

private theorem endpoints_heights_of {U : Type u} (B : Background U) :
    height B.model (.inr first) = 1 ∧ height B.model (.inr second) = 2 ∧
      2 < height B.model (.inr report) ∧ 2 < height B.model (.inr review) := by
  rcases B.levels with ⟨hp, hd, hu⟩
  have hfirst : height B.model (.inr first) = 1 := by
    have hp_in : (immediate B.model).input (.inl B.p) (.inr first) :=
      (B.parent_iff B.p first).mpr (Or.inl rfl)
    have hge : 1 ≤ height B.model (.inr first) := by
      have hlt := height_lt ((immediate B.model).earlier hp_in)
      rw [hp] at hlt
      exact Nat.succ_le_of_lt hlt
    have hle : height B.model (.inr first) ≤ 1 := by
      rcases height_cases B.model (.inr first) with h0 | ⟨a, haf, hha⟩
      · rw [h0]
        exact Nat.zero_le 1
      · have himm : (immediate B.model).input a (.inr first) := ⟨haf, height_cover haf hha⟩
        cases a with
        | inr s => exact False.elim (B.no_output s (.inr first) himm)
        | inl i =>
          rcases (B.parent_iff i first).mp himm with rfl | ⟨hbad, _⟩ | ⟨hbad, _⟩
          · rw [← hha, hp]
            exact Nat.le_refl 1
          · rcases hbad with h | h <;> cases h
          · rcases hbad with h | h <;> cases h
    exact Nat.le_antisymm hle hge
  have hsecond : height B.model (.inr second) = 2 := by
    have hd_in : (immediate B.model).input (.inl B.d) (.inr second) :=
      (B.parent_iff B.d second).mpr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))
    have hge : 2 ≤ height B.model (.inr second) := by
      have hlt := height_lt ((immediate B.model).earlier hd_in)
      rw [hd] at hlt
      exact Nat.succ_le_of_lt hlt
    have hle : height B.model (.inr second) ≤ 2 := by
      rcases height_cases B.model (.inr second) with h0 | ⟨a, has, hha⟩
      · rw [h0]
        exact Nat.zero_le 2
      · have himm : (immediate B.model).input a (.inr second) := ⟨has, height_cover has hha⟩
        cases a with
        | inr s => exact False.elim (B.no_output s (.inr second) himm)
        | inl i =>
          rcases (B.parent_iff i second).mp himm with rfl | ⟨_, rfl⟩ | ⟨hbad, _⟩
          · rw [← hha, hp]
            exact Nat.le_succ 1
          · rw [← hha, hd]
            exact Nat.le_refl 2
          · rcases hbad with h | h <;> cases h
    exact Nat.le_antisymm hle hge
  have hreport : 2 < height B.model (.inr report) := by
    have hu_in : (immediate B.model).input (.inl B.u) (.inr report) :=
      (B.parent_iff B.u report).mpr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hu)
      (height_lt ((immediate B.model).earlier hu_in))
  have hreview : 2 < height B.model (.inr review) := by
    have hu_in : (immediate B.model).input (.inl B.u) (.inr review) :=
      (B.parent_iff B.u review).mpr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩))
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hu)
      (height_lt ((immediate B.model).earlier hu_in))
  exact ⟨hfirst, hsecond, hreport, hreview⟩

/-- Causal heights of the four added endpoints in `B.grow.model`: `first` at `1`, `second` at `2`,
and `report` and `review` strictly above `2`. -/
theorem Background.endpoint_heights (B : Background T) :
    height B.grow.model (.inr first) = 1 ∧ height B.grow.model (.inr second) = 2 ∧
      2 < height B.grow.model (.inr report) ∧ 2 < height B.grow.model (.inr review) :=
  endpoints_heights_of B.grow

end Intrinsic.Repair.Expansion
