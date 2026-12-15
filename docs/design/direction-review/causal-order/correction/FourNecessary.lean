import FourSignals
import ReuseOutput

/-!
# FourNecessary: Lower Bound of Four Distinct Signals Across the Expansion Family

Shows that if a single anonymous update rule `up : (M → Prop) → M` works on every expanded
background `B : Background T` in the `Expansion` family (even when the readout `read` is allowed to
vary with `B`), then for every `B` and every causal signal assignment `v` satisfying
`Signals (immediate B.model) up v`, the four values emitted at `B.p`, `B.d`, `report`, and `review`
are pairwise distinct (`four_necessary`).

Scope limit: this lower bound applies specifically to anonymous set-message update rules over the
`Expansion` template family and does not make claims about other models or non-anonymous protocols.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

private theorem separate {M : Type u} {up : (M → Prop) → M}
    (works : ∀ {T : Type u} (B : Background T), ∃ read, Works up read B)
    {T : Type u} (B : Background T) {v : Node T → M} (hv : Signals (immediate B.model) up v) :
    v (.inr report) ≠ v (.inr review) := by
  rcases works B with ⟨_, w, hw, run⟩
  have hneq : w (.inr report) ≠ w (.inr review) :=
    (values_necessary run B.exclusive (by intro h; cases h) B.openPair B.shared).2
  rcases B.model.visible (.inr report) with ⟨_, hxr⟩
  rcases B.model.visible (.inr review) with ⟨_, hxs⟩
  have hvr : v (.inr report) = w (.inr report) :=
    signals_agree hv hw (fun _ _ _ => Iff.rfl) (.inr report) hxr
  have hvs : v (.inr review) = w (.inr review) :=
    signals_agree hv hw (fun _ _ _ => Iff.rfl) (.inr review) hxs
  rw [hvr, hvs]
  exact hneq

private theorem triple_eq_pair_of_bottom_eq_next {M : Type u} (up : (M → Prop) → M) (m : M)
    (h : bottom up = nextMsg up) :
    triple up m = pair up m := by
  unfold triple pair
  apply congrArg up
  funext z
  apply propext
  rw [h]
  constructor
  · rintro (hz | hz | hz)
    · exact Or.inl hz
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact Or.inl hz
    · exact Or.inr (Or.inr hz)

private theorem triple_eq_pair_of_eq_next {M : Type u} (up : (M → Prop) → M) {m : M}
    (h : m = nextMsg up) :
    triple up m = pair up m := by
  unfold triple pair
  apply congrArg up
  funext z
  apply propext
  rw [h]
  constructor
  · rintro (hz | hz | hz)
    · exact Or.inl hz
    · exact Or.inr hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)

private theorem pair_bottom {M : Type u} (up : (M → Prop) → M) :
    pair up (bottom up) = nextMsg up := by
  unfold pair nextMsg
  apply congrArg up
  funext z
  apply propext
  constructor
  · rintro (hz | hz) <;> exact hz
  · intro hz
    exact Or.inl hz

private theorem u_ne_next {M : Type u} {up : (M → Prop) → M}
    (works : ∀ {T : Type u} (B : Background T), ∃ read, Works up read B)
    {T : Type u} (B : Background T) {v : Node T → M} (hv : Signals (immediate B.model) up v) :
    v (.inl B.u) ≠ nextMsg up := by
  intro hm
  rcases B.wires hv with ⟨_, _, hrep, hrev⟩
  exact separate works B hv
    (hrep.trans ((triple_eq_pair_of_eq_next up hm).trans hrev.symm))

private theorem u_ne_bottom {M : Type u} {up : (M → Prop) → M}
    (works : ∀ {T : Type u} (B : Background T), ∃ read, Works up read B)
    {T : Type u} (B : Background T) {v : Node T → M} (hv : Signals (immediate B.model) up v) :
    v (.inl B.u) ≠ bottom up := by
  intro hm
  let B' : Background (Option (Node T)) := B.reuse review (Or.inr rfl)
  rcases signals_exist (immediate B'.model) up with ⟨w, hw⟩
  have hwu : w (.inl B'.u) = v (.inr review) :=
    (B.reuse_signals review (Or.inr rfl) hv hw (.inr review)).symm
  have hrev : v (.inr review) = nextMsg up := by
    rcases B.wires hv with ⟨_, _, _, hrev⟩
    rw [hrev, hm]
    exact pair_bottom up
  exact u_ne_next works B' hw (hwu.trans hrev)

private theorem endpoint_ne_low {M : Type u} {up : (M → Prop) → M}
    (works : ∀ {T : Type u} (B : Background T), ∃ read, Works up read B)
    {T : Type u} (B : Background T) {v : Node T → M} (hv : Signals (immediate B.model) up v)
    (t : EndPoint) (ht : t = report ∨ t = review) :
    v (.inr t) ≠ bottom up ∧ v (.inr t) ≠ nextMsg up := by
  let B' : Background (Option (Node T)) := B.reuse t ht
  rcases signals_exist (immediate B'.model) up with ⟨w, hw⟩
  have hwt : v (.inr t) = w (.inl B'.u) :=
    B.reuse_signals t ht hv hw (.inr t)
  rw [hwt]
  exact ⟨u_ne_bottom works B' hw, u_ne_next works B' hw⟩

/-- Any anonymous update rule `up` that works across all `Expansion` backgrounds (even with
background-dependent readouts) must emit four pairwise distinct signals at `B.p`, `B.d`, `report`,
and `review` in every background `B`. -/
theorem four_necessary {M : Type u} (up : (M → Prop) → M)
    (works : ∀ {T : Type u} (B : Background T), ∃ read, Works up read B)
    {T : Type u} (B : Background T) {v : Node T → M} (hv : Signals (immediate B.model) up v) :
    let x := v (.inl B.p)
    let y := v (.inl B.d)
    let r := v (.inr report)
    let s := v (.inr review)
    x ≠ y ∧ x ≠ r ∧ x ≠ s ∧ y ≠ r ∧ y ≠ s ∧ r ≠ s := by
  have hx : v (.inl B.p) = bottom up := at_zero hv B.levels.1
  have hy : v (.inl B.d) = nextMsg up := at_one hv B.levels.2.1
  have hxy : bottom up ≠ nextMsg up := by
    intro hbn
    rcases B.wires hv with ⟨_, _, hrep, hrev⟩
    exact separate works B hv
      (hrep.trans ((triple_eq_pair_of_bottom_eq_next up _ hbn).trans hrev.symm))
  rcases endpoint_ne_low works B hv report (Or.inl rfl) with ⟨hr0, hr1⟩
  rcases endpoint_ne_low works B hv review (Or.inr rfl) with ⟨hs0, hs1⟩
  have hrs : v (.inr report) ≠ v (.inr review) := separate works B hv
  refine ⟨?_, ?_, ?_, ?_, ?_, hrs⟩
  · rw [hx, hy]
    exact hxy
  · rw [hx]
    exact Ne.symm hr0
  · rw [hx]
    exact Ne.symm hs0
  · rw [hy]
    exact Ne.symm hr1
  · rw [hy]
    exact Ne.symm hs1

end Intrinsic.Repair.Expansion
