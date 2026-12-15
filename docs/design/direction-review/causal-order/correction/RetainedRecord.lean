import SourceSwitch
import HeightAndMessages

/-!
# RetainedRecord: Obstructions When Past History Cannot Be Rewritten

Analyzes switching from an old feed `I` to a new feed `J` at a concrete cut `x` without
rewriting messages already stored in `record H v x`:
- `switchAt I J x` splices `I` on seen events at `x` with `J` on unseen events (strictly as an
  analytical object; no external switch notification enters any update rule).
- `switch_covers` and `switch_past` show that cover inclusion is preserved and that any
  `I`-assignment extends to a `switchAt I J x`-assignment with the exact same record at `x`.
- `Blind I J x e f` holds when every `I`-machine's retained record at `x` makes `e` and `f`
  hear identical `J`-message sets, so no post-cut change of readout can separate `e` and `f`.
- `blind_iff`, `switch_seen`, `switch_inbox`, `same_inbox_iff`, and `blind_switch_iff`
  characterize `Blind I J x e f` via `inbox J I.view` and via views in `switchAt I J x`.
- `blind_heights_iff` specializes to `I = allEarlier H`: `Blind (allEarlier H) J x e f` holds
  iff `J` delivers the exact same set of causal heights to `e` and `f`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

section

variable {S E M : Type u} {D : System S} {H : Presentation D E}

/-- Analytical feed splice: keeps `I`'s inputs on events already seen at `x`, and switches to `J`
on events not yet seen at `x` (for analysis only; no switch signal enters update rules). -/
def switchAt (I J : Feed H) (x : S) : Feed H where
  input := fun d e => (H.seen x e ∧ I.input d e) ∨ (¬H.seen x e ∧ J.input d e)
  earlier := fun h => h.elim (fun hI => I.earlier hI.2) (fun hJ => J.earlier hJ.2)

/-- Events `e` and `f` are indistinguishable at `x` under `J` from the retained record of any
anonymous machine that ran under `I`. -/
def Blind (I J : Feed H) (x : S) (e f : E) : Prop :=
  ∀ (V : Type u) (up : (V → Prop) → V) (v : E → V), Signals I up v →
    heard J (record H v x) e = heard J (record H v x) f

variable {I J : Feed H} {x y z : S} {e f : E} {update : (M → Prop) → M} {v : E → M}

/-- Splicing two feeds that both include immediate covers still includes immediate covers. -/
theorem switch_covers (hi : IncludesCovers I) (hj : IncludesCovers J) (x : S) :
    IncludesCovers (switchAt I J x) := by
  intro d a himm
  by_cases hx : H.seen x a
  · exact Or.inl ⟨hx, hi d a himm⟩
  · exact Or.inr ⟨hx, hj d a himm⟩

/-- Switching inputs only on events not yet seen at `x` admits a signal assignment under the
spliced feed whose recorded past at `x` is identical to `v`'s. -/
theorem switch_past (hv : Signals I update v) (J : Feed H) (x : S) :
    ∃ w, Signals (switchAt I J x) update w ∧ record H v x = record H w x := by
  rcases signals_exist (switchAt I J x) update with ⟨w, hw⟩
  have hagree : ∀ a, H.seen x a → v a = w a :=
    signals_agree hv hw fun a hxa d =>
      ⟨fun hd => Or.inl ⟨hxa, hd⟩, fun h => h.elim (fun hI => hI.2) (fun hJ => False.elim (hJ.1 hxa))⟩
  refine ⟨w, hw, ?_⟩
  funext d m
  apply propext
  constructor
  · rintro ⟨hxd, rfl⟩
    exact ⟨hxd, (hagree d hxd).symm⟩
  · rintro ⟨hxd, rfl⟩
    exact ⟨hxd, hagree d hxd⟩

/-- For two events ready to occur in one step from `x`, every `I`-machine's retained record at `x`
makes `e` and `f` hear the same `J`-messages iff `e` and `f` have the same `J`-inbox of `I.view`. -/
theorem blind_iff (ae : AddsOne H e x y) (af : AddsOne H f x z) :
    Blind I J x e f ↔ inbox J I.view e = inbox J I.view f := by
  constructor
  · intro hblind
    have h := hblind Report.{u} collect I.view I.view_signals
    rw [heard_at J I.view ae, heard_at J I.view af] at h
    exact h
  · intro hinbox V up w hw
    rw [heard_at J w ae, heard_at J w af]
    exact input_transfer hw hinbox

/-- For every event already seen at `x`, the spliced feed's canonical view agrees with `I.view`. -/
theorem switch_seen (I J : Feed H) {d : E} (hd : H.seen x d) :
    (switchAt I J x).view d = I.view d :=
  signals_agree (switchAt I J x).view_signals I.view_signals
    (fun _ hxa _ =>
      ⟨fun h => h.elim (fun hI => hI.2) (fun hJ => False.elim (hJ.1 hxa)),
       fun hc => Or.inl ⟨hxa, hc⟩⟩)
    d hd

/-- At a fresh one-step event `e` from `x`, the spliced feed delivers the same canonical-view inbox
as `J` reading `I.view`. -/
theorem switch_inbox (I J : Feed H) (a : AddsOne H e x y) :
    inbox (switchAt I J x) (switchAt I J x).view e = inbox J I.view e := by
  funext s
  apply propext
  constructor
  · rintro ⟨d, hde, rfl⟩
    have hJ : J.input d e := hde.elim (fun hI => False.elim (a.2.1 hI.1)) (fun hJ => hJ.2)
    have hxd : H.seen x d := a.ready.2 d (J.earlier hJ)
    exact ⟨d, hJ, (switch_seen I J hxd).symm⟩
  · rintro ⟨d, hde, rfl⟩
    have hxd : H.seen x d := a.ready.2 d (J.earlier hde)
    exact ⟨d, Or.inr ⟨a.2.1, hde⟩, switch_seen I J hxd⟩

/-- Under any feed `K`, two events receive the same `K.view` inbox iff they have the same `K.view`. -/
theorem same_inbox_iff {K : Feed H} :
    inbox K K.view e = inbox K K.view f ↔ K.view e = K.view f := by
  constructor
  · intro hinbox
    rw [K.view_signals e, K.view_signals f, hinbox]
  · intro hview
    funext s
    apply propext
    constructor
    · rintro ⟨d, hde, rfl⟩
      rcases Feed.match_inputs hview hde with ⟨c, hcf, hcd⟩
      exact ⟨c, hcf, hcd⟩
    · rintro ⟨c, hcf, rfl⟩
      rcases Feed.match_inputs hview.symm hcf with ⟨d, hde, hdc⟩
      exact ⟨d, hde, hdc⟩

/-- Indistinguishability from the retained `I`-record at `x` under `J` coincides with equality of
views in the spliced feed `switchAt I J x`. -/
theorem blind_switch_iff (ae : AddsOne H e x y) (af : AddsOne H f x z) :
    Blind I J x e f ↔ (switchAt I J x).view e = (switchAt I J x).view f := by
  rw [blind_iff ae af, ← switch_inbox I J ae, ← switch_inbox I J af, same_inbox_iff]

/-- Events `e` and `f` receive direct inputs of the exact same set of causal heights under `I`. -/
def sameInputHeights (I : Feed H) (e f : E) : Prop :=
  ∀ n, (∃ d, I.input d e ∧ height H d = n) ↔ ∃ d, I.input d f ∧ height H d = n

/-- When past history was produced under `allEarlier H`, switching to `J` at `x` leaves `e` and `f`
indistinguishable from the retained record iff `J` feeds `e` and `f` the same set of input heights. -/
theorem blind_heights_iff (ae : AddsOne H e x y) (af : AddsOne H f x z) :
    Blind (allEarlier H) J x e f ↔ sameInputHeights J e f := by
  rw [blind_iff ae af]
  constructor
  · intro hinbox n
    constructor
    · rintro ⟨d, hde, rfl⟩
      have hmem : inbox J (allEarlier H).view f ((allEarlier H).view d) := by
        rw [← hinbox]
        exact ⟨d, hde, rfl⟩
      rcases hmem with ⟨c, hcf, hcd⟩
      exact ⟨c, hcf, (allEarlier_view_iff H c d).mp hcd⟩
    · rintro ⟨c, hcf, rfl⟩
      have hmem : inbox J (allEarlier H).view e ((allEarlier H).view c) := by
        rw [hinbox]
        exact ⟨c, hcf, rfl⟩
      rcases hmem with ⟨d, hde, hdc⟩
      exact ⟨d, hde, (allEarlier_view_iff H d c).mp hdc⟩
  · intro hheights
    funext s
    apply propext
    constructor
    · rintro ⟨d, hde, rfl⟩
      rcases (hheights (height H d)).mp ⟨d, hde, rfl⟩ with ⟨c, hcf, hcd⟩
      exact ⟨c, hcf, (allEarlier_view_iff H c d).mpr hcd⟩
    · rintro ⟨c, hcf, rfl⟩
      rcases (hheights (height H c)).mpr ⟨c, hcf, rfl⟩ with ⟨d, hde, hdc⟩
      exact ⟨d, hde, (allEarlier_view_iff H d c).mpr hdc⟩

end

end Intrinsic.Repair
