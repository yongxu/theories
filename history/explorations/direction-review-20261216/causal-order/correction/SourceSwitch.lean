import LiveMessages

/-!
# SourceSwitch: Pre-Occurrence Source Switching and Signal Preservation

- `ChangedOnly I J e` restricts a feed modification to the direct inputs of a single event `e`.
- `past_fixed` shows that modifying inputs of an event `e` not yet seen at `x` leaves the
  recorded signal history `record H v x` completely unchanged.
- `input_transfer` lifts equality of incoming canonical `I.view` sets across arbitrary feeds
  and events to equality of incoming message sets for any signal assignment `v` of `I`.
- `preserves_iff` characterizes when every signal assignment of `I` remains valid under `J`
  (without assuming `collect` is injective): iff `e` receives the same set of `I.view` reports.
- `replace_iff` specializes `preserves_iff` to replacing a single direct input `d` of `e` with `p`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

section

variable {S E M : Type u} {D : System S} {H : Presentation D E}

/-- Feeds `I` and `J` agree on the direct inputs of every event other than `e`. -/
def ChangedOnly (I J : Feed H) (e : E) : Prop :=
  ∀ f, f ≠ e → ∀ d, I.input d f ↔ J.input d f

/-- Every anonymous-feed signal assignment valid under `I` remains valid under `J`. -/
def Preserves (I J : Feed H) : Prop :=
  ∀ (V : Type u) (up : (V → Prop) → V) (v : E → V), Signals I up v → Signals J up v

variable {I J : Feed H} {e f : E} {x : S} {v w : E → M} {update : (M → Prop) → M}

/-- Equal incoming `I.view` sets under arbitrary feeds `J, K` induce equal incoming `v` sets
for any signal assignment `v` of `I`. -/
theorem input_transfer (hv : Signals I update v) {J K : Feed H}
    (h : inbox J I.view e = inbox K I.view f) : inbox J v e = inbox K v f := by
  funext m
  apply propext
  constructor
  · rintro ⟨d, hde, rfl⟩
    have hmem : inbox K I.view f (I.view d) := by
      rw [← h]
      exact ⟨d, hde, rfl⟩
    rcases hmem with ⟨c, hcf, hcd⟩
    exact ⟨c, hcf, hv.same hcd⟩
  · rintro ⟨c, hcf, rfl⟩
    have hmem : inbox J I.view e (I.view c) := by
      rw [h]
      exact ⟨c, hcf, rfl⟩
    rcases hmem with ⟨d, hde, hdc⟩
    exact ⟨d, hde, hv.same hdc⟩

/-- Changing only the direct inputs of an event `e` not yet seen at `x` preserves the recorded
past at `x`. -/
theorem past_fixed (ch : ChangedOnly I J e) (hx : ¬H.seen x e)
    (hv : Signals I update v) (hw : Signals J update w) :
    record H v x = record H w x := by
  have hagree : ∀ f, H.seen x f → v f = w f :=
    signals_agree hv hw fun f hxf => ch f fun hfe => hx (hfe ▸ hxf)
  funext d m
  apply propext
  constructor
  · rintro ⟨hxd, rfl⟩
    exact ⟨hxd, (hagree d hxd).symm⟩
  · rintro ⟨hxd, rfl⟩
    exact ⟨hxd, hagree d hxd⟩

/-- Under a single-event input change at `e`, all signal assignments of `I` survive under `J`
iff `e` receives the same set of `I.view` reports in `I` and `J`. -/
theorem preserves_iff (ch : ChangedOnly I J e) :
    Preserves I J ↔ inbox I I.view e = inbox J I.view e := by
  constructor
  · intro hpres
    let V : Type u := Report.{u} → Prop
    let up : (V → Prop) → V := fun U t => ∃ s, U s ∧ collect s = t
    let v : E → V := fun a => inbox I I.view a
    have hup : ∀ (K : Feed H) (a : E), up (inbox K v a) = inbox K I.view a := by
      intro K a
      funext t
      apply propext
      constructor
      · rintro ⟨_, ⟨d, hda, rfl⟩, rfl⟩
        exact ⟨d, hda, I.view_signals d⟩
      · rintro ⟨d, hda, rfl⟩
        exact ⟨v d, ⟨d, hda, rfl⟩, (I.view_signals d).symm⟩
    have hvI : Signals I up v := fun a => (hup I a).symm
    have hvJ : Signals J up v := hpres V up v hvI
    exact (hvJ e).trans (hup J e)
  · intro heq _ up v hv a
    by_cases ha : a = e
    · rw [ha]
      exact (hv e).trans (congrArg up (input_transfer hv heq))
    · rw [hv a]
      apply congrArg up
      funext m
      apply propext
      constructor
      · rintro ⟨d, hda, rfl⟩
        exact ⟨d, (ch a ha d).mp hda, rfl⟩
      · rintro ⟨d, hda, rfl⟩
        exact ⟨d, (ch a ha d).mpr hda, rfl⟩

/-- `J` is obtained from `I` by replacing direct input `d` of `e` with `p`, leaving all other
events' inputs unchanged. -/
def Replace (I J : Feed H) (e d p : E) : Prop :=
  ChangedOnly I J e ∧ I.input d e ∧ ∀ c, J.input c e ↔ (I.input c e ∧ c ≠ d) ∨ c = p

/-- Another direct input of `e` in `I` distinct from `d` already carries `I.view a`. -/
def Remaining (I : Feed H) (e d a : E) : Prop :=
  ∃ c, I.input c e ∧ c ≠ d ∧ I.view c = I.view a

/-- Replacing direct input `d` of `e` with `p` preserves every signal assignment of `I` iff
either `d` and `p` share the same `I.view`, or both `I.view d` and `I.view p` are already
supplied by remaining inputs of `e` distinct from `d`. -/
theorem replace_iff {d p : E} (h : Replace I J e d p) :
    Preserves I J ↔ I.view d = I.view p ∨ (Remaining I e d d ∧ Remaining I e d p) := by
  rcases h with ⟨ch, hde, hJ⟩
  rw [preserves_iff ch]
  constructor
  · intro heq
    by_cases hdp : I.view d = I.view p
    · exact Or.inl hdp
    · refine Or.inr ⟨?_, ?_⟩
      · have hmem : inbox J I.view e (I.view d) := by
          rw [← heq]
          exact ⟨d, hde, rfl⟩
        rcases hmem with ⟨c, hce, hcd⟩
        rcases (hJ c).mp hce with ⟨hIce, hne⟩ | rfl
        · exact ⟨c, hIce, hne, hcd⟩
        · exact False.elim (hdp hcd.symm)
      · have hmem : inbox I I.view e (I.view p) := by
          rw [heq]
          exact ⟨p, (hJ p).mpr (Or.inr rfl), rfl⟩
        rcases hmem with ⟨c, hce, hcp⟩
        exact ⟨c, hce, fun hcd => hdp (hcd ▸ hcp), hcp⟩
  · intro hr
    funext s
    apply propext
    constructor
    · rintro ⟨c, hce, rfl⟩
      by_cases hcd : c = d
      · rw [hcd]
        rcases hr with hdp | ⟨⟨a, hae, haned, had⟩, _⟩
        · exact ⟨p, (hJ p).mpr (Or.inr rfl), hdp.symm⟩
        · exact ⟨a, (hJ a).mpr (Or.inl ⟨hae, haned⟩), had⟩
      · exact ⟨c, (hJ c).mpr (Or.inl ⟨hce, hcd⟩), rfl⟩
    · rintro ⟨c, hce, rfl⟩
      rcases (hJ c).mp hce with ⟨hIce, _⟩ | rfl
      · exact ⟨c, hIce, rfl⟩
      · rcases hr with hdp | ⟨_, ⟨a, hae, _, hap⟩⟩
        · exact ⟨d, hde, hdp⟩
        · exact ⟨a, hae, hap⟩

end

end Intrinsic.Repair
