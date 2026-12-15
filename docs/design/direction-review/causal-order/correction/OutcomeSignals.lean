import ReopenAccess

/-!
# OutcomeSignals: Anonymous Local-Feedback Controller for Reserve Reopening

Connects the physical reserve conditions (`Reserve`) to an anonymous local-feedback controller
(`Joint`) using any physical signal assignment `v : E → M` and stored signals visible along `C`,
without extra timestamps, stage markers, or goal labels:
- `Legible H C v a b q s r` records separation of the signals of `a`, `b`, and `r`, visibility
  of evidence events `q` and `s` at available `a`, `b`, and `r`, and visibility of prior choice
  events `a` and `b` at available `r`; `Reports I C a b q s r` specializes `Legible` to `I.view`.
- `address` and `runOn` expose the explicit anonymous local decoding rule and gate construction
  over arbitrary signal values `M`.
- `Reserve.by_values` constructs the explicit anonymous decision rule over `(v, up)` and proves
  `Joint I C (EitherAct a b) (fun d => d = r) (wanted a b (disputed H q s)) (access H k)`.
- `Reserve.controller` specializes `Reserve.by_values` to canonical feed views `I.view`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S}

/-- Signal visibility and separation conditions sufficient for anonymous local control of
choice `{a, b}` and reserve reopening `r` under disputed evidence `(q, s)`. -/
structure Legible (H : Presentation D E) (C : E → E → Prop) (v : E → M) (a b q s r : E) : Prop where
  ab : v a ≠ v b
  ar : v a ≠ v r
  br : v b ≠ v r
  evidence : ∀ x d, (EitherAct a b d ∨ d = r) → Available H d x → ∀ e, (e = q ∨ e = s) →
    (notice C (record H v x) d (v e) ↔ H.seen x e)
  acts : ∀ x, Available H r x → ∀ e, EitherAct a b e →
    (notice C (record H v x) r (v e) ↔ H.seen x e)

/-- Specialization of `Legible` to canonical anonymous feed views `I.view`. -/
abbrev Reports {H : Presentation D E} (I : Feed H) (C : E → E → Prop) (a b q s r : E) : Prop :=
  Legible H C I.view a b q s r

/-- Explicit anonymous local decision rule reading only own signal `own` and visible signal set `n`. -/
def address (A B Q Sg R own : M) (n : M → Prop) : Prop :=
  (own = A ∧ ¬(n Q ∧ ¬n Sg)) ∨ (own = B ∧ (n Q ∧ ¬n Sg)) ∨
  (own = R ∧ ((n A ∧ (n Q ∧ ¬n Sg)) ∨ (n B ∧ ¬(n Q ∧ ¬n Sg))))

/-- Gate admitting all events outside `{a, b, r}` and applying `read` to `{a, b, r}`. -/
def runOn (H : Presentation D E) (C : E → E → Prop) (a b r : E) (v : E → M)
    (read : M → (M → Prop) → Prop) (x : S) (e : E) : Prop :=
  ¬(EitherAct a b e ∨ e = r) ∨ read (v e) (notice C (record H v x) e)

/-- Local alarm readout from the currently visible signal set `n`. -/
private def signalAlarm (v : E → M) (q s : E) (n : M → Prop) : Prop :=
  n (v q) ∧ ¬n (v s)

/-- Explicit anonymous local decision rule specialized to the signals of `a, b, q, s, r`. -/
private abbrev signalRule (v : E → M) (a b q s r : E) : M → (M → Prop) → Prop :=
  address (v a) (v b) (v q) (v s) (v r)

/-- Gate admitting all events outside `{a, b, r}` and applying `signalRule` to `{a, b, r}`. -/
private abbrev signalGate (H : Presentation D E) (C : E → E → Prop) (v : E → M)
    (a b q s r : E) : S → E → Prop :=
  runOn H C a b r v (signalRule v a b q s r)

variable {H : Presentation D E} {I : Feed H} {C : E → E → Prop} {a b q s r k : E}

/-- At any available `a`, `b`, or `r`, the local signal alarm coincides with `disputed H q s`. -/
private theorem signalAlarm_iff {v : E → M} (reports : Legible H C v a b q s r) {x : S} {d : E}
    (hd : EitherAct a b d ∨ d = r) (hav : Available H d x) :
    signalAlarm v q s (notice C (record H v x) d) ↔ disputed H q s x := by
  have hq := reports.evidence x d hd hav q (Or.inl rfl)
  have hs := reports.evidence x d hd hav s (Or.inr rfl)
  exact ⟨fun h => ⟨hq.mp h.1, fun hxs => h.2 (hs.mpr hxs)⟩,
         fun h => ⟨hq.mpr h.1, fun hns => h.2 (hs.mp hns)⟩⟩

/-- While `r` is available, `r` is unseen so `access H k` cannot hold; failure of `Settled`
therefore reduces to having taken `a` under `disputed` or `b` under `¬disputed`. -/
theorem Reserve.not_settled_iff (h : Reserve H a b q s r k) {x : S} (hav : Available H r x) :
    ¬Settled H (EitherAct a b) (wanted a b (disputed H q s)) (access H k) x ↔
      (H.seen x a ∧ disputed H q s x) ∨ (H.seen x b ∧ ¬disputed H q s x) := by
  rcases hav with ⟨_, _, hnxr, _⟩
  have hnoAccess : ∀ e, ¬access H k x e := fun e hacc => hnxr (h.requires hacc)
  constructor
  · intro hns
    refine Classical.byContradiction fun hnone => hns fun d hd hxd => ?_
    rcases hd with rfl | rfl
    · exact Or.inl (Or.inl ⟨rfl, fun hdisp => hnone (Or.inl ⟨hxd, hdisp⟩)⟩)
    · exact Or.inl (Or.inr ⟨rfl, Classical.byContradiction fun hndisp =>
        hnone (Or.inr ⟨hxd, hndisp⟩)⟩)
  · rintro (⟨hxa, hdisp⟩ | ⟨hxb, hndisp⟩) hset
    · rcases hset a (Or.inl rfl) hxa with (⟨_, hndisp⟩ | ⟨hab, _⟩) | hacc
      · exact hndisp hdisp
      · exact h.distinct hab
      · exact hnoAccess a hacc
    · rcases hset b (Or.inr rfl) hxb with (⟨hba, _⟩ | ⟨_, hdisp⟩) | hacc
      · exact h.distinct hba.symm
      · exact hndisp hdisp
      · exact hnoAccess b hacc

/-- At any offered action in `{a, b}`, `signalGate` admits it iff it is wanted under `disputed`. -/
private theorem signalGate_choice {v : E → M} (h : Reserve H a b q s r k)
    (reports : Legible H C v a b q s r) (x : S) (e : E) (o : Offer H (EitherAct a b) x e) :
    signalGate H C v a b q s r x e ↔ wanted a b (disputed H q s) x e := by
  rcases o with ⟨he, hav⟩
  have halarm := signalAlarm_iff reports (Or.inl he) hav
  rcases he with rfl | rfl
  · constructor
    · rintro (hfree | hrule)
      · exact False.elim (hfree (Or.inl (Or.inl rfl)))
      · rcases hrule with ⟨_, hna⟩ | ⟨hab, _⟩ | ⟨har, _⟩
        · exact Or.inl ⟨rfl, fun hdisp => hna (halarm.mpr hdisp)⟩
        · exact False.elim (reports.ab hab)
        · exact False.elim (reports.ar har)
    · rintro (⟨_, hndisp⟩ | ⟨hab, _⟩)
      · exact Or.inr (Or.inl ⟨rfl, fun ha => hndisp (halarm.mp ha)⟩)
      · exact False.elim (h.distinct hab)
  · constructor
    · rintro (hfree | hrule)
      · exact False.elim (hfree (Or.inl (Or.inr rfl)))
      · rcases hrule with ⟨hba, _⟩ | ⟨_, ha⟩ | ⟨hbr, _⟩
        · exact False.elim (reports.ab hba.symm)
        · exact Or.inr ⟨rfl, halarm.mp ha⟩
        · exact False.elim (reports.br hbr)
    · rintro (⟨hba, _⟩ | ⟨_, hdisp⟩)
      · exact False.elim (h.distinct hba.symm)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, halarm.mpr hdisp⟩))

/-- Whenever `r` is available, `signalGate` admits `r` iff the state is not yet `Settled`. -/
private theorem signalGate_service {v : E → M} (h : Reserve H a b q s r k)
    (reports : Legible H C v a b q s r) (x : S) (hav : Available H r x) :
    signalGate H C v a b q s r x r ↔
      ¬Settled H (EitherAct a b) (wanted a b (disputed H q s)) (access H k) x := by
  rw [Reserve.not_settled_iff h hav]
  have halarm := signalAlarm_iff reports (Or.inr rfl) hav
  have ha := reports.acts x hav a (Or.inl rfl)
  have hb := reports.acts x hav b (Or.inr rfl)
  constructor
  · rintro (hfree | hrule)
    · exact False.elim (hfree (Or.inr rfl))
    · rcases hrule with ⟨hra, _⟩ | ⟨hrb, _⟩ | ⟨_, hbody⟩
      · exact False.elim (reports.ar hra.symm)
      · exact False.elim (reports.br hrb.symm)
      · rcases hbody with ⟨hna, hal⟩ | ⟨hnb, hnal⟩
        · exact Or.inl ⟨ha.mp hna, halarm.mp hal⟩
        · exact Or.inr ⟨hb.mp hnb, fun hdisp => hnal (halarm.mpr hdisp)⟩
  · rintro (⟨hxa, hdisp⟩ | ⟨hxb, hndisp⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨ha.mpr hxa, halarm.mpr hdisp⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨hb.mpr hxb, fun hal => hndisp (halarm.mp hal)⟩⟩))

/-- Under `Reserve`, `Signals I up v`, and `Legible H C v`, the explicit anonymous local-feedback
controller `runOn H C a b r v (address (v a) (v b) (v q) (v s) (v r))` jointly realizes
`aftercare` for `{a, b}` and reserve reopening `r`. -/
theorem Reserve.by_values {v : E → M} {up : (M → Prop) → M} (h : Reserve H a b q s r k)
    (hv : Signals I up v) (reports : Legible H C v a b q s r) :
    Joint I C (EitherAct a b) (fun d => d = r) (wanted a b (disputed H q s)) (access H k)
      (runOn H C a b r v (address (v a) (v b) (v q) (v s) (v r))) :=
  ⟨⟨M, up, address (v a) (v b) (v q) (v s) (v r), v, hv, fun _ _ => Iff.rfl⟩,
    h.reacts (signalGate_choice h reports) (signalGate_service h reports)⟩

/-- Under `Reserve` and `Reports`, there exists an anonymous local-feedback controller jointly
realizing `aftercare` for `{a, b}` and reserve reopening `r`. -/
theorem Reserve.controller (h : Reserve H a b q s r k) (reports : Reports I C a b q s r) :
    ∃ gate, Joint I C (EitherAct a b) (fun d => d = r)
      (wanted a b (disputed H q s)) (access H k) gate :=
  ⟨_, h.by_values I.view_signals reports⟩

end Intrinsic.Repair
