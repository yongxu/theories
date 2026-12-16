import Occurrences
import Identity
import ProcessLanguage

set_option autoImplicit false

/-!
Exact comparison between occurrence-indexed word/frontier criteria and full single-event
presentations (`Intrinsic.Occurrences.Comparison`):

1. `occurrenceNet proc s` restricts `ProcessOrder.causalNet proc s` to actually `Possible`
   occurrence events `Occ proc s`.
2. `prec_iff_necessary` proves that in any count-tracking `Presentation (bare proc s) (Occ proc s)`
   (without assuming `P.Full`), strict precedence coincides with `Necessary proc s`, via
   `Presentation.prec_iff_all`.
3. `full_occurrences_iff` proves that `(bare proc s)` admits a `Full` `Presentation` on
   `Occ proc s` whose state markings satisfy `Tracks` iff `(proc, s)` is `Faithful`,
   `Persistent`, and `MeetClosed`.
4. `faithful_imp_uniform`, `full_occurrences_iff_word_and_faithful`, and
   `full_occurrences_iff_spells_and_faithful` combine this with `ProcessLanguage` to show that
   `Faithful` implies `Uniform` and directly bridges `Spells`-representability to full
   state-and-step representability.
-/

namespace Intrinsic.Occurrences

open Intrinsic.System Dao.Core.Unfolding ProcessOrder ProcessLanguage
open Dao.Core.CausalPosetAndFeedback (CausalEventNet)

section Generic
variable {S A : Type} [DecidableEq A]

/-- Canonical causal event net of `(proc, s)` restricted to actually `Possible` occurrence
events. -/
def occurrenceNet (proc : Process S A) (s : S) : CausalEventNet (Occ proc s) where
  prec e f := (causalNet proc s).prec e.val f.val
  precIrrefl e := (causalNet proc s).precIrrefl e.val
  precTrans hab hbc := (causalNet proc s).precTrans hab hbc

/-- Every `CausalPrec`-predecessor of a `Possible` occurrence event is itself `Possible`. -/
theorem possible_of_causalPrec {proc : Process S A} {s : S} {e f : A × Nat}
    (hPoss : Possible proc s f) (hPrec : CausalPrec proc s e f) :
    Possible proc s e := by
  rcases hPoss with ⟨w, t, hw, hcnt, hen⟩
  exact possible_of_lt hw (causalPrec_imp_necessary hPrec w t hw hcnt hen)

/-- Canonical full count-tracking occurrence presentation constructed from `Faithful`,
`Persistent`, and `MeetClosed` via `full_of_ready`. -/
theorem exists_canonical_full_occurrences {proc : Process S A} {s : S}
    (hF : Faithful proc s) (hP : Persistent proc s) (hM : MeetClosed proc s) :
    ∃ P : Presentation (bare proc s) (Occ proc s),
      P.net = occurrenceNet proc s ∧ P.Full ∧ Tracks P.seen := by
  obtain ⟨M, hTr, hExt⟩ := (faithful_iff_tracks proc s).mp hF
  have hFr : Frontier proc s (causalNet proc s).prec := causalNet_frontier hP hM
  have hAvail : ∀ x e, (bare proc s).Next M x e ↔ Ready (occurrenceNet proc s) (M x) e := by
    intro x e
    obtain ⟨w, hw⟩ := point_trace x
    have hx : point hw = x := Subtype.ext rfl
    rw [← hx, hTr.next_iff hw e, hFr e.val w x.val hw]
    constructor
    · rintro ⟨_, hnlt, hall⟩
      refine ⟨fun hMx => hnlt ((hTr hw e).mp hMx), fun g hge => ?_⟩
      exact (hTr hw g).mpr (hall g.val hge)
    · rintro ⟨hnMx, hall⟩
      refine ⟨e.property, fun hlt => hnMx ((hTr hw e).mpr hlt), fun g hge => ?_⟩
      let g' : Occ proc s := ⟨g, possible_of_causalPrec e.property hge⟩
      exact (hTr hw g').mp (hall g' hge)
  obtain ⟨P, hNet, hSeen, hFull⟩ := full_of_ready (occurrenceNet proc s) M
    (base proc s).active_rooted hTr.empty hExt hTr.visible hTr.grow hAvail
  exact ⟨P, hNet, hFull, by rw [hSeen]; exact hTr⟩

/-- In any count-tracking occurrence presentation of `(bare proc s)` (even without `P.Full`),
strict precedence coincides with `Necessary proc s`. -/
theorem prec_iff_necessary {proc : Process S A} {s : S}
    {P : Presentation (bare proc s) (Occ proc s)} (hTr : Tracks P.seen)
    (e f : Occ proc s) :
    P.net.prec e f ↔ Necessary proc s e.val f.val := by
  constructor
  · intro hPrec _ _ hw hcnt hen
    obtain ⟨hne, hdown⟩ := (P.prec_iff_all e f).mp hPrec
    obtain ⟨y, hstep, hnxf, hyf⟩ := (hTr.next_iff hw f).mpr ⟨hcnt, hen⟩
    obtain ⟨g, _, hgy⟩ := (P.step_iff (point hw) y).mp hstep
    have hfg : f = g := ((hgy f).mp hyf).resolve_left hnxf
    have hxe : P.seen (point hw) e := ((hgy e).mp (hdown y hyf)).resolve_right (hfg ▸ hne)
    exact (hTr hw e).mp hxe
  · intro hNec
    refine (P.prec_iff_all e f).mpr ⟨?_, ?_⟩
    · intro hEq
      subst hEq
      rcases e.property with ⟨w, t, hw, hcnt, hen⟩
      exact Nat.lt_irrefl _ (hcnt ▸ hNec w t hw hcnt hen)
    · intro x hxf
      obtain ⟨w, hw⟩ := point_trace x
      have hx : point hw = x := Subtype.ext rfl
      have hltf : f.val.2 < w.count f.val.1 := (hTr hw f).mp (hx.symm ▸ hxf)
      obtain ⟨u, r, hu, hcntu, henu, hle⟩ := prefix_before_event hw hltf
      have hlte : e.val.2 < w.count e.val.1 :=
        Nat.lt_of_lt_of_le (hNec u r hu hcntu henu) (hle e.val.1)
      exact hx ▸ (hTr hw e).mpr hlte

private theorem frontier_of_full {proc : Process S A} {s : S}
    {P : Presentation (bare proc s) (Occ proc s)} (hFull : P.Full) (hTr : Tracks P.seen) :
    Frontier proc s (CausalPrec proc s) := by
  intro f w t hw
  constructor
  · rintro ⟨hcnt, hen⟩
    exact ⟨⟨w, t, hw, hcnt, hen⟩, hcnt ▸ Nat.lt_irrefl _,
      fun e hPrec => causalPrec_imp_necessary hPrec w t hw hcnt hen⟩
  · rintro ⟨hPoss, hnlt, hall⟩
    let f' : Occ proc s := ⟨f, hPoss⟩
    have hReady : Ready P.net (P.seen (point hw)) f' := by
      refine ⟨fun hSeen => hnlt ((hTr hw f').mp hSeen), fun e hPrec => ?_⟩
      have hNec : Necessary proc s e.val f :=
        (prec_iff_necessary hTr e f').mp hPrec
      have hCP : CausalPrec proc s e.val f :=
        (causalPrec_iff_necessary_of_possible hPoss).mpr hNec
      exact (hTr hw e).mpr (hall e.val hCP)
    have hNext : (bare proc s).Next P.seen (point hw) f' :=
      (P.full_iff_ready.mp hFull (point hw) f').mpr hReady
    exact (hTr.next_iff hw f').mp hNext

/-- A process admits a full single-event presentation on `Occ proc s` tracking action counts
across all actual reachable traces iff it is `Faithful`, `Persistent`, and `MeetClosed`. -/
theorem full_occurrences_iff (proc : Process S A) (s : S) :
    (∃ P : Presentation (bare proc s) (Occ proc s), P.Full ∧ Tracks P.seen) ↔
      (Faithful proc s ∧ Persistent proc s ∧ MeetClosed proc s) := by
  constructor
  · rintro ⟨P, hFull, hTr⟩
    have hFr : Frontier proc s (CausalPrec proc s) := frontier_of_full hFull hTr
    exact ⟨(faithful_iff_tracks proc s).mpr ⟨P.seen, hTr, P.ext⟩,
      frontier_imp_persistent hFr, frontier_imp_meetClosed hFr⟩
  · rintro ⟨hF, hP, hM⟩
    obtain ⟨P, _, hFull, hTr⟩ := exists_canonical_full_occurrences hF hP hM
    exact ⟨P, hFull, hTr⟩

/-- Count-faithfulness already forces same-word next-step uniformity. -/
theorem faithful_imp_uniform {proc : Process S A} {s : S} (hF : Faithful proc s) :
    Uniform proc s := by
  intro _ t u _ ht hu
  have htu : t = u := (hF ht hu).mpr (fun _ => rfl)
  rw [htu]

/-- Combining `full_occurrences_iff` with `ProcessLanguage.persistent_iff_wordPersistent_and_uniform`:
full state-and-step occurrence representability replaces `Uniform` by `Faithful`. -/
theorem full_occurrences_iff_word_and_faithful (proc : Process S A) (s : S) :
    (∃ P : Presentation (bare proc s) (Occ proc s), P.Full ∧ Tracks P.seen) ↔
      (WordPersistent proc s ∧ MeetClosed proc s ∧ Faithful proc s) := by
  rw [full_occurrences_iff, persistent_iff_wordPersistent_and_uniform]
  exact ⟨fun ⟨hF, ⟨hWP, _⟩, hM⟩ => ⟨hWP, hM, hF⟩,
    fun ⟨hWP, hM, hF⟩ => ⟨hF, ⟨hWP, faithful_imp_uniform hF⟩, hM⟩⟩

/-- Full state-and-step occurrence representability is equivalent to word-language
representability (`Spells`) strengthened by count-faithfulness (`Faithful`). -/
theorem full_occurrences_iff_spells_and_faithful (proc : Process S A) (s : S) :
    (∃ P : Presentation (bare proc s) (Occ proc s), P.Full ∧ Tracks P.seen) ↔
      (∃ net : CausalEventNet (A × Nat),
        LocalOrder net.prec ∧ ∀ w : List A, Feasible proc s w ↔ Spells proc s net.prec w) ∧
        Faithful proc s := by
  rw [full_occurrences_iff_word_and_faithful, exists_localOrder_spells_net_iff]
  exact ⟨fun ⟨hWP, hM, hF⟩ => ⟨⟨hWP, hM⟩, hF⟩, fun ⟨⟨hWP, hM⟩, hF⟩ => ⟨hWP, hM, hF⟩⟩

end Generic

end Intrinsic.Occurrences
