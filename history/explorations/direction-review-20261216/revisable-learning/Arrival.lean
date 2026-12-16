import Delivery
import Receipt

set_option autoImplicit false

/-!
# Connecting Five-Place Propagation to Two-Lake Delivery (`Arrival`)

Step 4 link between two-lake delivery (`Delivery`) and five-place moving-contact propagation
(`Receipt` / `MovingContact`) over `Dao.Core.Handoff`. `State` holds only the `t = 1` release
word `u`, current `field`, and probe word `w` (no hidden side flag). `prepRange` holds exactly
the two valid `t = 1` preparations (`some .left` / `some .right`, `w = []`).
**Explicit coupling assumption (`stock`)**: `stock st d := received (lawAt 1) st.u (destPlace d)` —
each `t = 1` terminal delivery supplies one breeder and leaves one detectable mark in `field`;
probing consumes only the mark in `field` and preserves `u`. Both `timelyChannel read` (`t = 2`)
and `delayedChannel read` (`t = 2` idle, `t = 3` probe) use `TickStep` directly and report `read t.w`.
-/

namespace Arrival

open Dao.Core Dao.Core.Unfolding Delivery
open Redistribution Redistribution.FivePlaces Redistribution.MovingContact

/-! ## 1. State, Coupling Assumption, and Initial `t = 1` Range -/

def destPlace : Dest → Place | .a => .a | .b => .b
theorem destPlace_mem (d : Dest) : destPlace d = .a ∨ destPlace d = .b := by cases d <;> simp [destPlace]

/-- Physical state carrying the `t = 1` release word `u`, current `field`, and probe word `w`. -/
structure State where
  u : List Place
  field : Field Place
  w : List Place

/-- Explicit coupling assumption: recipient lake `d` starts with the `t = 1` deliveries received
at `destPlace d` along `st.u`; probing acts on the mark in `field` and preserves `u`. -/
def stock (st : State) (d : Dest) : Nat := received (lawAt 1) st.u (destPlace d)

/-- Valid `t = 1` preparations from `start` under equal inputs `left` or `right` (`w = []`). -/
def IsPrep (st : State) : Prop :=
  ∃ side : Place, (side = .left ∨ side = .right) ∧
    TickStep fiveRoster fiveMotion 1 start (some side) st.u st.field ∧ st.w = []

abbrev prepField (side : Place) : Field Place := fire fiveLaw (addOne start side) side
def prepState (side : Place) : State := ⟨[side], prepField side, []⟩

theorem prepState_mem {side x y : Place} (hs : SidePrep side x y) : IsPrep (prepState side) :=
  ⟨side, by rcases hs with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp,
    (prep_tick_one_iff hs).mpr ⟨rfl, rfl⟩, rfl⟩

/-- Initial `Handoff.Range` containing exactly the two valid `t = 1` preparations. -/
def prepRange : Handoff.Range State where
  mem := IsPrep
  witness := ⟨prepState .left, prepState_mem (Or.inl ⟨rfl, rfl, rfl⟩)⟩

private theorem sidePrep_of_lr {side : Place} (h : side = .left ∨ side = .right) :
    ∃ x y, SidePrep side x y := by
  rcases h with rfl | rfl
  · exact ⟨.a, .b, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨.b, .a, Or.inr ⟨rfl, rfl, rfl⟩⟩

private theorem isPrep_eq {st : State} (h : IsPrep st) :
    ∃ side x y, SidePrep side x y ∧ st = prepState side := by
  rcases h with ⟨side, hlr, hp, hw⟩
  obtain ⟨x, y, hside⟩ := sidePrep_of_lr hlr
  obtain ⟨hu, hf⟩ := (prep_tick_one_iff hside).mp hp
  exact ⟨side, x, y, hside, by cases st; simp_all [prepState]⟩

/-- Any state preserving a valid `t = 1` release word `u` has recipient stocks capped at `1`. -/
theorem stock_capped_of_tickOne {side x y : Place} (hs : SidePrep side x y)
    {u : List Place} {s : Field Place}
    (hp : TickStep fiveRoster fiveMotion 1 start (some side) u s)
    {t : State} (hu : t.u = u) : Capped (stock t) := by
  intro d
  have hsq := (prep_stock_eq_received hs (destPlace_mem d) hp).1
  have hlt := rest_lt (lawAt 1) hp.2 (destPlace d)
  rw [lawAt_threshold] at hlt; unfold stock; rw [hu]; omega

theorem win_of_u_left {t : State} (hu : t.u = [.left]) : Win (stock t) .a ∧ ¬ Win (stock t) .b := by
  have h : stock t .a = 1 ∧ stock t .b = 0 := by unfold stock; rw [hu, lawAt_one_eq_fiveLaw]; exact ⟨rfl, rfl⟩
  have hc : Capped (stock t) := fun d => by cases d <;> omega
  exact ⟨(winIff hc .a).mpr h.1, fun hw => by have := (winIff hc .b).mp hw; omega⟩

theorem win_of_u_right {t : State} (hu : t.u = [.right]) : Win (stock t) .b ∧ ¬ Win (stock t) .a := by
  have h : stock t .a = 0 ∧ stock t .b = 1 := by unfold stock; rw [hu, lawAt_one_eq_fiveLaw]; exact ⟨rfl, rfl⟩
  have hc : Capped (stock t) := fun d => by cases d <;> omega
  exact ⟨(winIff hc .b).mpr h.2, fun hw => by have := (winIff hc .a).mp hw; omega⟩

/-! ## 2. Timely (`t = 2`) and Delayed (`t = 3`) Probe Channels -/

def timelyState (side x : Place) : State := ⟨[side], afterProbe (prepField side) x, [.centre, x]⟩
def delayedState (side : Place) : State :=
  ⟨[side], fire (lawAt 3) (addOne (prepField side) .centre) .centre, [.centre]⟩

section Channels
variable {O : Type} (read : List Place → O)

/-- Timely `t = 2` probe channel: preserves `u`, settles `some .centre` at `t = 2`, reports `read t.w`. -/
def timelyChannel : Handoff.Channel State Unit Unit O where
  move _ := ⟨fun s _ t =>
    t.u = s.u ∧ TickStep fiveRoster fiveMotion 2 s.field (some .centre) t.w t.field⟩
  report _ _ _ t := read t.w

/-- Delayed `t = 3` probe channel: preserves `u`, idles (`none`) at `t = 2`, settles `some .centre`
at `t = 3`, and reports `read t.w`. -/
def delayedChannel : Handoff.Channel State Unit Unit O where
  move _ := ⟨fun s _ t =>
    t.u = s.u ∧ ∃ w₂ s₂,
      TickStep fiveRoster fiveMotion 2 s.field none w₂ s₂ ∧
      TickStep fiveRoster fiveMotion 3 s₂ (some .centre) t.w t.field⟩
  report _ _ _ t := read t.w

/-! ## 3. Timely Probe (`t = 2`): `Common`, `Win ↔ mem`, `policy_iff`, `exists_policy_iff` -/

theorem timely_common : Handoff.Common (timelyChannel read) prepRange () () := by
  intro s hs; obtain ⟨side, x, _, hside, rfl⟩ := isPrep_eq hs
  exact ⟨timelyState side x, rfl, (armed_toRest_at_two (prep_tick_one_armed hside)).mpr ⟨rfl, rfl⟩⟩

theorem timely_after_witness {side x y : Place} (hs : SidePrep side x y) :
    Handoff.after (timelyChannel read) prepRange () () (read [.centre, x]) (timelyState side x) :=
  ⟨prepState side, prepState_mem hs,
    ⟨rfl, (armed_toRest_at_two (prep_tick_one_armed hs)).mpr ⟨rfl, rfl⟩⟩, rfl⟩

theorem timely_after_iff {o : O} {t : State} :
    Handoff.after (timelyChannel read) prepRange () () o t ↔
      (o = read [.centre, .a] ∧ t = timelyState .left .a) ∨
      (o = read [.centre, .b] ∧ t = timelyState .right .b) := by
  constructor
  · rintro ⟨s, hs, ⟨hu, hw⟩, ho⟩
    obtain ⟨side, x, _, hside, rfl⟩ := isPrep_eq hs
    obtain ⟨htw, htfield⟩ := (armed_toRest_at_two (prep_tick_one_armed hside)).mp hw
    have ht : t = timelyState side x := by cases t; simp_all [timelyState, prepState]
    subst ht; subst ho
    rcases hside with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact timely_after_witness read (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact timely_after_witness read (Or.inr ⟨rfl, rfl, rfl⟩)

/-- Core `t = 2` bridge consuming `Delivery.winIff` and `Receipt.receipt_iff`. -/
theorem timely_win_iff_mem {o : O} {t : State}
    (ht : Handoff.after (timelyChannel read) prepRange () () o t) (d : Dest) :
    Win (stock t) d ↔ destPlace d ∈ t.w := by
  rcases ht with ⟨s, ⟨side, hlr, hp, _⟩, ⟨hu, hw⟩, _⟩
  obtain ⟨_, _, hside⟩ := sidePrep_of_lr hlr
  have hcap : Capped (stock t) := stock_capped_of_tickOne hside hp hu
  have hrec : destPlace d ∈ t.w ↔ stock t d = 1 := by
    unfold stock; rw [hu]; exact receipt_iff hside (destPlace_mem d) hp hw
  exact (winIff hcap d).trans hrec.symm

/-- Reusable fixed-policy criterion for `timelyChannel read` under any report map `read`. -/
theorem policy_iff (f : O → Dest) :
    PolicyWins (timelyChannel read) prepRange stock f ↔
      f (read [.centre, .a]) = .a ∧ f (read [.centre, .b]) = .b := by
  constructor
  · intro hf
    have ha := timely_after_witness read (Or.inl ⟨rfl, rfl, rfl⟩)
    have hb := timely_after_witness read (Or.inr ⟨rfl, rfl, rfl⟩)
    have hma := (timely_win_iff_mem read ha _).mp (hf _ _ ha)
    have hmb := (timely_win_iff_mem read hb _).mp (hf _ _ hb)
    refine ⟨?_, ?_⟩
    · cases h : f (read [.centre, .a])
      · rfl
      · rw [h] at hma; simp [timelyState, destPlace] at hma
    · cases h : f (read [.centre, .b])
      · rw [h] at hmb; simp [timelyState, destPlace] at hmb
      · rfl
  · rintro ⟨hfa, hfb⟩ o t ht
    apply (timely_win_iff_mem read ht (f o)).mpr
    rcases (timely_after_iff read).mp ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hfa]; simp [timelyState, destPlace]
    · rw [hfb]; simp [timelyState, destPlace]

/-- Reusable policy-existence criterion: a winning report-only policy exists iff `read`
distinguishes the two actual probe words `[.centre, .a]` and `[.centre, .b]`. -/
theorem exists_policy_iff :
    (∃ f : O → Dest, PolicyWins (timelyChannel read) prepRange stock f) ↔
      read [.centre, .a] ≠ read [.centre, .b] := by
  constructor
  · rintro ⟨f, hf⟩ heq
    obtain ⟨ha, hb⟩ := (policy_iff read f).mp hf
    rw [heq] at ha; exact Dest.noConfusion (ha.symm.trans hb)
  · intro hne
    open Classical in
    exact ⟨fun o => if o = read [.centre, .a] then .a else .b,
      (policy_iff read _).mpr ⟨if_pos rfl, if_neg hne.symm⟩⟩

/-! ## 4. Delayed Probe (`t = 3`): Collapsed Word, Both Sides Winnable, No Policy -/

private theorem delayed_step {side x y : Place} (hs : SidePrep side x y) :
    ((delayedChannel read).move ()).step (prepState side) () (delayedState side) :=
  let harm := prep_tick_one_armed hs
  ⟨rfl, [], prepField side,
    (toRest_of_rest_iff ((rest_lawAt_iff 2 _).mpr harm.rest)).mpr ⟨rfl, rfl⟩,
    (armed_toRest_ge_three (by omega) harm).mpr ⟨rfl, rfl⟩⟩

theorem delayed_common : Handoff.Common (delayedChannel read) prepRange () () := by
  intro s hs; obtain ⟨side, _, _, hside, rfl⟩ := isPrep_eq hs
  exact ⟨delayedState side, delayed_step read hside⟩

theorem delayed_after_witness {side x y : Place} (hs : SidePrep side x y) :
    Handoff.after (delayedChannel read) prepRange () () (read [.centre]) (delayedState side) :=
  ⟨prepState side, prepState_mem hs, delayed_step read hs, rfl⟩

theorem delayed_after_iff {o : O} {t : State} :
    Handoff.after (delayedChannel read) prepRange () () o t ↔
      o = read [.centre] ∧ (t = delayedState .left ∨ t = delayedState .right) := by
  constructor
  · rintro ⟨s, hs, ⟨hu, w₂, s₂, h2, h3⟩, ho⟩
    obtain ⟨side, _, _, hside, rfl⟩ := isPrep_eq hs
    have harm := prep_tick_one_armed hside
    obtain ⟨_, rfl⟩ := (toRest_of_rest_iff ((rest_lawAt_iff 2 _).mpr harm.rest)).mp h2
    obtain ⟨htw, htfield⟩ := (armed_toRest_ge_three (by omega) harm).mp h3
    have ht : t = delayedState side := by cases t; simp_all [delayedState, prepState]
    subst ht; subst ho
    rcases hside with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact delayed_after_witness read (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact delayed_after_witness read (Or.inr ⟨rfl, rfl, rfl⟩)

theorem delayed_after_word {o : O} {t : State}
    (ht : Handoff.after (delayedChannel read) prepRange () () o t) :
    t.w = [.centre] ∧ o = read [.centre] := by
  rcases (delayed_after_iff read).mp ht with ⟨rfl, rfl | rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem delayed_each_side_winnable :
    (∀ o t, Handoff.after (delayedChannel read) prepRange () () o t → ∃ d : Dest, Win (stock t) d) ∧
    (Handoff.after (delayedChannel read) prepRange () () (read [.centre]) (delayedState .left) ∧
      Win (stock (delayedState .left)) .a ∧ ¬ Win (stock (delayedState .left)) .b) ∧
    (Handoff.after (delayedChannel read) prepRange () () (read [.centre]) (delayedState .right) ∧
      Win (stock (delayedState .right)) .b ∧ ¬ Win (stock (delayedState .right)) .a) := by
  have hL := win_of_u_left (t := delayedState .left) rfl
  have hR := win_of_u_right (t := delayedState .right) rfl
  refine ⟨fun _ _ ht => ?_, ⟨delayed_after_witness read (Or.inl ⟨rfl, rfl, rfl⟩), hL⟩,
    ⟨delayed_after_witness read (Or.inr ⟨rfl, rfl, rfl⟩), hR⟩⟩
  rcases (delayed_after_iff read).mp ht with ⟨_, rfl | rfl⟩
  · exact ⟨.a, hL.1⟩
  · exact ⟨.b, hR.1⟩

theorem delayed_no_policy :
    ¬ ∃ f : O → Dest, PolicyWins (delayedChannel read) prepRange stock f := by
  rintro ⟨f, hf⟩
  have hL := hf _ _ (delayed_after_witness read (Or.inl ⟨rfl, rfl, rfl⟩))
  have hR := hf _ _ (delayed_after_witness read (Or.inr ⟨rfl, rfl, rfl⟩))
  cases h : f (read [.centre]) with
  | a => exact (win_of_u_right (t := delayedState .right) rfl).2 (h ▸ hR)
  | b => exact (win_of_u_left (t := delayedState .left) rfl).2 (h ▸ hL)

end Channels

theorem timely_policy_id :
    PolicyWins (timelyChannel id) prepRange stock (fun w => if .a ∈ w then .a else .b) :=
  (policy_iff id _).mpr ⟨by decide, by decide⟩

end Arrival
