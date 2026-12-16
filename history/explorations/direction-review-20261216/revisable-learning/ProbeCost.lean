import Relay
import ContactChange

set_option autoImplicit false

/-!
# Probe Cost Counterfactual (`ProbeCost`)

Sharp counterfactual test of two questions:
1. If what is being read is the deliverable terminal share itself rather than a separate mark,
   does probing change where the single one-shot delivery must go?
2. Can probing manufacture an evidence-dependence for the successor that did not exist before?

Two independent setups reveal the same mechanism without adding a new framework:
- **Contrast 1 (`Arrival.timelyChannel`, same actual successors & reports)**:
  replaces `Arrival.stock` (`t = 1` arrivals in `t.u`, mark-only probe) by `currentStock`
  (current terminal residue in `t.field`, proved `0`/`1` with no `.toNat` truncation).
  Before the probe `currentStock = Arrival.stock`; after the probe `Armed.afterProbe_values`
  and `Arrival.timely_win_iff_mem` show `Win (currentStock t) d ↔ destPlace d ∉ t.w ↔ ¬ Win (Arrival.stock t) d`.
  Hence no report-only policy wins under both interpretations (even reading the full probe word
  `t.w`), while knowing that probing consumes this share makes the opposite policy win.
- **Contrast 2 (`ContactChange`, independent dynamic-contact experiment)**:
  after preparing `left`/`right` and withdrawing sources, `mid_stock_eq` gives residue `1` at
  both terminals, so every choice `d : Dest` fulfills `Delivery.Win` (no report needed).
  After probing `centre` to rest along `history_dynamic`, the fired endpoint in `[.centre, target]`
  drops to `0`, the opposite terminal remains `1`, and `centre` loses all contact; now
  `Win (ccStock t) d ↔ destPlace d ∉ t.w`. Merged reports admit no winning policy
  (`Delivery.oppositeSplit`), whereas distinguishing `[.centre, .a]` from `[.centre, .b]` does.

**Scope & explicit external assumptions**:
These are two different external interpretations and two distinct experiments pairing an abstract
consumable share (`Field Place` residue `0`/`1`) with `Delivery`'s explicit one-shot lossless
delivery promise—not fish biology. Nothing here claims human values, natural conservation laws,
or absence of external input.
-/

namespace ProbeCost

open Dao.Core Dao.Core.Unfolding Delivery
open Redistribution Redistribution.FivePlaces Redistribution.MovingContact

/-- Current terminal residue read directly from a `Field Place` (proved `0`/`1` below, so `.toNat`
does not truncate). -/
def fieldStock (s : Field Place) (d : Dest) : Nat := (s (Arrival.destPlace d)).toNat

private theorem other_other (d : Dest) : d.other.other = d := by cases d <;> rfl

private theorem destPlace_ne_centre (d : Dest) : Arrival.destPlace d ≠ .centre := by
  cases d <;> decide

private theorem toNat_exact_of_zero_or_one {z : Int} (h : z = 0 ∨ z = 1) :
    (z.toNat : Int) = z ∧ z.toNat ≤ 1 := by
  rcases h with rfl | rfl <;> exact ⟨rfl, by decide⟩

/-! ## 1. Counterfactual on `Arrival.timelyChannel`: Current Terminal Residue vs `Arrival.stock` -/

/-- Counterfactual interpretation on the same `Arrival.State`: deliverable share is the current
terminal residue in `t.field`, not the `t = 1` arrival count preserved in `t.u`. -/
def currentStock (t : Arrival.State) (d : Dest) : Nat := fieldStock t.field d

private theorem afterProbe_dest_values {side x y : Place} (hs : SidePrep side x y) (d : Dest) :
    (Arrival.destPlace d = x → afterProbe (Arrival.prepField side) x (Arrival.destPlace d) = 0) ∧
    (Arrival.destPlace d ≠ x → afterProbe (Arrival.prepField side) x (Arrival.destPlace d) = 1) := by
  have hv := (prep_tick_one_armed hs).afterProbe_values
  refine ⟨fun hx => hx ▸ hv.2.2.2.1, fun hne => ?_⟩
  have hy : Arrival.destPlace d = y := by
    rcases hs with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases d <;> simp [Arrival.destPlace] at hne ⊢
  exact hy ▸ hv.2.2.2.2

/-- On every actual `Arrival.timelyChannel` successor `t`, `t.field (destPlace d)` is `0` or `1`
(no `.toNat` truncation), `currentStock t` is `Capped`, and `currentStock t d = 1 ↔ destPlace d ∉ t.w`. -/
theorem timely_currentStock_spec {O : Type} (read : List Place → O) {o : O} {t : Arrival.State}
    (ht : Handoff.after (Arrival.timelyChannel read) Arrival.prepRange () () o t) :
    Capped (currentStock t) ∧
    ∀ d : Dest,
      (t.field (Arrival.destPlace d) = 0 ∨ t.field (Arrival.destPlace d) = 1) ∧
      (currentStock t d : Int) = t.field (Arrival.destPlace d) ∧
      (currentStock t d = 1 ↔ Arrival.destPlace d ∉ t.w) := by
  have hpoint : ∀ d : Dest,
      (t.field (Arrival.destPlace d) = 0 ∨ t.field (Arrival.destPlace d) = 1) ∧
      (currentStock t d : Int) = t.field (Arrival.destPlace d) ∧
      currentStock t d ≤ 1 ∧
      (currentStock t d = 1 ↔ Arrival.destPlace d ∉ t.w) := by
    intro d
    rcases (Arrival.timely_after_iff read).mp ht with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hv := afterProbe_dest_values (Or.inl ⟨rfl, rfl, rfl⟩) d
      by_cases hda : Arrival.destPlace d = .a
      · have h0 := hv.1 hda
        have he := toNat_exact_of_zero_or_one (Or.inl h0)
        refine ⟨Or.inl h0, he.1, he.2, ?_⟩
        dsimp only [currentStock, fieldStock, Arrival.timelyState]
        rw [h0]; simp [hda]
      · have h1 := hv.2 hda
        have he := toNat_exact_of_zero_or_one (Or.inr h1)
        refine ⟨Or.inr h1, he.1, he.2, ?_⟩
        dsimp only [currentStock, fieldStock, Arrival.timelyState]
        rw [h1]; simp [hda, destPlace_ne_centre]
    · have hv := afterProbe_dest_values (Or.inr ⟨rfl, rfl, rfl⟩) d
      by_cases hdb : Arrival.destPlace d = .b
      · have h0 := hv.1 hdb
        have he := toNat_exact_of_zero_or_one (Or.inl h0)
        refine ⟨Or.inl h0, he.1, he.2, ?_⟩
        dsimp only [currentStock, fieldStock, Arrival.timelyState]
        rw [h0]; simp [hdb]
      · have h1 := hv.2 hdb
        have he := toNat_exact_of_zero_or_one (Or.inr h1)
        refine ⟨Or.inr h1, he.1, he.2, ?_⟩
        dsimp only [currentStock, fieldStock, Arrival.timelyState]
        rw [h1]; simp [hdb, destPlace_ne_centre]
  exact ⟨fun d => (hpoint d).2.2.1, fun d => ⟨(hpoint d).1, (hpoint d).2.1, (hpoint d).2.2.2⟩⟩

/-- On every actual timely successor `t` and destination `d`, winning under `currentStock` holds
iff `destPlace d ∉ t.w`, iff `¬ Win (Arrival.stock t) d`, iff `Win (Arrival.stock t) d.other`;
the same criterion governs real `deliveryProcess` steps via `Delivery.firstDockStep`. -/
theorem timely_current_win_iff {O : Type} (read : List Place → O) {o : O} {t : Arrival.State}
    (ht : Handoff.after (Arrival.timelyChannel read) Arrival.prepRange () () o t) (d : Dest) :
    (Win (currentStock t) d ↔ Arrival.destPlace d ∉ t.w) ∧
    (Win (currentStock t) d ↔ ¬ Win (Arrival.stock t) d) ∧
    (Win (currentStock t) d ↔ Win (Arrival.stock t) d.other) ∧
    (∀ v, deliveryProcess.step (firstDock (currentStock t)) d v →
      (Relay.DockLive v ↔ Arrival.destPlace d ∉ t.w) ∧
      ∀ d' : Dest, ¬ Enabled deliveryProcess v d') := by
  obtain ⟨hcap, hspec⟩ := timely_currentStock_spec read ht
  have hnotmem : Win (currentStock t) d ↔ Arrival.destPlace d ∉ t.w :=
    (winIff hcap d).trans (hspec d).2.2
  have hneg : Win (currentStock t) d ↔ ¬ Win (Arrival.stock t) d :=
    hnotmem.trans (not_congr (Arrival.timely_win_iff_mem read ht d)).symm
  have hotherMem : Arrival.destPlace d ∉ t.w ↔ Arrival.destPlace d.other ∈ t.w := by
    rcases (Arrival.timely_after_iff read).mp ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      cases d <;> decide
  have hother : Win (currentStock t) d ↔ Win (Arrival.stock t) d.other :=
    (hnotmem.trans hotherMem).trans (Arrival.timely_win_iff_mem read ht d.other).symm
  refine ⟨hnotmem, hneg, hother, fun v hstep => ?_⟩
  have hfd := firstDockStep (currentStock t) d hstep
  exact ⟨hfd.1.symm.trans hnotmem, hfd.2⟩

/-- Direct pre-probe vs post-probe comparison on any actual `Arrival.timelyChannel` step `s → t`:
before probing, `currentStock s = Arrival.stock s` (0/1, no truncation); after probing,
`Arrival.stock` is unchanged while `Win (currentStock ·) d` is inverted. -/
theorem timely_probe_flips_destination {O : Type} (read : List Place → O)
    {s t : Arrival.State} (hs : Arrival.IsPrep s)
    (hstep : ((Arrival.timelyChannel read).move ()).step s () t) (d : Dest) :
    (s.field (Arrival.destPlace d) = 0 ∨ s.field (Arrival.destPlace d) = 1) ∧
    (currentStock s d : Int) = s.field (Arrival.destPlace d) ∧
    currentStock s d = Arrival.stock s d ∧
    Arrival.stock t d = Arrival.stock s d ∧
    (Win (currentStock t) d ↔ ¬ Win (currentStock s) d) := by
  rcases hs with ⟨side, hlr, hp, hw⟩
  have hside : ∃ x y, SidePrep side x y := by
    rcases hlr with rfl | rfl
    · exact ⟨.a, .b, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨.b, .a, Or.inr ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨x, y, hsp⟩ := hside
  have hsq : s.field (Arrival.destPlace d) = (Arrival.stock s d : Int) :=
    (prep_stock_eq_received hsp (Arrival.destPlace_mem d) hp).1
  have hcapS : Capped (Arrival.stock s) := Arrival.stock_capped_of_tickOne hsp hp rfl
  have h01 : s.field (Arrival.destPlace d) = 0 ∨ s.field (Arrival.destPlace d) = 1 := by
    have hle := hcapS d; omega
  have hcurEq : currentStock s d = Arrival.stock s d := by
    unfold currentStock fieldStock; rw [hsq]; exact Int.toNat_natCast _
  have hcurEqFun : currentStock s = Arrival.stock s := by
    funext d'
    have hsq' : s.field (Arrival.destPlace d') = (Arrival.stock s d' : Int) :=
      (prep_stock_eq_received hsp (Arrival.destPlace_mem d') hp).1
    unfold currentStock fieldStock; rw [hsq']; exact Int.toNat_natCast _
  have hstockEq : Arrival.stock t = Arrival.stock s := by
    funext d'; unfold Arrival.stock; rw [hstep.1]
  have ht : Handoff.after (Arrival.timelyChannel read) Arrival.prepRange () () (read t.w) t :=
    ⟨s, ⟨side, hlr, hp, hw⟩, hstep, rfl⟩
  have hflip := (timely_current_win_iff read ht d).2.1
  rw [hstockEq, ← hcurEqFun] at hflip
  exact ⟨h01, (toNat_exact_of_zero_or_one h01).1, hcurEq, congrFun hstockEq d, hflip⟩

/-- Same path and same report: no single report-only policy `f : O → Dest` can win under both
`Arrival.stock` and `currentStock`, for any report map `read` (in particular `read = id`, even
reading the full probe word `t.w`). -/
theorem timely_no_common_policy {O : Type} (read : List Place → O) :
    ¬ ∃ f : O → Dest,
      PolicyWins (Arrival.timelyChannel read) Arrival.prepRange Arrival.stock f ∧
      PolicyWins (Arrival.timelyChannel read) Arrival.prepRange currentStock f := by
  rintro ⟨f, hold, hnew⟩
  have ha := Arrival.timely_after_witness read (Or.inl ⟨rfl, rfl, rfl⟩)
  exact (timely_current_win_iff read ha _).2.1.mp (hnew _ _ ha) (hold _ _ ha)

theorem timely_no_common_policy_full_word :
    ¬ ∃ f : List Place → Dest,
      PolicyWins (Arrival.timelyChannel id) Arrival.prepRange Arrival.stock f ∧
      PolicyWins (Arrival.timelyChannel id) Arrival.prepRange currentStock f :=
  timely_no_common_policy id

/-- Knowing that probing consumes the terminal share itself, `f` wins under `currentStock` iff its
opposite `fun o => (f o).other` wins under `Arrival.stock`. -/
theorem timely_current_policy_iff_other {O : Type} (read : List Place → O) (f : O → Dest) :
    PolicyWins (Arrival.timelyChannel read) Arrival.prepRange currentStock f ↔
      PolicyWins (Arrival.timelyChannel read) Arrival.prepRange Arrival.stock
        (fun o => (f o).other) :=
  ⟨fun hf o t ht => (timely_current_win_iff read ht (f o)).2.2.1.mp (hf o t ht),
   fun hf o t ht => (timely_current_win_iff read ht (f o)).2.2.1.mpr (hf o t ht)⟩

theorem timely_current_policy_iff {O : Type} (read : List Place → O) (f : O → Dest) :
    PolicyWins (Arrival.timelyChannel read) Arrival.prepRange currentStock f ↔
      f (read [.centre, .a]) = .b ∧ f (read [.centre, .b]) = .a := by
  rw [timely_current_policy_iff_other, Arrival.policy_iff]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨by cases h : f (read [.centre, .a]) <;> simp [Dest.other, h] at ha ⊢,
           by cases h : f (read [.centre, .b]) <;> simp [Dest.other, h] at hb ⊢⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb]; exact ⟨rfl, rfl⟩

theorem timely_current_exists_policy_iff {O : Type} (read : List Place → O) :
    (∃ f : O → Dest, PolicyWins (Arrival.timelyChannel read) Arrival.prepRange currentStock f) ↔
      read [.centre, .a] ≠ read [.centre, .b] := by
  rw [← Arrival.exists_policy_iff read]
  constructor
  · rintro ⟨f, hf⟩; exact ⟨fun o => (f o).other, (timely_current_policy_iff_other read f).mp hf⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun o => (f o).other, (timely_current_policy_iff_other read _).mpr ?_⟩
    simpa only [other_other] using hf

/-- Opposite choice works on the full probe word and on any open timely `Relay.relayRead` chain
(via `Relay.decodeSwap` and `Relay.relay_decodeA_iff`). -/
theorem timely_current_opposite_works (gates : List Bool) (n : Nat) :
    PolicyWins (Arrival.timelyChannel id) Arrival.prepRange currentStock
      (fun w => if .a ∈ w then .b else .a) ∧
    (PolicyWins (Arrival.timelyChannel (Relay.relayRead gates n)) Arrival.prepRange currentStock
        Relay.decodeSwap ↔
      Relay.AllOpen gates ∧ gates.length ≤ n) := by
  refine ⟨(timely_current_policy_iff id _).mpr ⟨by decide, by decide⟩, ?_⟩
  rw [timely_current_policy_iff_other]
  have hdec : (fun o => (Relay.decodeSwap o).other) = Relay.decodeA :=
    funext fun o => other_other (Relay.decodeA o)
  rw [hdec]
  exact Relay.relay_decodeA_iff gates n

/-! ## 2. Independent `ContactChange` Experiment: Probing Creates Evidence Dependence -/

/-- State of the `ContactChange` experiment: actual physical state and latest probe release word
(no hidden branch or target label). -/
structure CCState where
  st : ContactChange.State Place
  w : List Place

/-- Deliverable terminal residue read directly from `ContactChange.State.stock`. -/
def ccStock (s : CCState) (d : Dest) : Nat := fieldStock s.st.stock d

/-- States reached after preparing `left` or `right` and withdrawing both sources along an actual
dynamic `ContactChange.History` (`w = []`, before probing `centre`). -/
def IsCCMid (s : CCState) : Prop :=
  ∃ side w1 w2, (side = .left ∨ side = .right) ∧
    ContactChange.History fiveRoster (ContactChange.shiftPos fiveRoster) ContactChange.initState
      [(.input (some side), w1), (ContactChange.withdrawSources, w2)] s.st ∧
    s.w = []

private theorem branch_of_lr {side : Place} (h : side = .left ∨ side = .right) :
    ∃ target dir, ContactChange.Branch side target dir := by
  rcases h with rfl | rfl
  · exact ⟨.b, 1, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨.a, -1, Or.inr ⟨rfl, rfl, rfl⟩⟩

private theorem cc_mid_eq {side target : Place} {dir : Int}
    (hs : ContactChange.Branch side target dir)
    {w1 w2 : List Place} {stMid : ContactChange.State Place}
    (h12 : ContactChange.History fiveRoster (ContactChange.shiftPos fiveRoster)
      ContactChange.initState
      [(.input (some side), w1), (ContactChange.withdrawSources, w2)] stMid) :
    w1 = [side] ∧ w2 = [] ∧
      stMid = ContactChange.midState (ContactChange.shiftPos fiveRoster) side := by
  cases h12 with
  | cons hs1 htail =>
    cases htail with
    | cons hs2 hnil =>
      cases hnil
      rcases hs1 with ⟨s1', hto1, rfl⟩
      obtain ⟨rfl, rfl⟩ := (ContactChange.prep_toRest_iff hs).mp hto1
      rcases hs2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩

private theorem cc_dynamic_split {side target : Place} {dir : Int}
    (hs : ContactChange.Branch side target dir) :
    ContactChange.History fiveRoster (ContactChange.shiftPos fiveRoster)
      ContactChange.initState
      [(.input (some side), [side]), (ContactChange.withdrawSources, [])]
      (ContactChange.midState (ContactChange.shiftPos fiveRoster) side) ∧
    ContactChange.Step fiveRoster (ContactChange.shiftPos fiveRoster)
      (ContactChange.midState (ContactChange.shiftPos fiveRoster) side)
      (.input (some .centre)) [.centre, target] (ContactChange.probe2State side target) := by
  have h123 := (ContactChange.history_dynamic hs).mpr ⟨rfl, rfl, rfl, rfl⟩
  cases h123 with
  | cons hs1 htail =>
    cases htail with
    | cons hs2 htail2 =>
      cases htail2 with
      | cons hs3 hnil =>
        cases hnil
        have h12 : ContactChange.History fiveRoster (ContactChange.shiftPos fiveRoster)
            ContactChange.initState
            [(.input (some side), [side]), (ContactChange.withdrawSources, [])] _ :=
          .cons hs1 (.cons hs2 (.nil _))
        obtain ⟨_, _, rfl⟩ := cc_mid_eq hs h12
        exact ⟨h12, hs3⟩

/-- Pre-probe range containing exactly the withdrawn dynamic states of both preparations. -/
def ccMidRange : Handoff.Range CCState where
  mem := IsCCMid
  witness :=
    ⟨⟨ContactChange.midState (ContactChange.shiftPos fiveRoster) .left, []⟩,
      .left, [.left], [], Or.inl rfl, (cc_dynamic_split (Or.inl ⟨rfl, rfl, rfl⟩)).1, rfl⟩

/-- Dynamic `ContactChange` probe channel: runs one actual `Step` with `.input (some .centre)`
and reports `read t.w`. -/
def ccProbeChannel {O : Type} (read : List Place → O) : Handoff.Channel CCState Unit Unit O where
  move _ := ⟨fun s _ t =>
    ContactChange.Step fiveRoster (ContactChange.shiftPos fiveRoster)
      s.st (.input (some .centre)) t.w t.st⟩
  report _ _ _ t := read t.w

/-- **Before probing** (after withdrawing sources): both terminals hold residue `1` (no truncation)
on every `IsCCMid` state, so EVERY destination `d : Dest` fulfills `Win` and succeeds on every real
`deliveryProcess` step—no report or evidence distinction is needed. -/
theorem cc_before_probe_any_choice_wins {s : CCState} (hs : IsCCMid s) (d : Dest) :
    s.st.stock (Arrival.destPlace d) = 1 ∧
    (ccStock s d : Int) = s.st.stock (Arrival.destPlace d) ∧
    ccStock s d = 1 ∧
    Win (ccStock s) d ∧
    (∀ v, deliveryProcess.step (firstDock (ccStock s)) d v →
      Relay.DockLive v ∧ ∀ d' : Dest, ¬ Enabled deliveryProcess v d') := by
  rcases hs with ⟨side, w1, w2, hlr, h12, _⟩
  obtain ⟨target, dir, hbr⟩ := branch_of_lr hlr
  obtain ⟨_, _, hmid⟩ := cc_mid_eq hbr h12
  have hval : ∀ x : Dest, s.st.stock (Arrival.destPlace x) = 1 := fun x => by
    rw [hmid, ContactChange.mid_stock_eq _ hbr]
    cases x <;> rfl
  have hnat : ∀ x : Dest, ccStock s x = 1 := fun x => by
    unfold ccStock fieldStock; rw [hval x]; rfl
  have hcap : Capped (ccStock s) := fun x => by rw [hnat x]; exact Nat.le_refl 1
  have hwin : Win (ccStock s) d := (winIff hcap d).mpr (hnat d)
  refine ⟨hval d, by rw [hnat d, hval d]; rfl, hnat d, hwin, fun v hstep => ?_⟩
  have hfd := firstDockStep (ccStock s) d hstep
  exact ⟨hfd.1.mp hwin, hfd.2⟩

private theorem probe2_dest_values {side target : Place} {dir : Int}
    (hs : ContactChange.Branch side target dir) (d : Dest) :
    (Arrival.destPlace d = target → (ContactChange.probe2State side target).stock (Arrival.destPlace d) = 0) ∧
    (Arrival.destPlace d ≠ target → (ContactChange.probe2State side target).stock (Arrival.destPlace d) = 1) := by
  let mid := ContactChange.midState (ContactChange.shiftPos fiveRoster) side
  let L := contactLaw fiveRoster mid.pos
  obtain ⟨_, _, hsendC, hsendT, _, hth⟩ := ContactChange.mid_geometry_spec hs
  have hmidD : mid.stock (Arrival.destPlace d) = 1 := by
    rw [ContactChange.mid_stock_eq _ hs]; cases d <;> rfl
  have hneC : Arrival.destPlace d ≠ .centre := destPlace_ne_centre d
  have hstep1 : fire L (addOne mid.stock .centre) .centre (Arrival.destPlace d) =
      1 + (([target] : List Place).count (Arrival.destPlace d) : Int) := by
    rw [fire_addOne_ne L mid.stock hneC, hmidD]; unfold share; rw [hsendC]
  refine ⟨fun hEq => ?_, fun hNe => ?_⟩
  · change fire L (fire L (addOne mid.stock .centre) .centre) target (Arrival.destPlace d) = 0
    rw [hEq, fire_self, ← hEq, hstep1, hEq, hth target]
    simp
  · change fire L (fire L (addOne mid.stock .centre) .centre) target (Arrival.destPlace d) = 1
    rw [fire_ne L _ hNe, hstep1]
    unfold share
    rw [hsendT, List.count_eq_zero.mpr (by simp [hNe])]
    simp

private theorem cc_after_witness {O : Type} (read : List Place → O)
    {side target : Place} {dir : Int} (hs : ContactChange.Branch side target dir) :
    Handoff.after (ccProbeChannel read) ccMidRange () () (read [.centre, target])
      ⟨ContactChange.probe2State side target, [.centre, target]⟩ := by
  obtain ⟨h12, h3⟩ := cc_dynamic_split hs
  have hlr : side = .left ∨ side = .right := by
    rcases hs with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp
  exact ⟨⟨ContactChange.midState (ContactChange.shiftPos fiveRoster) side, []⟩,
    ⟨side, [side], [], hlr, h12, rfl⟩, h3, rfl⟩

/-- `ccProbeChannel` is `Handoff.Common` on `ccMidRange`, and its actual successors are exactly the
two dynamic post-probe outcomes derived from `ContactChange.history_dynamic`. -/
theorem cc_after_iff {O : Type} (read : List Place → O) {o : O} {t : CCState} :
    Handoff.after (ccProbeChannel read) ccMidRange () () o t ↔
      (o = read [.centre, .b] ∧ t = ⟨ContactChange.probe2State .left .b, [.centre, .b]⟩) ∨
      (o = read [.centre, .a] ∧ t = ⟨ContactChange.probe2State .right .a, [.centre, .a]⟩) := by
  constructor
  · rintro ⟨s, ⟨side, w1, w2, hlr, h12, _⟩, h3, ho⟩
    obtain ⟨target, dir, hbr⟩ := branch_of_lr hlr
    have h123 : ContactChange.History fiveRoster (ContactChange.shiftPos fiveRoster)
        ContactChange.initState
        [(.input (some side), w1), (ContactChange.withdrawSources, w2),
          (.input (some .centre), t.w)] t.st := by
      cases h12 with
      | cons hs1 htail =>
        cases htail with
        | cons hs2 hnil =>
          cases hnil
          exact .cons hs1 (.cons hs2 (.cons h3 (.nil _)))
    obtain ⟨_, _, hw3, hst⟩ := (ContactChange.history_dynamic hbr).mp h123
    have htEq : t = ⟨ContactChange.probe2State side target, [.centre, target]⟩ := by
      cases t; simp_all
    subst htEq; subst ho
    rcases hbr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact cc_after_witness read (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact cc_after_witness read (Or.inr ⟨rfl, rfl, rfl⟩)

theorem cc_probe_common {O : Type} (read : List Place → O) :
    Handoff.Common (ccProbeChannel read) ccMidRange () () := by
  rintro s ⟨side, w1, w2, hlr, h12, _⟩
  obtain ⟨target, dir, hbr⟩ := branch_of_lr hlr
  obtain ⟨_, _, hmid⟩ := cc_mid_eq hbr h12
  refine ⟨⟨ContactChange.probe2State side target, [.centre, target]⟩, ?_⟩
  dsimp only [ccProbeChannel]
  rw [hmid]
  exact (cc_dynamic_split hbr).2

/-- **After probing** `centre` to rest along `history_dynamic`: contact from `centre` disappears,
terminal stock is `0` at the fired endpoint in `t.w` and `1` at the opposite endpoint (no `.toNat`
truncation), so `Win (ccStock t) d ↔ destPlace d ∉ t.w` (likewise for real `deliveryProcess` steps
via `Delivery.firstDockStep`). -/
theorem cc_after_probe_spec {O : Type} (read : List Place → O) {o : O} {t : CCState}
    (ht : Handoff.after (ccProbeChannel read) ccMidRange () () o t) :
    (∀ q, ¬ InContact (t.st.pos .centre) (t.st.pos q)) ∧
    (contactLaw fiveRoster t.st.pos).send .centre = [] ∧
    Capped (ccStock t) ∧
    ∀ d : Dest,
      (t.st.stock (Arrival.destPlace d) = 0 ∨ t.st.stock (Arrival.destPlace d) = 1) ∧
      (ccStock t d : Int) = t.st.stock (Arrival.destPlace d) ∧
      (ccStock t d = 1 ↔ Arrival.destPlace d ∉ t.w) ∧
      (Win (ccStock t) d ↔ Arrival.destPlace d ∉ t.w) ∧
      (∀ v, deliveryProcess.step (firstDock (ccStock t)) d v →
        (Relay.DockLive v ↔ Arrival.destPlace d ∉ t.w) ∧
        ∀ d' : Dest, ¬ Enabled deliveryProcess v d') := by
  have hcore :
      (∀ q, ¬ InContact (t.st.pos .centre) (t.st.pos q)) ∧
      (contactLaw fiveRoster t.st.pos).send .centre = [] ∧
      ∀ d : Dest,
        (t.st.stock (Arrival.destPlace d) = 0 ∨ t.st.stock (Arrival.destPlace d) = 1) ∧
        (ccStock t d : Int) = t.st.stock (Arrival.destPlace d) ∧
        ccStock t d ≤ 1 ∧
        (ccStock t d = 1 ↔ Arrival.destPlace d ∉ t.w) := by
    rcases (cc_after_iff read).mp ht with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hbr : ContactChange.Branch .left .b 1 := Or.inl ⟨rfl, rfl, rfl⟩
      have hlost := ContactChange.probe2_endpoint_and_path_lost hbr
      refine ⟨hlost.2.2.1, hlost.2.2.2, fun d => ?_⟩
      have hv := probe2_dest_values hbr d
      by_cases hdb : Arrival.destPlace d = .b
      · have h0 := hv.1 hdb; have he := toNat_exact_of_zero_or_one (Or.inl h0)
        refine ⟨Or.inl h0, he.1, he.2, ?_⟩
        dsimp only [ccStock, fieldStock]
        rw [h0]; simp [hdb]
      · have h1 := hv.2 hdb; have he := toNat_exact_of_zero_or_one (Or.inr h1)
        refine ⟨Or.inr h1, he.1, he.2, ?_⟩
        dsimp only [ccStock, fieldStock]
        rw [h1]; simp [hdb, destPlace_ne_centre]
    · have hbr : ContactChange.Branch .right .a (-1) := Or.inr ⟨rfl, rfl, rfl⟩
      have hlost := ContactChange.probe2_endpoint_and_path_lost hbr
      refine ⟨hlost.2.2.1, hlost.2.2.2, fun d => ?_⟩
      have hv := probe2_dest_values hbr d
      by_cases hda : Arrival.destPlace d = .a
      · have h0 := hv.1 hda; have he := toNat_exact_of_zero_or_one (Or.inl h0)
        refine ⟨Or.inl h0, he.1, he.2, ?_⟩
        dsimp only [ccStock, fieldStock]
        rw [h0]; simp [hda]
      · have h1 := hv.2 hda; have he := toNat_exact_of_zero_or_one (Or.inr h1)
        refine ⟨Or.inr h1, he.1, he.2, ?_⟩
        dsimp only [ccStock, fieldStock]
        rw [h1]; simp [hda, destPlace_ne_centre]
  obtain ⟨hnc, hsend, hpt⟩ := hcore
  have hcap : Capped (ccStock t) := fun d => (hpt d).2.2.1
  refine ⟨hnc, hsend, hcap, fun d => ?_⟩
  have hwin : Win (ccStock t) d ↔ Arrival.destPlace d ∉ t.w :=
    (winIff hcap d).trans (hpt d).2.2.2
  refine ⟨(hpt d).1, (hpt d).2.1, (hpt d).2.2.2, hwin, fun v hstep => ?_⟩
  have hfd := firstDockStep (ccStock t) d hstep
  exact ⟨hfd.1.symm.trans hwin, hfd.2⟩

/-- Fixed-policy criterion after probing `ContactChange` (reusing `Delivery.policyWinsIffCapped`):
`f` wins iff it chooses the opposite endpoint to the one recorded in `t.w`. -/
theorem cc_policy_iff {O : Type} (read : List Place → O) (f : O → Dest) :
    PolicyWins (ccProbeChannel read) ccMidRange ccStock f ↔
      f (read [.centre, .a]) = .b ∧ f (read [.centre, .b]) = .a := by
  rw [policyWinsIffCapped (ccProbeChannel read) ccMidRange ccStock
    (fun _ _ ht => (cc_after_probe_spec read ht).2.2.1)]
  constructor
  · intro hf
    have hA := cc_after_witness read (Or.inr ⟨rfl, rfl, rfl⟩)
    have hB := cc_after_witness read (Or.inl ⟨rfl, rfl, rfl⟩)
    have h1A := ((cc_after_probe_spec read hA).2.2.2 _).2.2.1.mp (hf _ _ hA)
    have h1B := ((cc_after_probe_spec read hB).2.2.2 _).2.2.1.mp (hf _ _ hB)
    refine ⟨?_, ?_⟩
    · cases h : f (read [.centre, .a])
      · rw [h] at h1A; simp [Arrival.destPlace] at h1A
      · rfl
    · cases h : f (read [.centre, .b])
      · rfl
      · rw [h] at h1B; simp [Arrival.destPlace] at h1B
  · rintro ⟨hfa, hfb⟩ o t ht
    apply ((cc_after_probe_spec read ht).2.2.2 (f o)).2.2.1.mpr
    rcases (cc_after_iff read).mp ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hfb]; decide
    · rw [hfa]; decide

/-- If `read` merges the two probe words `[.centre, .a]` and `[.centre, .b]`, `Delivery.oppositeSplit`
gives opposite unique winners under the same report and rules out every report-only policy (and in
particular every uniform destination `d : Dest`), even though both choices won before probing. -/
theorem cc_merged_reports_split {O : Type} (read : List Place → O)
    (hmerge : read [.centre, .a] = read [.centre, .b]) :
    let o := read [.centre, .b]
    let t₁ : CCState := ⟨ContactChange.probe2State .left .b, [.centre, .b]⟩
    let t₂ : CCState := ⟨ContactChange.probe2State .right .a, [.centre, .a]⟩
    Handoff.Common deliveryChannel
      (dockRange ccStock (postRange (ccProbeChannel read) ccMidRange o
        ⟨t₁, cc_after_witness read (Or.inl ⟨rfl, rfl, rfl⟩)⟩)) () .a ∧
    Handoff.Common deliveryChannel
      (dockRange ccStock (postRange (ccProbeChannel read) ccMidRange o
        ⟨t₁, cc_after_witness read (Or.inl ⟨rfl, rfl, rfl⟩)⟩)) () .b ∧
    (Win (ccStock t₁) .a ∧ ¬ Win (ccStock t₁) .b) ∧
    (Win (ccStock t₂) .b ∧ ¬ Win (ccStock t₂) .a) ∧
    (¬ ∃ f : O → Dest, PolicyWins (ccProbeChannel read) ccMidRange ccStock f) ∧
    (¬ ∃ d : Dest, ∀ o' t, Handoff.after (ccProbeChannel read) ccMidRange () () o' t →
      Win (ccStock t) d) := by
  have ht₁ := cc_after_witness read (Or.inl ⟨rfl, rfl, rfl⟩)
  have ht₂ : Handoff.after (ccProbeChannel read) ccMidRange () () (read [.centre, .b])
      ⟨ContactChange.probe2State .right .a, [.centre, .a]⟩ :=
    hmerge ▸ cc_after_witness read (Or.inr ⟨rfl, rfl, rfl⟩)
  have ha₁ : ccStock ⟨ContactChange.probe2State .left .b, [.centre, .b]⟩ .a = 1 :=
    ((cc_after_probe_spec read ht₁).2.2.2 .a).2.2.1.mpr (by decide)
  have hb₁ : ccStock ⟨ContactChange.probe2State .left .b, [.centre, .b]⟩ .b = 0 := by
    have h0 := (probe2_dest_values (Or.inl ⟨rfl, rfl, rfl⟩) .b).1 rfl
    unfold ccStock fieldStock; rw [h0]; rfl
  have ha₂ : ccStock ⟨ContactChange.probe2State .right .a, [.centre, .a]⟩ .a = 0 := by
    have h0 := (probe2_dest_values (Or.inr ⟨rfl, rfl, rfl⟩) .a).1 rfl
    unfold ccStock fieldStock; rw [h0]; rfl
  have hb₂ : ccStock ⟨ContactChange.probe2State .right .a, [.centre, .a]⟩ .b = 1 :=
    ((cc_after_probe_spec read ht₂).2.2.2 .b).2.2.1.mpr (by decide)
  obtain ⟨hcA, hcB, hw₁, hw₂, hno⟩ :=
    oppositeSplit (ccProbeChannel read) ccMidRange ccStock ht₁ ht₂ ha₁ hb₁ ha₂ hb₂
  exact ⟨hcA, hcB, hw₁, hw₂, hno, fun ⟨d, hd⟩ => hno ⟨fun _ => d, fun o' t ht => hd o' t ht⟩⟩

/-- Existence criterion after probing `ContactChange`: a winning report-only policy exists iff
`read` distinguishes `[.centre, .a]` from `[.centre, .b]`; on `read = id`, choosing opposite to
`.a ∈ w` wins and guarantees `DockLive` on every real `deliveryProcess` step. -/
theorem cc_exists_policy_iff {O : Type} (read : List Place → O) :
    (∃ f : O → Dest, PolicyWins (ccProbeChannel read) ccMidRange ccStock f) ↔
      read [.centre, .a] ≠ read [.centre, .b] := by
  constructor
  · rintro ⟨f, hf⟩ hmerge
    exact (cc_merged_reports_split read hmerge).2.2.2.2.1 ⟨f, hf⟩
  · intro hne
    open Classical in
    exact ⟨fun o => if o = read [.centre, .a] then .b else .a,
      (cc_policy_iff read _).mpr ⟨if_pos rfl, if_neg hne.symm⟩⟩

theorem cc_policy_id :
    PolicyWins (ccProbeChannel id) ccMidRange ccStock (fun w => if .a ∈ w then .b else .a) ∧
    (∀ o t v, Handoff.after (ccProbeChannel id) ccMidRange () () o t →
      deliveryProcess.step (firstDock (ccStock t)) (if .a ∈ o then .b else .a) v →
      Relay.DockLive v ∧ ∀ d' : Dest, ¬ Enabled deliveryProcess v d') := by
  have hp : PolicyWins (ccProbeChannel id) ccMidRange ccStock
      (fun w => if .a ∈ w then .b else .a) :=
    (cc_policy_iff id _).mpr ⟨by decide, by decide⟩
  refine ⟨hp, fun o t v ht hstep => ?_⟩
  have hfd := firstDockStep (ccStock t) _ hstep
  exact ⟨hfd.1.mp (hp o t ht), hfd.2⟩

end ProbeCost
