import FivePlaces

/-!
Deriving redistribution wiring from uniform planar motion and a single geometric contact rule.

Derived here:
- Over any finite nodup roster on the integer plane, a site- and time-agnostic contact rule
  (`1 ≤ dx ≤ 2 ∧ -1 ≤ dy ≤ 1`, one grain per contacted recipient, threshold `max 2 outdegree`)
  yields `edge ↔ contact` and factors `Probe.probeReachesTwoIff` into readiness plus contact.
- Under uniform motion (`pos0 + vel * t`) on the five places, contact is empty at `t = 0`,
  recovers `fiveLaw` identically at `t = 1` (producing `prepLeft`/`prepRight` via `FivePlaces`),
  drops `left`/`right` while keeping `centre → [a, b]` at `t = 2`, and vanishes for all `t ≥ 3`.
- Along continuous multi-tick histories (`TickHistory`), preparing at `t = 0` fails to arm
  `centre`; preparing at `t = 1` and probing `centre` at `t = 2` still selects `a` vs `b` after
  `left`/`right` depart; carrying the exact `t = 1` state to `t = 3` fires `centre` alone.

Externally given (not derived here):
- Time-scale assumption: positions stay fixed within each tick while redistribution settles to
  rest, and advancing from `t` to `t + 1` leaves grain counts unchanged.
- The contact geometry (`InContact`), roster, initial positions/velocities (`fiveMotion`), and
  external input/probe schedule are externally given; only how contact arises/vanishes and when
  it takes effect are derived.
-/

namespace Redistribution.MovingContact
open Dao.Core.Unfolding Redistribution Redistribution.FivePlaces

/-! ## General planar contact law and uniform motion -/

structure Pos where
  x : Int
  y : Int
  deriving DecidableEq, Repr

/-- Uniform contact rule: `v` receives from `u` iff `1 ≤ dx ≤ 2` and `-1 ≤ dy ≤ 1`
(independent of site names and time). -/
def InContact (u v : Pos) : Prop :=
  1 ≤ v.x - u.x ∧ v.x - u.x ≤ 2 ∧ -1 ≤ v.y - u.y ∧ v.y - u.y ≤ 1

instance (u v : Pos) : Decidable (InContact u v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem not_inContact_self (u : Pos) : ¬ InContact u u := by
  intro h; simp [InContact] at h

structure Motion where
  pos0 : Pos
  vel : Pos
  deriving DecidableEq, Repr

/-- Position at nonnegative integer tick `t`: `pos0 + vel * t`. -/
def positionAt {V : Type} (m : V → Motion) (t : Nat) (p : V) : Pos :=
  ⟨(m p).pos0.x + (m p).vel.x * (t : Int), (m p).pos0.y + (m p).vel.y * (t : Int)⟩

section GeneralContact
variable {V : Type}

/-- Recipients of `p` obtained by filtering `roster` with `InContact`. -/
def contactSend (roster : List V) (pos : V → Pos) (p : V) : List V :=
  roster.filter (fun q => decide (InContact (pos p) (pos q)))

/-- Contact-induced redistribution law with uniform threshold `max 2 outdegree`. -/
def contactLaw (roster : List V) (pos : V → Pos) : Law V where
  threshold p := max 2 (contactSend roster pos p).length
  send := contactSend roster pos
  positive _ := by omega
  bounded _ := Nat.le_max_right _ _
  other p h := not_inContact_self (pos p) (of_decide_eq_true (List.mem_filter.mp h).2)

/-- Contact law evaluated at tick `t` along uniform trajectories `m`. -/
abbrev movingLaw (roster : List V) (m : V → Motion) (t : Nat) : Law V :=
  contactLaw roster (positionAt m t)

/-- Edge exists iff `q` is in the roster and in geometric contact with `p`. -/
theorem mem_contactSend_iff (roster : List V) (pos : V → Pos) (p q : V) :
    q ∈ (contactLaw roster pos).send p ↔ q ∈ roster ∧ InContact (pos p) (pos q) := by
  simp [contactLaw, contactSend, List.mem_filter]

private theorem law_ext {L₁ L₂ : Law V}
    (hth : ∀ p, L₁.threshold p = L₂.threshold p) (hsend : ∀ p, L₁.send p = L₂.send p) :
    L₁ = L₂ := by
  cases L₁; cases L₂; simp only [Law.mk.injEq]; exact ⟨funext hth, funext hsend⟩

variable [DecidableEq V]

private theorem count_filter_of_nodup {l : List V} (hnd : l.Nodup) (f : V → Bool) (q : V) :
    (l.filter f).count q = if q ∈ l ∧ f q = true then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have ih' := ih hnd.2
    by_cases hfx : f x = true
    · simp only [List.filter_cons, hfx, ↓reduceIte]
      by_cases hxq : x = q
      · subst hxq
        rw [List.count_cons_self, List.count_eq_zero.mpr (fun h => hnd.1 (List.mem_filter.mp h).1)]
        simp [hfx]
      · rw [List.count_cons_of_ne hxq, ih']; simp [Ne.symm hxq]
    · simp only [List.filter_cons, hfx, Bool.false_eq_true, ↓reduceIte]; rw [ih']
      by_cases hxq : q = x
      · subst hxq; simp [hnd.1, hfx]
      · simp [hxq]

theorem contact_share_eq {roster : List V} (hnd : roster.Nodup) (pos : V → Pos) (p q : V) :
    share (contactLaw roster pos) p q = if q ∈ roster ∧ InContact (pos p) (pos q) then 1 else 0 := by
  unfold share contactLaw contactSend
  simpa [decide_eq_true_eq] using
    count_filter_of_nodup hnd (fun r => decide (InContact (pos p) (pos r))) q

/-- General two-step probe criterion via `Probe.probeReachesTwoIff`: from a resting field,
probing `p` reaches `q ≠ p` within two steps iff `p` becomes ready, `q` is in contact, and `q`
has deficit `1`. -/
theorem contact_probeReachesTwo_iff {roster : List V} (hnd : roster.Nodup) (pos : V → Pos)
    {s : Field V} {p q : V} (hrest : Rest (contactLaw roster pos) s) (hne : p ≠ q) :
    ProbeReachesTwo (contactLaw roster pos) s p q ↔
      Ready (contactLaw roster pos) (addOne s p) p ∧
      q ∈ roster ∧ InContact (pos p) (pos q) ∧
      deficit (contactLaw roster pos) s q = 1 := by
  rw [probeReachesTwoIff hrest hne, contact_share_eq hnd pos p q]
  have hlt : s q < ((contactLaw roster pos).threshold q : Int) := rest_lt _ hrest q
  have hdef : 1 ≤ deficit (contactLaw roster pos) s q := by unfold deficit; omega
  by_cases hc : q ∈ roster ∧ InContact (pos p) (pos q)
  · simp only [hc, ↓reduceIte, true_and]
    constructor <;> rintro ⟨hr, hd⟩ <;> exact ⟨hr, by omega⟩
  · simp only [hc, ↓reduceIte]
    exact ⟨fun ⟨_, hd⟩ => by omega, fun ⟨_, hq, hinc, _⟩ => False.elim (hc ⟨hq, hinc⟩)⟩

theorem not_probeReachesTwo_of_no_contact {roster : List V} (hnd : roster.Nodup) (pos : V → Pos)
    {s : Field V} {p q : V} (hrest : Rest (contactLaw roster pos) s) (hne : p ≠ q)
    (hnc : ¬ InContact (pos p) (pos q)) :
    ¬ ProbeReachesTwo (contactLaw roster pos) s p q := by
  rw [contact_probeReachesTwo_iff hnd pos hrest hne]
  exact fun h => hnc h.2.2.1

abbrev applyInput (s : Field V) : Option V → Field V
  | none => s
  | some p => addOne s p

/-- One tick at integer time `t`: positions stay fixed while redistribution settles to rest;
advancing from `t` to `t + 1` leaves grain counts unchanged. -/
abbrev TickStep (roster : List V) (m : V → Motion) (t : Nat)
    (s : Field V) (inp : Option V) (w : List V) (s' : Field V) : Prop :=
  ToRest (movingLaw roster m t) (applyInput s inp) w s'

/-- Continuous multi-tick history feeding each settled distribution directly into the next tick. -/
inductive TickHistory (roster : List V) (m : V → Motion) :
    Nat → Field V → List (Option V × List V) → Field V → Prop where
  | nil (t : Nat) (s : Field V) : TickHistory roster m t s [] s
  | cons {t : Nat} {s s₁ s₂ : Field V} {inp : Option V} {w : List V}
      {rest : List (Option V × List V)} :
      TickStep roster m t s inp w s₁ →
      TickHistory roster m (t + 1) s₁ rest s₂ →
      TickHistory roster m t s ((inp, w) :: rest) s₂

private theorem tickHistory_nil_iff (roster : List V) (m : V → Motion) (t : Nat) (s s' : Field V) :
    TickHistory roster m t s [] s' ↔ s' = s :=
  ⟨fun h => by cases h; rfl, fun h => by subst h; exact .nil t _⟩

private theorem tickHistory_step_iff {roster : List V} {m : V → Motion} {t : Nat}
    {s s₀ s₂ : Field V} {inp : Option V} {w w₀ : List V} {rest : List (Option V × List V)}
    (hstep : ∀ w' s', TickStep roster m t s inp w' s' ↔ w' = w₀ ∧ s' = s₀) :
    TickHistory roster m t s ((inp, w) :: rest) s₂ ↔
      w = w₀ ∧ TickHistory roster m (t + 1) s₀ rest s₂ :=
  ⟨fun h => by cases h with | cons hs ht => obtain ⟨rfl, rfl⟩ := (hstep _ _).mp hs; exact ⟨rfl, ht⟩,
   fun ⟨hw, ht⟩ => hw ▸ .cons ((hstep _ _).mpr ⟨rfl, rfl⟩) ht⟩

private theorem fire_congr {L₁ L₂ : Law V} {s : Field V} {p : V}
    (hth : L₁.threshold p = L₂.threshold p) (hsend : L₁.send p = L₂.send p) :
    fire L₁ s p = fire L₂ s p := by
  unfold fire; rw [hth, hsend]

end GeneralContact

/-! ## Five-place trajectories and derived laws across `t = 0, 1, 2, ≥ 3` -/

/-- Roster ordered so filtered contact lists match `fiveLaw.send` order. -/
def fiveRoster : List Place := [.left, .right, .centre, .a, .b]

theorem fiveRoster_nodup : fiveRoster.Nodup := by decide
theorem mem_fiveRoster (p : Place) : p ∈ fiveRoster := by cases p <;> decide

/-- Uniform planar motions: `centre` at `(1 - t, 0)`, `a, b` fixed at `(1, ±1)`,
`left, right` at `(-6 + 5 * t, ±1)`. -/
def fiveMotion : Place → Motion
  | .left   => ⟨⟨-6, -1⟩, ⟨5, 0⟩⟩
  | .right  => ⟨⟨-6, 1⟩,  ⟨5, 0⟩⟩
  | .centre => ⟨⟨1, 0⟩,   ⟨-1, 0⟩⟩
  | .a      => ⟨⟨1, -1⟩,  ⟨0, 0⟩⟩
  | .b      => ⟨⟨1, 1⟩,   ⟨0, 0⟩⟩

abbrev lawAt (t : Nat) : Law Place := movingLaw fiveRoster fiveMotion t

/-- `t = 0`: no contacts (`send` is empty everywhere). -/
theorem lawAt_zero_empty (p : Place) : (lawAt 0).send p = [] ∧ (lawAt 0).threshold p = 2 := by
  cases p <;> decide

/-- `t = 1`: geometric contact recovers `FivePlaces.fiveLaw` identically. -/
theorem lawAt_one_eq_fiveLaw : lawAt 1 = fiveLaw :=
  law_ext (fun p => by cases p <;> decide) (fun p => by cases p <;> decide)

/-- `t = 2`: `left`/`right` have left contact while `centre` still sends `[a, b]`. -/
theorem lawAt_two_spec (p : Place) :
    (lawAt 2).threshold p = 2 ∧
    (lawAt 2).send p = match p with | .centre => [.a, .b] | _ => [] := by
  cases p <;> decide

/-- `t ≥ 3`: all pairs are out of contact (in particular `centre` no longer reaches `a, b`). -/
theorem no_contact_ge_three {t : Nat} (ht : 3 ≤ t) (p q : Place) :
    ¬ InContact (positionAt fiveMotion t p) (positionAt fiveMotion t q) := by
  cases p <;> cases q <;> simp [InContact, positionAt, fiveMotion] <;> omega

theorem lawAt_ge_three_empty {t : Nat} (ht : 3 ≤ t) (p : Place) :
    (lawAt t).send p = [] ∧ (lawAt t).threshold p = 2 := by
  have hsend : (lawAt t).send p = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun q hq =>
      no_contact_ge_three ht p q ((mem_contactSend_iff _ _ _ _).mp hq).2
  refine ⟨hsend, ?_⟩
  change max 2 ((lawAt t).send p).length = 2; rw [hsend]; rfl

theorem lawAt_threshold (t : Nat) (p : Place) : (lawAt t).threshold p = 2 := by
  match t with
  | 0 => exact (lawAt_zero_empty p).2
  | 1 => rw [lawAt_one_eq_fiveLaw]; rfl
  | 2 => exact (lawAt_two_spec p).1
  | _ + 3 => exact (lawAt_ge_three_empty (by omega) p).2

theorem rest_lawAt_iff (t : Nat) (s : Field Place) : Rest (lawAt t) s ↔ Rest fiveLaw s := by
  simp [Rest, Ready, lawAt_threshold, fiveLaw]

theorem ready_lawAt_iff (t : Nat) (s : Field Place) (p : Place) :
    Ready (lawAt t) s p ↔ Ready fiveLaw s p := by
  simp [Ready, lawAt_threshold, fiveLaw]

/-! ## Preparation at `t = 1`, probes at `t = 2` vs `t ≥ 3`, and continuous histories -/

def SidePrep (side x y : Place) : Prop :=
  (side = .left ∧ x = .a ∧ y = .b) ∨ (side = .right ∧ x = .b ∧ y = .a)

/-- At `t = 1`, preparing `left`/`right` from `start` invokes `prepLeft_toRest`/`prepRight_toRest`
and yields `prepLeft`/`prepRight`. -/
theorem prep_tick_one_iff {side x y : Place} (hs : SidePrep side x y)
    {w : List Place} {s : Field Place} :
    TickStep fiveRoster fiveMotion 1 start (some side) w s ↔
      w = [side] ∧ s = fire fiveLaw (addOne start side) side := by
  change ToRest (lawAt 1) (addOne start side) w s ↔ _
  rw [lawAt_one_eq_fiveLaw]
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact prepLeft_toRest
  · exact prepRight_toRest

theorem prep_tick_one_armed {side x y : Place} (hs : SidePrep side x y) :
    Armed (fire fiveLaw (addOne start side) side) x y := by
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact prepLeft_armed
  · exact prepRight_armed

/-- At `t = 2`, probing `centre` on an `Armed s x y` state reaches `q ≠ centre` iff `q = x`. -/
theorem armed_probeReachesTwo_at_two {s : Field Place} {x y q : Place}
    (h : Armed s x y) (hq : q ≠ .centre) :
    ProbeReachesTwo (lawAt 2) s .centre q ↔ q = x := by
  have hrest : Rest (lawAt 2) s := (rest_lawAt_iff 2 s).mpr h.rest
  rw [contact_probeReachesTwo_iff fiveRoster_nodup _ hrest hq.symm]
  have hready : Ready (lawAt 2) (addOne s .centre) .centre :=
    (ready_lawAt_iff 2 _ _).mpr h.ready_probe
  rcases h with ⟨hside, _, _, _, hx, hy⟩
  rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases q with
  | centre => exact False.elim (hq rfl)
  | left | right => simp [InContact, positionAt, fiveMotion]
  | a | b =>
    simp [hready, mem_fiveRoster, InContact, positionAt, fiveMotion, deficit, lawAt_threshold, hx, hy]

/-- At `t = 2`, probing `centre` on an `Armed s x y` state uniquely fires `[.centre, x]` to rest. -/
theorem armed_toRest_at_two {s s' : Field Place} {x y : Place} {w : List Place}
    (h : Armed s x y) :
    ToRest (lawAt 2) (addOne s .centre) w s' ↔ w = [.centre, x] ∧ s' = afterProbe s x := by
  have hfire : fire (lawAt 2) (fire (lawAt 2) (addOne s .centre) .centre) x = afterProbe s x := by
    have h1 : fire (lawAt 2) (addOne s .centre) .centre = fire fiveLaw (addOne s .centre) .centre :=
      fire_congr (lawAt_threshold 2 .centre) (lawAt_two_spec .centre).2
    rw [h1]
    exact fire_congr (lawAt_threshold 2 x) (by rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  rw [← hfire]
  exact toRest_addOne_two_iff ((rest_lawAt_iff 2 s).mpr h.rest)
    ((ready_lawAt_iff 2 _ _).mpr h.ready_probe) h.1.ne_centre.1
    (fun _ hq => armed_probeReachesTwo_at_two h hq)
    (by rw [hfire]; exact (rest_lawAt_iff 2 _).mpr h.afterProbe_rest)

/-- For any `t ≥ 3`, probing `centre` on an `Armed s x y` state fires `[.centre]` alone and
reaches neither `a` nor `b`. -/
theorem armed_toRest_ge_three {s s' : Field Place} {x y : Place} {w : List Place}
    {t : Nat} (ht : 3 ≤ t) (h : Armed s x y) :
    ToRest (lawAt t) (addOne s .centre) w s' ↔
      w = [.centre] ∧ s' = fire (lawAt t) (addOne s .centre) .centre :=
  toRest_addOne_one_iff ((rest_lawAt_iff t s).mpr h.rest)
    ((ready_lawAt_iff t _ _).mpr h.ready_probe)
    (fun q hq => not_probeReachesTwo_of_no_contact fiveRoster_nodup _
      ((rest_lawAt_iff t s).mpr h.rest) hq.symm (no_contact_ge_three ht .centre q))

private theorem five_history_step {t : Nat} {s s₀ s₂ : Field Place} {inp : Option Place}
    {w w₀ : List Place} {rest : List (Option Place × List Place)}
    (hstep : ∀ w' s', ToRest (lawAt t) (applyInput s inp) w' s' ↔ w' = w₀ ∧ s' = s₀) :
    TickHistory fiveRoster fiveMotion t s ((inp, w) :: rest) s₂ ↔
      w = w₀ ∧ TickHistory fiveRoster fiveMotion (t + 1) s₀ rest s₂ :=
  tickHistory_step_iff hstep

/-- Continuous history (`t = 0` idle, `t = 1` prepare `side`, `t = 2` probe `centre`):
after `left`/`right` depart, probing `centre` on the actual `t = 1` output still triggers `x`. -/
theorem history_prep1_probe2 {side x y : Place} (hs : SidePrep side x y)
    {w0 w1 w2 : List Place} {sEnd : Field Place} :
    TickHistory fiveRoster fiveMotion 0 start
      [(none, w0), (some side, w1), (some .centre, w2)] sEnd ↔
      w0 = [] ∧ w1 = [side] ∧ w2 = [.centre, x] ∧
      sEnd = afterProbe (fire fiveLaw (addOne start side) side) x := by
  rw [five_history_step (inp := none) (fun _ _ => toRest_of_rest_iff ((rest_lawAt_iff 0 start).mpr start_rest)),
    five_history_step (inp := some side) (fun _ _ => prep_tick_one_iff hs),
    five_history_step (inp := some .centre) (fun _ _ => armed_toRest_at_two (prep_tick_one_armed hs)),
    tickHistory_nil_iff]

/-- Continuous control (`t = 0` idle, `t = 1` prepare `side`, `t = 2` idle, `t = 3` probe `centre`):
the exact `t = 1` output arrives at `t = 3`, where probing `centre` fires `[.centre]` alone. -/
theorem history_prep1_probe3 {side x y : Place} (hs : SidePrep side x y)
    {w0 w1 w2 w3 : List Place} {sEnd : Field Place} :
    TickHistory fiveRoster fiveMotion 0 start
      [(none, w0), (some side, w1), (none, w2), (some .centre, w3)] sEnd ↔
      w0 = [] ∧ w1 = [side] ∧ w2 = [] ∧ w3 = [.centre] ∧
      sEnd = fire (lawAt 3) (addOne (fire fiveLaw (addOne start side) side) .centre) .centre := by
  have harm := prep_tick_one_armed hs
  rw [five_history_step (inp := none) (fun _ _ => toRest_of_rest_iff ((rest_lawAt_iff 0 start).mpr start_rest)),
    five_history_step (inp := some side) (fun _ _ => prep_tick_one_iff hs),
    five_history_step (inp := none) (fun _ _ => toRest_of_rest_iff ((rest_lawAt_iff 2 _).mpr harm.rest)),
    five_history_step (inp := some .centre) (fun _ _ => armed_toRest_ge_three (by omega) harm),
    tickHistory_nil_iff]

/-- Early-preparation control (`t = 0` prepare `left`/`right`, `t = 1` probe `centre`):
firing before contact delivers nothing to `centre`, so probing at `t = 1` triggers no release. -/
theorem history_early_prep0_probe1 {side : Place} (hs : side = .left ∨ side = .right)
    {w0 w1 : List Place} {sEnd : Field Place} :
    TickHistory fiveRoster fiveMotion 0 start
      [(some side, w0), (some .centre, w1)] sEnd ↔
      w0 = [side] ∧ w1 = [] ∧
      sEnd = addOne (fire (lawAt 0) (addOne start side) side) .centre := by
  have h0 : ∀ w s, TickStep fiveRoster fiveMotion 0 start (some side) w s ↔
      w = [side] ∧ s = fire (lawAt 0) (addOne start side) side := fun _ _ =>
    toRest_addOne_one_iff ((rest_lawAt_iff 0 start).mpr start_rest)
      ((ready_lawAt_iff 0 _ _).mpr (by rcases hs with rfl | rfl <;> unfold Ready fiveLaw addOne add start <;> decide))
      (fun q hq => not_probeReachesTwo_of_no_contact fiveRoster_nodup _
        ((rest_lawAt_iff 0 start).mpr start_rest) hq.symm
        (by rcases hs with rfl | rfl <;> cases q <;> decide))
  have h1 : ∀ w s,
      TickStep fiveRoster fiveMotion 1 (fire (lawAt 0) (addOne start side) side) (some .centre) w s ↔
      w = [] ∧ s = addOne (fire (lawAt 0) (addOne start side) side) .centre := by
    intro w s
    change ToRest (lawAt 1) (addOne (fire (lawAt 0) (addOne start side) side) .centre) w s ↔ _
    rw [lawAt_one_eq_fiveLaw]
    exact toRest_addOne_zero_iff
      (fun p => by rcases hs with rfl | rfl <;> cases p <;> unfold Ready fiveLaw fire addOne add start <;> decide)
      (by rcases hs with rfl | rfl <;> unfold Ready fiveLaw fire addOne add start <;> decide)
  rw [tickHistory_step_iff h0, tickHistory_step_iff h1, tickHistory_nil_iff]

end Redistribution.MovingContact
