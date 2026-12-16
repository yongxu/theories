import MovingContact

/-!
Exchange-induced contact change under a uniform site- and time-agnostic local displacement law.

Derived: over any `V` with `contactLaw roster pos`, `pushY`/`shiftPos` adds `(pos i).y - (pos u).y`
to recipient `i`'s y-coordinate per grain received from `u` during actual release word `w` (x fixed;
non-recipients unmoved: `shiftPos_eq_of_received_zero`; order-independent: `pushY_eq_of_count_eq`;
contact-change iff: `inContact_shiftPos_iff`). On the five-place instance along continuous `History`,
preparing `left`/`right` uniquely fires `[side]` and shifts `centre` to `y = ±1`; withdrawing both
sources leaves identical unit stock on `centre, a, b` and identical endpoint positions across branches,
yet `centre` contacts only `b`/`a`; probing `centre` uniquely fires `[.centre, target]` and pushes that
endpoint to `y = ±3`, destroying the newly formed path. Static control (`noShift`) yields `[.centre]`.
Externally given: `pushY`, `InContact`, initial coordinates/stock, external actions (a given local
motion law only, not a claim about physics or the origin of intelligence).
-/

namespace Redistribution.ContactChange
open Dao.Core.Unfolding Redistribution Redistribution.FivePlaces Redistribution.MovingContact

section General
variable {V : Type} [DecidableEq V]

abbrev PosUpd (V : Type) := (V → Pos) → List V → (V → Pos)

/-- Cumulative y-displacement at `i` from release word `w` under fixed `pos`. -/
def pushY (roster : List V) (pos : V → Pos) : List V → V → Int
  | [], _ => 0
  | u :: us, i => (((contactLaw roster pos).send u).count i : Int) * ((pos i).y - (pos u).y) + pushY roster pos us i

/-- End-of-tick positions settled from fixed start-of-tick `pos` and actual release word `w`. -/
def shiftPos (roster : List V) : PosUpd V := fun pos w i => ⟨(pos i).x, (pos i).y + pushY roster pos w i⟩
def noShift : PosUpd V := fun pos _ => pos

theorem pushY_eq_zero_of_received_zero (roster : List V) (pos : V → Pos) {w : List V} {i : V}
    (h : received (contactLaw roster pos) w i = 0) : pushY roster pos w i = 0 := by
  induction w with
  | nil => rfl
  | cons u us ih =>
    simp only [received] at h; have h0 : ((contactLaw roster pos).send u).count i = 0 := by omega
    simp [pushY, h0, ih (by omega)]

theorem shiftPos_eq_of_received_zero (roster : List V) (pos : V → Pos) {w : List V} {i : V}
    (h : received (contactLaw roster pos) w i = 0) : shiftPos roster pos w i = pos i := by
  unfold shiftPos; rw [pushY_eq_zero_of_received_zero roster pos h, Int.add_zero]

private theorem pushY_erase_of_mem (roster : List V) (pos : V → Pos) {v : List V} {u : V}
    (hu : u ∈ v) (i : V) :
    pushY roster pos v i =
      (((contactLaw roster pos).send u).count i : Int) * ((pos i).y - (pos u).y) + pushY roster pos (v.erase u) i := by
  induction v with
  | nil => cases hu
  | cons x xs ih =>
    by_cases hxu : x = u
    · subst hxu; simp [pushY]
    · have hmem : u ∈ xs := by cases hu with | head => exact absurd rfl hxu | tail _ h => exact h
      simp only [List.erase_cons, beq_false_of_ne hxu, Bool.false_eq_true, ↓reduceIte, pushY]; rw [ih hmem]; omega

/-- Equal firing counts determine the same displacement, independent of release order. -/
theorem pushY_eq_of_count_eq (roster : List V) (pos : V → Pos) {w v : List V}
    (heq : ∀ u, w.count u = v.count u) (i : V) : pushY roster pos w i = pushY roster pos v i := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons x _ => have hx := heq x; simp only [List.count_nil, List.count_cons_self] at hx; omega
  | cons u us ih =>
    have hmem : u ∈ v := List.count_pos_iff.mp (by have hu := heq u; rw [List.count_cons_self] at hu; omega)
    have hsub : ∀ q, us.count q = (v.erase u).count q := fun q => by
      have hq := heq q
      by_cases hqu : q = u
      · subst hqu; rw [List.count_cons_self] at hq; rw [List.count_erase_self]; omega
      · rw [List.count_cons_of_ne (Ne.symm hqu)] at hq; rw [List.count_erase_of_ne hqu]; exact hq
    rw [pushY, pushY_erase_of_mem roster pos hmem i, ih hsub]

theorem shiftPos_eq_of_count_eq (roster : List V) (pos : V → Pos) {w v : List V}
    (heq : ∀ u, w.count u = v.count u) (i : V) : shiftPos roster pos w i = shiftPos roster pos v i := by
  unfold shiftPos; rw [pushY_eq_of_count_eq roster pos heq i]

/-- General contact-change criterion: next-tick contact holds iff horizontal offset and
displacement-adjusted vertical offset stay within the contact bounds. -/
theorem inContact_shiftPos_iff (roster : List V) (pos : V → Pos) (w : List V) (p q : V) :
    InContact (shiftPos roster pos w p) (shiftPos roster pos w q) ↔
      1 ≤ (pos q).x - (pos p).x ∧ (pos q).x - (pos p).x ≤ 2 ∧
      -1 ≤ ((pos q).y - (pos p).y) + (pushY roster pos w q - pushY roster pos w p) ∧
      ((pos q).y - (pos p).y) + (pushY roster pos w q - pushY roster pos w p) ≤ 1 := by
  simp only [InContact, shiftPos]; omega

structure State (V : Type) where
  stock : Field V
  pos : V → Pos

inductive Action (V : Type) where
  | input (inp : Option V)
  | withdraw (drop : V → Bool) (far : Pos)

def withdrawState (drop : V → Bool) (far : Pos) (st : State V) : State V :=
  ⟨fun p => if drop p then 0 else st.stock p, fun p => if drop p then far else st.pos p⟩

/-- One tick under `upd`: `input` settles to rest at fixed start-of-tick coordinates then updates
positions from actual release word `w`; `withdraw` zeros and isolates marked sites. -/
def Step (roster : List V) (upd : PosUpd V) (st : State V) : Action V → List V → State V → Prop
  | .input inp, w, st' => ∃ s', ToRest (contactLaw roster st.pos) (applyInput st.stock inp) w s' ∧ st' = ⟨s', upd st.pos w⟩
  | .withdraw drop far, w, st' => w = [] ∧ st' = withdrawState drop far st

/-- Continuous history threading each actual successor directly into the next tick. -/
inductive History (roster : List V) (upd : PosUpd V) : State V → List (Action V × List V) → State V → Prop where
  | nil (st : State V) : History roster upd st [] st
  | cons {st st₁ st₂ : State V} {act : Action V} {w : List V} {rest : List (Action V × List V)} :
      Step roster upd st act w st₁ → History roster upd st₁ rest st₂ → History roster upd st ((act, w) :: rest) st₂

private theorem history_nil_iff (roster : List V) (upd : PosUpd V) (st st' : State V) :
    History roster upd st [] st' ↔ st' = st :=
  ⟨fun h => by cases h; rfl, fun h => by subst h; exact .nil _⟩
private theorem history_step_iff {roster : List V} {upd : PosUpd V} {st st₀ st₂ : State V}
    {act : Action V} {w w₀ : List V} {rest : List (Action V × List V)}
    (hstep : ∀ w' st', Step roster upd st act w' st' ↔ w' = w₀ ∧ st' = st₀) :
    History roster upd st ((act, w) :: rest) st₂ ↔ w = w₀ ∧ History roster upd st₀ rest st₂ :=
  ⟨fun h => by cases h with | cons hs ht => obtain ⟨rfl, rfl⟩ := (hstep _ _).mp hs; exact ⟨rfl, ht⟩,
   fun ⟨hw, ht⟩ => hw ▸ .cons ((hstep _ _).mpr ⟨rfl, rfl⟩) ht⟩
private theorem step_input_iff {roster : List V} {upd : PosUpd V} {st : State V}
    {inp : Option V} {w₀ : List V} {s₀ : Field V}
    (hto : ∀ w s', ToRest (contactLaw roster st.pos) (applyInput st.stock inp) w s' ↔ w = w₀ ∧ s' = s₀) :
    ∀ w st', Step roster upd st (.input inp) w st' ↔ w = w₀ ∧ st' = ⟨s₀, upd st.pos w₀⟩ :=
  fun w _ => ⟨fun ⟨s', hs', heq⟩ => by obtain ⟨rfl, rfl⟩ := (hto w s').mp hs'; exact ⟨rfl, heq⟩,
    fun ⟨hw, hst⟩ => ⟨s₀, hw ▸ (hto w₀ s₀).mpr ⟨rfl, rfl⟩, hw ▸ hst⟩⟩
end General

/-! ## Five-place instance: exchange creates contact, then destroys it -/

def initPos : Place → Pos
  | .left => ⟨0, -1⟩ | .right => ⟨0, 1⟩ | .centre => ⟨1, 0⟩ | .a => ⟨3, -2⟩ | .b => ⟨3, 2⟩
def initStock : Field Place | .centre => 0 | _ => 1
def initState : State Place := ⟨initStock, initPos⟩
def isSource : Place → Bool | .left | .right => true | _ => false
def withdrawSources : Action Place := .withdraw isSource ⟨-10, 0⟩
def Branch (side target : Place) (dir : Int) : Prop :=
  (side = .left ∧ target = .b ∧ dir = 1) ∨ (side = .right ∧ target = .a ∧ dir = -1)

theorem init_contact_spec :
    (contactLaw fiveRoster initPos).send .centre = [] ∧ (contactLaw fiveRoster initPos).send .left = [.centre] ∧
    (contactLaw fiveRoster initPos).send .right = [.centre] ∧ ∀ p, (contactLaw fiveRoster initPos).threshold p = 2 :=
  ⟨by decide, by decide, by decide, fun p => by cases p <;> decide⟩

def prepState (upd : PosUpd Place) (side : Place) : State Place :=
  ⟨fire (contactLaw fiveRoster initPos) (addOne initStock side) side, upd initPos [side]⟩
def midState (upd : PosUpd Place) (side : Place) : State Place :=
  withdrawState isSource ⟨-10, 0⟩ (prepState upd side)
def probe2State (side target : Place) : State Place :=
  let mid := midState (shiftPos fiveRoster) side; let L := contactLaw fiveRoster mid.pos
  ⟨fire L (fire L (addOne mid.stock .centre) .centre) target, shiftPos fiveRoster mid.pos [.centre, target]⟩
def staticEndState (side : Place) : State Place :=
  let mid := midState noShift side
  ⟨fire (contactLaw fiveRoster mid.pos) (addOne mid.stock .centre) .centre, mid.pos⟩

theorem prep_toRest_iff {side target : Place} {dir : Int} (hs : Branch side target dir) {w : List Place} {s' : Field Place} :
    ToRest (contactLaw fiveRoster initPos) (addOne initStock side) w s' ↔
      w = [side] ∧ s' = fire (contactLaw fiveRoster initPos) (addOne initStock side) side := by
  have hrest : Rest (contactLaw fiveRoster initPos) initStock := fun p => by
    unfold Ready; rw [init_contact_spec.2.2.2 p]; cases p <;> decide
  have hready : Ready (contactLaw fiveRoster initPos) (addOne initStock side) side := by
    unfold Ready; rw [addOne_self, init_contact_spec.2.2.2 side]; rcases hs with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> decide
  refine toRest_addOne_one_iff hrest hready fun q hq => ?_
  rw [contact_probeReachesTwo_iff fiveRoster_nodup initPos hrest hq.symm]
  rcases hs with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> cases q <;> simp [InContact, initPos, deficit, initStock, init_contact_spec.2.2.2]

theorem prep_centre_pos {side target : Place} {dir : Int} (hs : Branch side target dir) :
    (prepState (shiftPos fiveRoster) side).pos .centre = ⟨1, dir⟩ := by rcases hs with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> decide

/-- After withdrawal, stock is `1` on `centre, a, b` and `0` on `left, right` for both branches and any `upd`. -/
theorem mid_stock_eq (upd : PosUpd Place) {side target : Place} {dir : Int} (hs : Branch side target dir) (p : Place) :
    (midState upd side).stock p = if isSource p then 0 else 1 := by
  change (if isSource p then 0 else fire (contactLaw fiveRoster initPos) (addOne initStock side) side p) = _
  rcases hs with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> cases p <;> decide

/-- After withdrawal under `shiftPos`, non-centre positions match initial withdrawn positions,
`centre` sits at `(1, ±1)` contacting solely `target`, and sources are isolated. -/
theorem mid_geometry_spec {side target : Place} {dir : Int} (hs : Branch side target dir) :
    let pos := (midState (shiftPos fiveRoster) side).pos
    (∀ p, p ≠ .centre → pos p = (withdrawState isSource ⟨-10, 0⟩ initState).pos p) ∧
    pos .centre = ⟨1, dir⟩ ∧ (contactLaw fiveRoster pos).send .centre = [target] ∧
    (contactLaw fiveRoster pos).send target = [] ∧
    (∀ p, isSource p = true → (contactLaw fiveRoster pos).send p = [] ∧ ∀ r, p ∉ (contactLaw fiveRoster pos).send r) ∧
    ∀ p, (contactLaw fiveRoster pos).threshold p = 2 := by
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  exact ⟨fun p hp => by cases p with | centre => exact False.elim (hp rfl) | _ => decide, by decide, by decide, by decide,
    fun p hp => by cases p <;> simp_all [isSource] <;> exact ⟨by decide, fun r => by cases r <;> decide⟩, fun p => by cases p <;> decide⟩

/-- Tick 3 (dynamic): probing `centre` on the actual withdrawn state uniquely fires `[.centre, target]`. -/
theorem probe2_toRest_iff {side target : Place} {dir : Int} (hs : Branch side target dir) {w : List Place} {s' : Field Place} :
    let mid := midState (shiftPos fiveRoster) side; let L := contactLaw fiveRoster mid.pos
    ToRest L (addOne mid.stock .centre) w s' ↔ w = [.centre, target] ∧ s' = fire L (fire L (addOne mid.stock .centre) .centre) target := by
  let mid := midState (shiftPos fiveRoster) side; let L := contactLaw fiveRoster mid.pos
  obtain ⟨_, _, hsendC, hsendT, _, hth⟩ := mid_geometry_spec hs
  have hrest : Rest L mid.stock := fun p => by unfold Ready; rw [hth p, mid_stock_eq _ hs p]; cases p <;> decide
  have hready : Ready L (addOne mid.stock .centre) .centre := by unfold Ready; rw [addOne_self, hth .centre, mid_stock_eq _ hs .centre]; decide
  have hne : target ≠ .centre := by rcases hs with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hreach : ∀ r, r ≠ .centre → (ProbeReachesTwo L mid.stock .centre r ↔ r = target) := fun r hr => by
    rw [contact_probeReachesTwo_iff fiveRoster_nodup _ hrest hr.symm]
    have hmem : (r ∈ fiveRoster ∧ InContact (mid.pos .centre) (mid.pos r)) ↔ r = target := by rw [← mem_contactSend_iff, hsendC]; simp
    refine ⟨fun h => hmem.mp ⟨h.2.1, h.2.2.1⟩, ?_⟩
    rintro rfl; obtain ⟨hm, hc⟩ := hmem.mpr rfl
    exact ⟨hready, hm, hc, by rw [deficit, hth r, mid_stock_eq _ hs r]; rcases hs with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide⟩
  have hrest2 : Rest L (fire L (fire L (addOne mid.stock .centre) .centre) target) := fun p => by
    unfold Ready fire; rw [hsendC, hsendT, hth p, hth .centre, hth target, addOne, add, mid_stock_eq _ hs p]
    rcases hs with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> cases p <;> decide
  exact toRest_addOne_two_iff hrest hready hne hreach hrest2

/-- After `[.centre, target]` settles, `target` moves out to `y = ±3` and `centre` loses all contact. -/
theorem probe2_endpoint_and_path_lost {side target : Place} {dir : Int} (hs : Branch side target dir) :
    (probe2State side target).pos target = ⟨3, 3 * dir⟩ ∧ (probe2State side target).pos .centre = ⟨1, dir⟩ ∧
    (∀ q, ¬ InContact ((probe2State side target).pos .centre) ((probe2State side target).pos q)) ∧
    (contactLaw fiveRoster (probe2State side target).pos).send .centre = [] := by
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨by decide, by decide, fun q => by cases q <;> decide, by decide⟩

private theorem prep_withdraw_history {upd : PosUpd Place} {side target : Place} {dir : Int}
    (hs : Branch side target dir) {w1 w2 : List Place} {rest : List (Action Place × List Place)} {stEnd : State Place} :
    History fiveRoster upd initState ((.input (some side), w1) :: (withdrawSources, w2) :: rest) stEnd ↔
      w1 = [side] ∧ w2 = [] ∧ History fiveRoster upd (midState upd side) rest stEnd := by
  have h1 : ∀ w st', Step fiveRoster upd initState (.input (some side)) w st' ↔ w = [side] ∧ st' = prepState upd side :=
    step_input_iff (fun _ _ => prep_toRest_iff hs)
  have h2 : ∀ w st', Step fiveRoster upd (prepState upd side) withdrawSources w st' ↔ w = [] ∧ st' = midState upd side :=
    fun _ _ => Iff.rfl
  rw [history_step_iff h1, history_step_iff h2]

/-- Continuous history under `shiftPos`: prepare `side`, withdraw sources, probe `centre`. -/
theorem history_dynamic {side target : Place} {dir : Int} (hs : Branch side target dir) {w1 w2 w3 : List Place} {stEnd : State Place} :
    History fiveRoster (shiftPos fiveRoster) initState
      [(.input (some side), w1), (withdrawSources, w2), (.input (some .centre), w3)] stEnd ↔
      w1 = [side] ∧ w2 = [] ∧ w3 = [.centre, target] ∧ stEnd = probe2State side target := by
  have h3 : ∀ w st', Step fiveRoster (shiftPos fiveRoster) (midState (shiftPos fiveRoster) side)
      (.input (some .centre)) w st' ↔ w = [.centre, target] ∧ st' = probe2State side target :=
    step_input_iff (fun _ _ => probe2_toRest_iff hs)
  rw [prep_withdraw_history hs, history_step_iff h3, history_nil_iff]

/-- Static-position control (`noShift`): identical stock and actions yield `[.centre]` alone. -/
theorem history_static_control {side target : Place} {dir : Int} (hs : Branch side target dir) {w1 w2 w3 : List Place} {stEnd : State Place} :
    History fiveRoster noShift initState
      [(.input (some side), w1), (withdrawSources, w2), (.input (some .centre), w3)] stEnd ↔
      w1 = [side] ∧ w2 = [] ∧ w3 = [.centre] ∧ stEnd = staticEndState side := by
  let mid := midState noShift side; let L := contactLaw fiveRoster mid.pos
  have hprobe : ∀ w s', ToRest L (addOne mid.stock .centre) w s' ↔ w = [.centre] ∧ s' = fire L (addOne mid.stock .centre) .centre :=
    fun _ _ => by
      have hpos : mid.pos = (withdrawState isSource ⟨-10, 0⟩ initState).pos := rfl
      have hth : ∀ p, L.threshold p = 2 := fun p => by change (contactLaw fiveRoster mid.pos).threshold p = 2; rw [hpos]; cases p <;> decide
      have hrest : Rest L mid.stock := fun p => by unfold Ready; rw [hth p, mid_stock_eq noShift hs p]; cases p <;> decide
      have hready : Ready L (addOne mid.stock .centre) .centre := by unfold Ready; rw [addOne_self, hth .centre, mid_stock_eq noShift hs .centre]; decide
      exact toRest_addOne_one_iff hrest hready fun q hq =>
        not_probeReachesTwo_of_no_contact fiveRoster_nodup _ hrest hq.symm (by rw [hpos]; cases q <;> decide)
  have h3 : ∀ w st', Step fiveRoster noShift mid (.input (some .centre)) w st' ↔ w = [.centre] ∧ st' = staticEndState side :=
    step_input_iff hprobe
  rw [prep_withdraw_history hs, history_step_iff h3, history_nil_iff]

end Redistribution.ContactChange
