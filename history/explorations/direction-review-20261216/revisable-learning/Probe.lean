import Redistribution

/-!
One-grain probes from an arbitrary resting distribution on any `Redistribution.Law`.

Establishes:
- First-step uniqueness after adding one grain at `p` to a resting field (`step_addOne_eq`,
  `trace_cons_addOne`).
- Exact characterization of reaching `q ≠ p` within a valid trace of length at most two
  (`probeReachesTwoIff`, `probeReachesTwoIff_arith`, `feasible_two_addOne_iff`), without
  assuming termination or scheduling fairness.
- General uniqueness and quiescence lemmas for short chains (`ToRest`, `toRest_addOne_zero_iff`,
  `toRest_addOne_one_iff`, `toRest_addOne_two_iff`) and repeated probe rounds (`ProbeRounds`).
-/

namespace Redistribution
open Dao.Core.Unfolding

variable {V : Type}

/-- A distribution is at rest when no site meets its firing threshold. -/
def Rest (L : Law V) (s : Field V) : Prop :=
  ∀ p, ¬ Ready L s p

/-- Remaining stock needed at site `q` to reach its threshold. -/
def deficit (L : Law V) (s : Field V) (q : V) : Int :=
  (L.threshold q : Int) - s q

theorem rest_lt (L : Law V) {s : Field V} (hrest : Rest L s) (p : V) :
    s p < (L.threshold p : Int) := by
  have h := hrest p
  unfold Ready at h
  omega

variable [DecidableEq V]

/-- Add `delta` grains to site `p`, leaving all other sites unchanged. -/
def add (s : Field V) (p : V) (delta : Int) : Field V :=
  fun q => s q + (if q = p then delta else 0)

/-- Add one grain to site `p`. -/
def addOne (s : Field V) (p : V) : Field V :=
  add s p 1

/-- Multiplicity with which firing `p` delivers grains to `q`. -/
def share (L : Law V) (p q : V) : Nat :=
  (L.send p).count q

/-- Site `q` appears in some valid release word of length at most `k` starting from `s`. -/
def ReachedWithin (L : Law V) (s : Field V) (k : Nat) (q : V) : Prop :=
  ∃ w t, Trace (process L) s w t ∧ w.length ≤ k ∧ q ∈ w

/-- After adding one grain at `p` to `s`, site `q` appears in some valid release word
of length at most two. -/
def ProbeReachesTwo (L : Law V) (s : Field V) (p q : V) : Prop :=
  ReachedWithin L (addOne s p) 2 q

/-- A valid finite trace from `s` ending in a resting distribution `t`. -/
def ToRest (L : Law V) (s : Field V) (w : List V) (t : Field V) : Prop :=
  Trace (process L) s w t ∧ Rest L t

/-- Repeatedly add one grain at `p` and follow any valid trace to rest,
recording the release word of each round. -/
inductive ProbeRounds (L : Law V) (p : V) : Field V → List (List V) → Field V → Prop where
  | nil (s : Field V) : ProbeRounds L p s [] s
  | cons {s m t : Field V} {w : List V} {ws : List (List V)} :
      ToRest L (addOne s p) w m → ProbeRounds L p m ws t →
      ProbeRounds L p s (w :: ws) t

@[simp] theorem add_self (s : Field V) (p : V) (delta : Int) :
    add s p delta p = s p + delta := by
  simp [add]

theorem add_ne (s : Field V) {p q : V} (h : q ≠ p) (delta : Int) :
    add s p delta q = s q := by
  simp [add, h]

@[simp] theorem addOne_self (s : Field V) (p : V) :
    addOne s p p = s p + 1 :=
  add_self s p 1

theorem addOne_ne (s : Field V) {p q : V} (h : q ≠ p) :
    addOne s p q = s q :=
  add_ne s h 1

theorem rest_iff_not_enabled (L : Law V) (s : Field V) :
    Rest L s ↔ ∀ p, ¬ Enabled (process L) s p := by
  constructor
  · intro hrest p ⟨t, hstep⟩
    exact hrest p hstep.1
  · intro hno p hready
    exact hno p ⟨fire L s p, hready, rfl⟩

theorem ready_addOne_self_iff (L : Law V) (s : Field V) (p : V) :
    Ready L (addOne s p) p ↔ (L.threshold p : Int) ≤ s p + 1 := by
  simp [Ready, addOne_self]

theorem ready_addOne_self_eq (L : Law V) {s : Field V} {p : V}
    (hrest : Rest L s) (hready : Ready L (addOne s p) p) :
    s p + 1 = (L.threshold p : Int) := by
  have hlt := rest_lt L hrest p
  rw [ready_addOne_self_iff] at hready
  omega

theorem not_ready_addOne_ne (L : Law V) {s : Field V} {p q : V}
    (hrest : Rest L s) (hne : q ≠ p) :
    ¬ Ready L (addOne s p) q := by
  unfold Ready
  rw [addOne_ne s hne]
  exact hrest q

theorem ready_addOne_iff_eq (L : Law V) {s : Field V} {p : V}
    (hrest : Rest L s) (hready : Ready L (addOne s p) p) (q : V) :
    Ready L (addOne s p) q ↔ q = p := by
  constructor
  · intro hq
    by_cases hqp : q = p
    · exact hqp
    · exact False.elim (not_ready_addOne_ne L hrest hqp hq)
  · intro hqp
    subst hqp
    exact hready

theorem rest_addOne_of_not_ready (L : Law V) {s : Field V} {p : V}
    (hrest : Rest L s) (hnot : ¬ Ready L (addOne s p) p) :
    Rest L (addOne s p) := by
  intro q
  by_cases hqp : q = p
  · subst hqp
    exact hnot
  · exact not_ready_addOne_ne L hrest hqp

theorem share_self_zero (L : Law V) (p : V) :
    share L p p = 0 :=
  List.count_eq_zero.mpr (L.other p)

theorem fire_self (L : Law V) (s : Field V) (p : V) :
    fire L s p p = s p - (L.threshold p : Int) := by
  unfold fire
  have hzero : (L.send p).count p = 0 := share_self_zero L p
  rw [hzero]
  simp

theorem fire_ne (L : Law V) (s : Field V) {p q : V} (hne : q ≠ p) :
    fire L s p q = s q + (share L p q : Int) := by
  unfold fire share
  simp [hne]

theorem fire_addOne_self (L : Law V) {s : Field V} {p : V}
    (hrest : Rest L s) (hready : Ready L (addOne s p) p) :
    fire L (addOne s p) p p = 0 := by
  rw [fire_self, addOne_self, ready_addOne_self_eq L hrest hready]
  omega

theorem not_ready_fire_addOne_self (L : Law V) {s : Field V} {p : V}
    (hrest : Rest L s) (hready : Ready L (addOne s p) p) :
    ¬ Ready L (fire L (addOne s p) p) p := by
  unfold Ready
  rw [fire_addOne_self L hrest hready]
  have hpos := L.positive p
  omega

theorem fire_addOne_ne (L : Law V) (s : Field V) {p q : V} (hne : q ≠ p) :
    fire L (addOne s p) p q = s q + (share L p q : Int) := by
  rw [fire_ne L (addOne s p) hne, addOne_ne s hne]

theorem ready_fire_addOne_ne_iff (L : Law V) (s : Field V) {p q : V} (hne : q ≠ p) :
    Ready L (fire L (addOne s p) p) q ↔ deficit L s q ≤ (share L p q : Int) := by
  unfold Ready deficit
  rw [fire_addOne_ne L s hne]
  omega

/-! ## First-step uniqueness and two-step reachability -/

/-- From a resting state, after adding one grain at `p`, any admissible first step must fire `p`. -/
theorem step_addOne_eq {L : Law V} {s m : Field V} {p a : V}
    (hrest : Rest L s) (hstep : (process L).step (addOne s p) a m) :
    a = p ∧ Ready L (addOne s p) p ∧ m = fire L (addOne s p) p := by
  rcases hstep with ⟨hready, hm⟩
  by_cases hap : a = p
  · subst hap
    exact ⟨rfl, hready, hm⟩
  · exact False.elim (not_ready_addOne_ne L hrest hap hready)

/-- Any non-empty valid trace from `addOne s p` (for resting `s`) begins with `p`. -/
theorem trace_cons_addOne {L : Law V} {s t : Field V} {p a : V} {w : List V}
    (hrest : Rest L s) (htr : Trace (process L) (addOne s p) (a :: w) t) :
    a = p ∧ Ready L (addOne s p) p ∧ Trace (process L) (fire L (addOne s p) p) w t := by
  obtain ⟨m, hstep, htail⟩ := traceConsIff.mp htr
  obtain ⟨hap, hready, hm⟩ := step_addOne_eq hrest hstep
  subst hap
  subst hm
  exact ⟨rfl, hready, htail⟩

/-- After `p` fires once from `addOne s p` (resting `s`), `p` cannot immediately fire again. -/
theorem not_feasible_self_two {L : Law V} {s : Field V} {p : V}
    (hrest : Rest L s) :
    ¬ Feasible (process L) (addOne s p) [p, p] := by
  rintro ⟨t, htr⟩
  obtain ⟨_, hready, htail⟩ := trace_cons_addOne hrest htr
  obtain ⟨m, hstep, _⟩ := traceConsIff.mp htail
  exact not_ready_fire_addOne_self L hrest hready hstep.1

/-- For `p ≠ q`, any valid trace of length at most two from `addOne s p` that contains `q`
must be `[p, q]`, ending at `fire L (fire L (addOne s p) p) q`. -/
theorem trace_le_two_mem_addOne {L : Law V} {s t : Field V} {p q : V} {w : List V}
    (hrest : Rest L s) (hne : p ≠ q)
    (htr : Trace (process L) (addOne s p) w t) (hlen : w.length ≤ 2) (hmem : q ∈ w) :
    w = [p, q] ∧ t = fire L (fire L (addOne s p) p) q ∧
      Ready L (addOne s p) p ∧ deficit L s q ≤ (share L p q : Int) := by
  cases w with
  | nil =>
    cases hmem
  | cons a w' =>
    obtain ⟨hap, hready, htail⟩ := trace_cons_addOne hrest htr
    subst hap
    cases w' with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact False.elim (hne hmem.symm)
    | cons b w'' =>
      cases w'' with
      | nil =>
        obtain ⟨m, hstep, hnil⟩ := traceConsIff.mp htail
        have hmt : m = t := traceNilIff.mp hnil
        subst hmt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        cases hmem with
        | inl hqp => exact False.elim (hne hqp.symm)
        | inr hqb =>
          subst hqb
          refine ⟨rfl, hstep.2, hready, ?_⟩
          exact (ready_fire_addOne_ne_iff L s hne.symm).mp hstep.1
      | cons c rest =>
        simp at hlen

/-- Necessary and sufficient condition for `q ≠ p` to appear within a valid release word
of length at most two after adding one grain at `p` to a resting distribution. -/
theorem probeReachesTwoIff {L : Law V} {s : Field V} {p q : V}
    (hrest : Rest L s) (hne : p ≠ q) :
    ProbeReachesTwo L s p q ↔
      Ready L (addOne s p) p ∧ deficit L s q ≤ (share L p q : Int) := by
  constructor
  · rintro ⟨w, t, htr, hlen, hmem⟩
    obtain ⟨_, _, hready, hdef⟩ := trace_le_two_mem_addOne hrest hne htr hlen hmem
    exact ⟨hready, hdef⟩
  · rintro ⟨hready, hdef⟩
    have hq : Ready L (fire L (addOne s p) p) q :=
      (ready_fire_addOne_ne_iff L s hne.symm).mpr hdef
    refine ⟨[p, q], fire L (fire L (addOne s p) p) q,
      .cons ⟨hready, rfl⟩ (.cons ⟨hq, rfl⟩ (.nil _)), ?_, ?_⟩
    · simp
    · simp

/-- Explicit arithmetic form of `probeReachesTwoIff`. -/
theorem probeReachesTwoIff_arith {L : Law V} {s : Field V} {p q : V}
    (hrest : Rest L s) (hne : p ≠ q) :
    ProbeReachesTwo L s p q ↔
      (L.threshold p : Int) ≤ s p + 1 ∧
      (L.threshold q : Int) - s q ≤ ((L.send p).count q : Int) := by
  rw [probeReachesTwoIff hrest hne, ready_addOne_self_iff]
  rfl

/-- Necessary and sufficient condition for the two-step word `[p, q]` (`p ≠ q`) to be feasible
after adding one grain at `p` to a resting distribution. -/
theorem feasible_two_addOne_iff {L : Law V} {s : Field V} {p q : V}
    (hrest : Rest L s) (hne : p ≠ q) :
    Feasible (process L) (addOne s p) [p, q] ↔
      Ready L (addOne s p) p ∧ deficit L s q ≤ (share L p q : Int) := by
  constructor
  · rintro ⟨t, htr⟩
    exact (probeReachesTwoIff hrest hne).mp ⟨[p, q], t, htr, by simp, by simp⟩
  · intro h
    obtain ⟨w, t, htr, hlen, hmem⟩ := (probeReachesTwoIff hrest hne).mpr h
    obtain ⟨hw, _, _, _⟩ := trace_le_two_mem_addOne hrest hne htr hlen hmem
    subst hw
    exact ⟨t, htr⟩

/-- Characterization of any two-step trace `[a, b]` after probing `p` from a resting state. -/
theorem trace_two_addOne {L : Law V} {s t : Field V} {p a b : V}
    (hrest : Rest L s) (htr : Trace (process L) (addOne s p) [a, b] t) :
    a = p ∧ b ≠ p ∧ Ready L (addOne s p) p ∧ deficit L s b ≤ (share L p b : Int) ∧
      t = fire L (fire L (addOne s p) p) b := by
  obtain ⟨hap, hready, htail⟩ := trace_cons_addOne hrest htr
  subst a
  obtain ⟨m, hstep, hnil⟩ := traceConsIff.mp htail
  have hmt : m = t := traceNilIff.mp hnil
  subst m
  have hbp : b ≠ p := by
    intro h
    subst b
    exact not_ready_fire_addOne_self L hrest hready hstep.1
  exact ⟨rfl, hbp, hready, (ready_fire_addOne_ne_iff L s hbp).mp hstep.1, hstep.2⟩

/-- For `q = p`, reaching `p` within length at most two holds iff adding one grain makes `p` ready. -/
theorem probeReachesTwo_self_iff {L : Law V} {s : Field V} {p : V}
    (hrest : Rest L s) :
    ProbeReachesTwo L s p p ↔ Ready L (addOne s p) p := by
  constructor
  · rintro ⟨w, t, htr, _, hmem⟩
    cases w with
    | nil => cases hmem
    | cons a w' =>
      exact (trace_cons_addOne hrest htr).2.1
  · intro hready
    exact ⟨[p], fire L (addOne s p) p, .cons ⟨hready, rfl⟩ (.nil _), by simp, by simp⟩

/-! ## General uniqueness and quiescence for short chains -/

theorem trace_of_rest {L : Law V} {s t : Field V} {w : List V}
    (hrest : Rest L s) (htr : Trace (process L) s w t) :
    w = [] ∧ t = s := by
  cases htr with
  | nil _ => exact ⟨rfl, rfl⟩
  | cons hstep _ => exact False.elim (hrest _ hstep.1)

theorem toRest_of_rest_iff {L : Law V} {s t : Field V} {w : List V}
    (hrest : Rest L s) :
    ToRest L s w t ↔ w = [] ∧ t = s := by
  constructor
  · rintro ⟨htr, _⟩
    exact trace_of_rest hrest htr
  · rintro ⟨rfl, rfl⟩
    exact ⟨.nil _, hrest⟩

theorem trace_of_unique_ready {L : Law V} {s t : Field V} {p : V} {w : List V}
    (huniq : ∀ x, Ready L s x ↔ x = p) (htr : Trace (process L) s w t) :
    (w = [] ∧ t = s) ∨ ∃ w', w = p :: w' ∧ Trace (process L) (fire L s p) w' t := by
  cases htr with
  | nil _ => exact Or.inl ⟨rfl, rfl⟩
  | cons hstep htail =>
    rename_i m a w'
    have hxp : a = p := (huniq a).mp hstep.1
    subst a
    rcases hstep with ⟨_, rfl⟩
    exact Or.inr ⟨w', rfl, htail⟩

theorem toRest_of_unique_ready_iff {L : Law V} {s t : Field V} {p : V} {w : List V}
    (huniq : ∀ x, Ready L s x ↔ x = p) :
    ToRest L s w t ↔ ∃ w', w = p :: w' ∧ ToRest L (fire L s p) w' t := by
  constructor
  · rintro ⟨htr, hrest_t⟩
    rcases trace_of_unique_ready huniq htr with ⟨rfl, rfl⟩ | ⟨w', rfl, htail⟩
    · exact False.elim (hrest_t p ((huniq p).mpr rfl))
    · exact ⟨w', rfl, htail, hrest_t⟩
  · rintro ⟨w', rfl, htail, hrest_t⟩
    exact ⟨.cons ⟨(huniq p).mpr rfl, rfl⟩ htail, hrest_t⟩

theorem trace_addOne_zero {L : Law V} {s t : Field V} {p : V} {w : List V}
    (hrest : Rest L s) (hnot : ¬ Ready L (addOne s p) p)
    (htr : Trace (process L) (addOne s p) w t) :
    w = [] ∧ t = addOne s p :=
  trace_of_rest (rest_addOne_of_not_ready L hrest hnot) htr

theorem toRest_addOne_zero_iff {L : Law V} {s t : Field V} {p : V} {w : List V}
    (hrest : Rest L s) (hnot : ¬ Ready L (addOne s p) p) :
    ToRest L (addOne s p) w t ↔ w = [] ∧ t = addOne s p :=
  toRest_of_rest_iff (rest_addOne_of_not_ready L hrest hnot)

theorem rest_fire_addOne_of_no_second {L : Law V} {s : Field V} {p : V}
    (hrest : Rest L s) (hready : Ready L (addOne s p) p)
    (hnone : ∀ q, q ≠ p → ¬ ProbeReachesTwo L s p q) :
    Rest L (fire L (addOne s p) p) := by
  intro q
  by_cases hqp : q = p
  · subst hqp
    exact not_ready_fire_addOne_self L hrest hready
  · intro hq
    apply hnone q hqp
    exact (probeReachesTwoIff hrest (Ne.symm hqp)).mpr
      ⟨hready, (ready_fire_addOne_ne_iff L s hqp).mp hq⟩

theorem trace_addOne_one {L : Law V} {s t : Field V} {p : V} {w : List V}
    (hrest : Rest L s) (hready : Ready L (addOne s p) p)
    (hnone : ∀ q, q ≠ p → ¬ ProbeReachesTwo L s p q)
    (htr : Trace (process L) (addOne s p) w t) :
    (w = [] ∧ t = addOne s p) ∨ (w = [p] ∧ t = fire L (addOne s p) p) := by
  rcases trace_of_unique_ready (ready_addOne_iff_eq L hrest hready) htr with
    h0 | ⟨w', rfl, htail⟩
  · exact Or.inl h0
  · obtain ⟨rfl, rfl⟩ := trace_of_rest (rest_fire_addOne_of_no_second hrest hready hnone) htail
    exact Or.inr ⟨rfl, rfl⟩

theorem toRest_addOne_one_iff {L : Law V} {s t : Field V} {p : V} {w : List V}
    (hrest : Rest L s) (hready : Ready L (addOne s p) p)
    (hnone : ∀ q, q ≠ p → ¬ ProbeReachesTwo L s p q) :
    ToRest L (addOne s p) w t ↔ w = [p] ∧ t = fire L (addOne s p) p := by
  simp only [toRest_of_unique_ready_iff (ready_addOne_iff_eq L hrest hready),
    toRest_of_rest_iff (rest_fire_addOne_of_no_second hrest hready hnone)]
  exact ⟨fun ⟨_, hw, rfl, ht⟩ => ⟨hw, ht⟩, fun ⟨hw, ht⟩ => ⟨[], hw, rfl, ht⟩⟩

theorem ready_fire_addOne_iff_eq {L : Law V} {s : Field V} {p q : V}
    (hrest : Rest L s) (hready : Ready L (addOne s p) p) (hne : q ≠ p)
    (huniq : ∀ r, r ≠ p → (ProbeReachesTwo L s p r ↔ r = q)) (r : V) :
    Ready L (fire L (addOne s p) p) r ↔ r = q := by
  by_cases hrp : r = p
  · subst hrp
    constructor
    · intro h
      exact False.elim (not_ready_fire_addOne_self L hrest hready h)
    · intro h
      exact False.elim (hne h.symm)
  · rw [ready_fire_addOne_ne_iff L s hrp, ← huniq r hrp, probeReachesTwoIff hrest (Ne.symm hrp)]
    exact ⟨fun hd => ⟨hready, hd⟩, fun h => h.2⟩

theorem trace_addOne_two {L : Law V} {s t : Field V} {p q : V} {w : List V}
    (hrest : Rest L s) (hready : Ready L (addOne s p) p) (hne : q ≠ p)
    (huniq : ∀ r, r ≠ p → (ProbeReachesTwo L s p r ↔ r = q))
    (hrest2 : Rest L (fire L (fire L (addOne s p) p) q))
    (htr : Trace (process L) (addOne s p) w t) :
    (w = [] ∧ t = addOne s p) ∨
    (w = [p] ∧ t = fire L (addOne s p) p) ∨
    (w = [p, q] ∧ t = fire L (fire L (addOne s p) p) q) := by
  rcases trace_of_unique_ready (ready_addOne_iff_eq L hrest hready) htr with
    h0 | ⟨w₁, rfl, htail₁⟩
  · exact Or.inl h0
  · rcases trace_of_unique_ready (ready_fire_addOne_iff_eq hrest hready hne huniq) htail₁ with
      ⟨rfl, rfl⟩ | ⟨w₂, rfl, htail₂⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := trace_of_rest hrest2 htail₂
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem toRest_addOne_two_iff {L : Law V} {s t : Field V} {p q : V} {w : List V}
    (hrest : Rest L s) (hready : Ready L (addOne s p) p) (hne : q ≠ p)
    (huniq : ∀ r, r ≠ p → (ProbeReachesTwo L s p r ↔ r = q))
    (hrest2 : Rest L (fire L (fire L (addOne s p) p) q)) :
    ToRest L (addOne s p) w t ↔ w = [p, q] ∧ t = fire L (fire L (addOne s p) p) q := by
  simp only [toRest_of_unique_ready_iff (ready_addOne_iff_eq L hrest hready),
    toRest_of_unique_ready_iff (ready_fire_addOne_iff_eq hrest hready hne huniq),
    toRest_of_rest_iff hrest2]
  exact ⟨fun ⟨_, hw, _, hw', rfl, ht⟩ => ⟨hw'.symm ▸ hw, ht⟩,
    fun ⟨hw, ht⟩ => ⟨[q], hw, [], rfl, rfl, ht⟩⟩

end Redistribution
