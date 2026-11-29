import Becoming.Exclusion
import Becoming.ListFootprints

/-!
# Division of whole-number needs across permitted conditions

For finite lists of distinct formations and conditions with decidable identifiers and
eligibility, a division exists exactly when every sublist of formations can reach conditions
whose combined provision covers its combined need. Each unit of need may use one provision
slot. A formation may meet its scalar need from any combination of permitted conditions,
and the stock web's `W.need t f c` specifies a separate requirement for each condition.
This is the finite allocation question posed beside Xunzi, *Wang zhi* (王制), on
division (分) in the map's Chinese sources history, §8.

Expanding needs and provisions into tagged units reduces the criterion to finite Hall
matching (P. Hall, “On Representatives of Subsets”, 1935, Theorem 1). A division gives
each listed flow condition its own plan of distinct draws, each traceable to a permitted
formation. With the participants and gifts fixed at a step, exact eligible takes within
provision exist precisely when the group inequalities hold. Necessity also holds for
flows that meet or exceed each need using permitted draws within provision. A one-condition
headcount can pass even when the eligible assignment fails.

In the grain example both households can reach only one bag until
a second is released (*Guanzi* 73, 國蓄, passage beginning 計本量委則足矣). In the field
example two fields compete for Tuesday while another can use Monday or Wednesday
(C. Erickson, Huatta field study, 1988, §6.2.1.1, pp. 317–318, on reciprocal labour and
seasonal overlap). The bags and three-day schedules are finite models proposed in the WT
readings, including their feasible variants.
-/

namespace Becoming
namespace DivisionAcrossConditions

variable {A B : Type}

/-- Give each listed need one eligible listed unit, with distinct needs receiving distinct units. -/
structure Assignment (e : A → B → Bool) (needs : List A) (units : List B) where
  pick : {a // a ∈ needs} → B
  available : ∀ a, pick a ∈ units
  eligible : ∀ a, e a.val (pick a) = true
  injective : ∀ a b, pick a = pick b → a = b

/-- The available units reachable by at least one member of the group, in supply order. -/
def neighbors (e : A → B → Bool) (s : List A) (units : List B) : List B :=
  units.filter fun u => s.any fun a => e a u

/-- Every sublist of needs has at least its length in reachable units. -/
def Hall (e : A → B → Bool) (needs : List A) (units : List B) : Prop :=
  ∀ s : List A, s.Sublist needs → s.length ≤ (neighbors e s units).length

private theorem mem_neighbors {e : A → B → Bool} {s : List A} {units : List B} {u : B} :
    u ∈ neighbors e s units ↔ u ∈ units ∧ ∃ a, a ∈ s ∧ e a u = true :=
  ⟨fun h => let m := ListTests.mem_filter_iff.mp h
            ⟨m.1, ListTests.any_true_iff.mp m.2⟩,
   fun h => ListTests.mem_filter_iff.mpr ⟨h.1, ListTests.any_true_iff.mpr h.2⟩⟩

private theorem filtered_sublist (p : A → Bool) : ∀ xs : List A, (xs.filter p).Sublist xs
  | [] => .slnil
  | a :: xs => by
    show (match p a with | true => a :: xs.filter p | false => xs.filter p).Sublist (a :: xs)
    cases p a
    · exact (filtered_sublist p xs).cons a
    · exact (filtered_sublist p xs).cons_cons a

private theorem neighbors_sublist (e : A → B → Bool) (s : List A) (units : List B) :
    (neighbors e s units).Sublist units := filtered_sublist _ _

private def outside [DecidableEq A] (xs used : List A) : List A :=
  xs.filter fun x => !used.contains x

private theorem mem_outside [DecidableEq A] {xs used : List A} {x : A} :
    x ∈ outside xs used ↔ x ∈ xs ∧ x ∉ used :=
  ⟨fun h => let m := ListTests.mem_filter_iff.mp h
            ⟨m.1, ListTests.contains_false_iff.mp (ListTests.not_true_iff.mp m.2)⟩,
   fun h => ListTests.mem_filter_iff.mpr
     ⟨h.1, ListTests.not_true_iff.mpr (ListTests.contains_false_iff.mpr h.2)⟩⟩

private theorem outside_sublist [DecidableEq A] (xs used : List A) :
    (outside xs used).Sublist xs := filtered_sublist _ _

/-- Read Hall's inequality in any order by selecting the same members in the original order. -/
private theorem hall_of_subset [DecidableEq A] {e : A → B → Bool} {needs s : List A}
    {units : List B} (h : Hall e needs units) (hn : s.Nodup) (sub : ∀ a, a ∈ s → a ∈ needs)
    (hu : units.Nodup) : s.length ≤ (neighbors e s units).length := by
  let ordered := needs.filter fun a => s.contains a
  have inside : ∀ a, a ∈ s → a ∈ ordered := fun a ha =>
    ListTests.mem_filter_iff.mpr ⟨sub a ha, ListTests.contains_true_iff.mpr ha⟩
  have counting := length_le_of_sub (Flow.distinct_of_nodup hn) inside
  have bound := h ordered (filtered_sublist _ _)
  apply Nat.le_trans (Nat.le_trans counting bound)
  apply length_le_of_sub (Flow.distinct_of_nodup ((neighbors_sublist e ordered units).nodup hu))
  intro u mem
  obtain ⟨listed, a, ha, edge⟩ := mem_neighbors.mp mem
  exact mem_neighbors.mpr
    ⟨listed, a, ListTests.contains_true_iff.mp (ListTests.mem_filter_iff.mp ha).2, edge⟩

private theorem hall_reserved {e : A → B → Bool} {needs s : List A} {units : List B}
    (h : Hall e needs units) (ss : s.Sublist needs) (hu : units.Nodup) :
    Hall e s (neighbors e s units) := by
  intro r hr
  apply Nat.le_trans (h r (hr.trans ss))
  apply length_le_of_sub (Flow.distinct_of_nodup ((neighbors_sublist e r units).nodup hu))
  intro u mem
  obtain ⟨listed, a, ha, edge⟩ := mem_neighbors.mp mem
  exact mem_neighbors.mpr ⟨mem_neighbors.mpr ⟨listed, a, hr.subset ha, edge⟩, a, ha, edge⟩

private theorem outside_shorter [DecidableEq A] {needs s : List A} (ss : s.Sublist needs)
    (positive : 0 < s.length) : (outside needs s).length < needs.length := by
  have sub := outside_sublist needs s
  cases Nat.lt_or_eq_of_le sub.length_le with
  | inl lt => exact lt
  | inr eq =>
    cases s with
    | nil => exact False.elim (Nat.lt_irrefl _ positive)
    | cons a rest =>
      have ha : a ∈ needs := ss.subset (.head _)
      have mem : a ∈ outside needs (a :: rest) := (sub.eq_of_length eq).symm ▸ ha
      exact False.elim ((mem_outside.mp mem).2 (.head _))

/-- Search the sublists that omit the head and those that keep it. -/
private def scanSublists (needs : List A) (P : List A → Prop) [DecidablePred P] :
    PSum {s // List.Sublist s needs ∧ P s} (∀ s, List.Sublist s needs → ¬ P s) :=
  match needs with
  | [] =>
    if yes : P [] then .inl ⟨[], .slnil, yes⟩
    else .inr fun _ sub => by cases sub; exact yes
  | a :: rest =>
    match scanSublists rest P with
    | .inl found => .inl ⟨found.val, .cons a found.property.1, found.property.2⟩
    | .inr omitted =>
      match scanSublists rest (fun s => P (a :: s)) with
      | .inl found => .inl ⟨a :: found.val, .cons_cons a found.property.1, found.property.2⟩
      | .inr kept => .inr fun s sub => by
          cases sub with
          | cons _ h => exact omitted _ h
          | cons_cons _ h => exact kept _ h

instance decidableHall (e : A → B → Bool) (needs : List A) (units : List B) :
    Decidable (Hall e needs units) :=
  match scanSublists needs (fun s => (neighbors e s units).length < s.length) with
  | .inl short => isFalse fun h => by
      obtain ⟨s, sub, lt⟩ := short
      exact Nat.not_lt_of_ge (h s sub) lt
  | .inr enough => isTrue fun s sub => Nat.le_of_not_lt (enough s sub)

private def tight_or_slack (e : A → B → Bool) (needs : List A) (units : List B)
    (h : Hall e needs units) :
    PSum {s : List A // s.Sublist needs ∧ 0 < s.length ∧ s.length < needs.length ∧
      s.length = (neighbors e s units).length}
    (∀ s : List A, s.Sublist needs → 0 < s.length → s.length < needs.length →
      s.length < (neighbors e s units).length) := by
  cases scanSublists needs (fun s => 0 < s.length ∧ s.length < needs.length ∧
    s.length = (neighbors e s units).length) with
  | inl found => exact .inl found
  | inr absent =>
    right
    intro s sub pos proper
    cases Nat.lt_or_eq_of_le (h s sub) with
    | inl slack => exact slack
    | inr tight => exact False.elim (absent s sub ⟨pos, proper, tight⟩)

section AssignedUnits

variable {e : A → B → Bool} {needs : List A} {units : List B}

/-- The units chosen for a sublist, in the order of its needs. -/
private def assigned (f : Assignment e needs units) (s : List A) (within : s ⊆ needs) : List B :=
  s.pmap (fun a h => f.pick ⟨a, h⟩) (fun _ h => within h)

private theorem assigned_length (f : Assignment e needs units) (s : List A) (within : s ⊆ needs) :
    (assigned f s within).length = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrArg Nat.succ (ih (fun {_} h => within (.tail a h)))

private theorem mem_assigned (f : Assignment e needs units) (s : List A) (within : s ⊆ needs)
    {u : B} (hu : u ∈ assigned f s within) :
    ∃ (a : A) (ha : a ∈ s), f.pick ⟨a, within ha⟩ = u := by
  induction s with
  | nil => exact nomatch hu
  | cons a s ih =>
    cases hu with
    | head => exact ⟨a, .head _, rfl⟩
    | tail _ h =>
      obtain ⟨b, hb, eq⟩ := ih (fun {_} hb => within (.tail a hb)) h
      exact ⟨b, .tail a hb, eq⟩

private theorem pick_mem_assigned (f : Assignment e needs units) (s : List A) (within : s ⊆ needs)
    {a : A} (ha : a ∈ s) : f.pick ⟨a, within ha⟩ ∈ assigned f s within := by
  induction s with
  | nil => exact nomatch ha
  | cons x s ih =>
    cases ha with
    | head => exact .head _
    | tail _ h => exact .tail _ (ih (fun {_} hb => within (.tail x hb)) h)

private theorem assigned_nodup (f : Assignment e needs units) (s : List A) (within : s ⊆ needs)
    (nd : s.Nodup) : (assigned f s within).Nodup := by
  induction s with
  | nil => exact .nil
  | cons a s ih =>
    obtain ⟨apart, tail⟩ := List.pairwise_cons.mp nd
    let sub : s ⊆ needs := fun {_} hb => within (.tail a hb)
    refine .cons (fun u hu same => ?_) (ih sub tail)
    obtain ⟨b, hb, picked⟩ := mem_assigned f s sub hu
    exact apart b hb (congrArg Subtype.val (f.injective _ _ (same.trans picked.symm)))

private theorem hall_of_assignment (hn : needs.Nodup) (f : Assignment e needs units) :
    Hall e needs units := by
  intro s hs
  have inside (u : B) (hu : u ∈ assigned f s hs.subset) : u ∈ neighbors e s units := by
    obtain ⟨a, ha, rfl⟩ := mem_assigned f s hs.subset hu
    exact mem_neighbors.mpr ⟨f.available _, a, ha, f.eligible ⟨a, hs.subset ha⟩⟩
  exact Nat.le_trans (Nat.le_of_eq (assigned_length f s hs.subset).symm)
    (length_le_of_sub (Flow.distinct_of_nodup (assigned_nodup f s hs.subset (hs.nodup hn))) inside)

end AssignedUnits

/-- Hall's inequality on a tight group together with any remaining group pays
for the latter even after reserving all the units reachable by the former. -/
private theorem hall_remaining [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {needs s : List A} {units : List B}
    (hn : needs.Nodup) (hu : units.Nodup) (h : Hall e needs units)
    (ss : s.Sublist needs) (tight : s.length = (neighbors e s units).length) :
    Hall e (outside needs s) (outside units (neighbors e s units)) := by
  intro r hr
  let reserved := neighbors e s units
  let free := neighbors e r (outside units reserved)
  have disjoint : ∀ a, a ∈ s → a ∈ r → False :=
    fun _ memS memR => (mem_outside.mp (hr.subset memR)).2 memS
  have rSub := hr.trans (outside_sublist needs s)
  have both := nodup_append_of_apart (ss.nodup hn) (rSub.nodup hn) disjoint
  have bound := hall_of_subset h both (fun _ mem =>
    (ListTests.mem_append_iff.mp mem).elim (fun x => ss.subset x) (fun x => rSub.subset x)) hu
  have covered : ∀ u, u ∈ neighbors e (s ++ r) units → u ∈ reserved ++ free := by
    intro u mem
    apply ListTests.mem_append_iff.mpr
    cases hb : reserved.contains u with
    | true => exact .inl (ListTests.contains_true_iff.mp hb)
    | false =>
      have taken := ListTests.contains_false_iff.mp hb
      obtain ⟨listed, a, memA, edge⟩ := mem_neighbors.mp mem
      cases ListTests.mem_append_iff.mp memA with
      | inl inS => exact False.elim (taken (mem_neighbors.mpr ⟨listed, a, inS, edge⟩))
      | inr inR => exact .inr (mem_neighbors.mpr ⟨mem_outside.mpr ⟨listed, taken⟩, a, inR, edge⟩)
  have counted := length_le_of_sub
    (Flow.distinct_of_nodup ((neighbors_sublist e (s ++ r) units).nodup hu)) covered
  apply Naturals.le_of_add_le_add_left (k := s.length)
  calc
    s.length + r.length = (s ++ r).length := (ListTests.length_append s r).symm
    _ ≤ (neighbors e (s ++ r) units).length := bound
    _ ≤ (reserved ++ free).length := counted
    _ = reserved.length + free.length := ListTests.length_append _ _
    _ = s.length + free.length := congrArg (· + free.length) tight.symm

private def eligible_head (e : A → B → Bool) (a : A) (as : List A) (units : List B)
    (h : Hall e (a :: as) units) : {u // u ∈ units ∧ e a u = true} := by
  have count := h [a] ((List.nil_sublist as).cons_cons a)
  cases hs : neighbors e [a] units with
  | nil =>
    rw [hs] at count
    exact absurd count (Nat.not_succ_le_zero 0)
  | cons u us =>
    refine ⟨u, ?_⟩
    have hit : u ∈ neighbors e [a] units := by rw [hs]; exact .head _
    obtain ⟨avail, b, hb, fits⟩ := mem_neighbors.mp hit
    exact ⟨avail, List.eq_of_mem_singleton hb ▸ fits⟩

/-- Removing one unit costs any remaining sublist at most one neighbor. -/
private theorem hall_erase_unit [DecidableEq B] (e : A → B → Bool)
    (a : A) (as : List A) (units : List B) (u : B) (hu : units.Nodup)
    (slack : ∀ s : List A, s.Sublist (a :: as) → 0 < s.length →
      s.length < (a :: as).length → s.length < (neighbors e s units).length) :
    Hall e as (outside units [u]) := by
  intro s sub
  cases s with
  | nil => exact Nat.zero_le _
  | cons b bs =>
    have spare := slack (b :: bs) (sub.cons a) (Nat.zero_lt_succ _)
      (Nat.lt_succ_of_le sub.length_le)
    have cover : ∀ v, v ∈ neighbors e (b :: bs) units →
        v ∈ u :: neighbors e (b :: bs) (outside units [u]) := by
      intro v hit
      by_cases same : v = u
      · cases same
        exact .head _
      · obtain ⟨avail, fits⟩ := mem_neighbors.mp hit
        exact .tail _ (mem_neighbors.mpr
          ⟨mem_outside.mpr ⟨avail, fun mem => same (List.eq_of_mem_singleton mem)⟩, fits⟩)
    have bounded := length_le_of_sub
      (Flow.distinct_of_nodup ((neighbors_sublist e (b :: bs) units).nodup hu)) cover
    exact Nat.le_of_succ_le_succ (Nat.le_trans spare bounded)

section
variable [DecidableEq A] [DecidableEq B] {e : A → B → Bool}

/-- Two assignments with disjoint pools of units can serve every need covered by their domains. -/
private def merge_assignments {needs chosen remaining : List A} {units used : List B}
    (cover : ∀ x, x ∈ needs → x ∉ chosen → x ∈ remaining)
    (inside : ∀ u, u ∈ used → u ∈ units)
    (l : Assignment e chosen used) (r : Assignment e remaining (outside units used)) :
    Assignment e needs units := by
  let member (a : A) : Decidable (a ∈ chosen) :=
    decidable_of_decidable_of_iff (p := chosen.contains a = true) ListTests.contains_true_iff
  let pick (x : {a // a ∈ needs}) :=
    letI := member x.val
    if h : x.val ∈ chosen then l.pick ⟨x.val, h⟩
    else r.pick ⟨x.val, cover x.val x.property h⟩
  have onLeft (x : {a // a ∈ needs}) (h : x.val ∈ chosen) :
      pick x = l.pick ⟨x.val, h⟩ := dif_pos h
  have onRight (x : {a // a ∈ needs}) (h : x.val ∉ chosen) :
      pick x = r.pick ⟨x.val, cover x.val x.property h⟩ := dif_neg h
  have apart (x : {a // a ∈ chosen}) (y : {a // a ∈ remaining}) :
      l.pick x ≠ r.pick y :=
    fun same => (mem_outside.mp (r.available y)).2 (same ▸ l.available x)
  refine ⟨pick, ?_, ?_, ?_⟩
  · intro x
    cases member x.val with
    | isTrue h =>
      rw [onLeft x h]
      exact inside _ (l.available _)
    | isFalse h =>
      rw [onRight x h]
      exact (mem_outside.mp (r.available _)).1
  · intro x
    cases member x.val with
    | isTrue h =>
      rw [onLeft x h]
      exact l.eligible ⟨x.val, h⟩
    | isFalse h =>
      rw [onRight x h]
      exact r.eligible ⟨x.val, cover x.val x.property h⟩
  · intro x y same
    cases member x.val with
    | isTrue hx =>
      cases member y.val with
      | isTrue hy =>
        rw [onLeft x hx, onLeft y hy] at same
        exact Subtype.ext (congrArg (fun v : {a // a ∈ chosen} => v.val) (l.injective _ _ same))
      | isFalse hy =>
        rw [onLeft x hx, onRight y hy] at same
        exact (apart _ _ same).elim
    | isFalse hx =>
      cases member y.val with
      | isTrue hy =>
        rw [onRight x hx, onLeft y hy] at same
        exact (apart _ _ same.symm).elim
      | isFalse hy =>
        rw [onRight x hx, onRight y hy] at same
        exact Subtype.ext (congrArg (fun v : {a // a ∈ remaining} => v.val) (r.injective _ _ same))

private def combine_assignments {s needs : List A} {units : List B}
    (left : Assignment e s (neighbors e s units))
    (right : Assignment e (outside needs s) (outside units (neighbors e s units))) :
    Assignment e needs units :=
  merge_assignments (fun _ hx hx' => mem_outside.mpr ⟨hx, hx'⟩)
    (fun _ hu => (mem_neighbors.mp hu).1) left right

private def cons_assignment {a : A} {as : List A} {u : B} {units : List B}
    (hu : u ∈ units) (he : e a u = true) (rest : Assignment e as (outside units [u])) :
    Assignment e (a :: as) units := by
  let first : Assignment e [a] [u] := {
    pick := fun _ => u
    available := fun _ => .head _
    eligible := fun x => (List.eq_of_mem_singleton x.property).symm ▸ he
    injective := fun x y _ => Subtype.ext ((List.eq_of_mem_singleton x.property).trans
      (List.eq_of_mem_singleton y.property).symm)
  }
  apply merge_assignments (l := first) (r := rest)
  · intro x hx other
    apply Becoming.mem_of_mem_cons_ne hx
    intro same
    exact other (same.symm ▸ List.mem_cons_self)
  · intro v hv
    exact (List.eq_of_mem_singleton hv).symm ▸ hu
end

/-- The bound drops in both branches of the finite Hall construction. -/
private def assignWithin [DecidableEq A] [DecidableEq B] (e : A → B → Bool) :
    (bound : Nat) → (needs : List A) → (units : List B) → needs.length ≤ bound →
      needs.Nodup → units.Nodup → Hall e needs units → Assignment e needs units
  | _, [], _, _, _, _, _ => {
      pick := fun a => nomatch a.property
      available := fun a => nomatch a.property
      eligible := fun a => nomatch a.property
      injective := fun a => nomatch a.property
    }
  | 0, _ :: _, _, le, _, _, _ => False.elim (Nat.not_succ_le_zero _ le)
  | bound + 1, a :: rest, units, le, hn, hu, hall => by
    have smaller {s : List A} (lt : s.length < (a :: rest).length) : s.length ≤ bound :=
      Nat.le_of_succ_le_succ (Nat.le_trans lt le)
    match tight_or_slack e (a :: rest) units hall with
    | .inl ⟨s, ss, positive, proper, exactSize⟩ =>
      let left := assignWithin e bound s (neighbors e s units) (smaller proper) (ss.nodup hn)
        ((neighbors_sublist e s units).nodup hu) (hall_reserved hall ss hu)
      let right := assignWithin e bound (outside (a :: rest) s) (outside units (neighbors e s units))
        (smaller (outside_shorter ss positive)) ((outside_sublist _ _).nodup hn)
        ((outside_sublist _ _).nodup hu) (hall_remaining hn hu hall ss exactSize)
      exact combine_assignments left right
    | .inr slack =>
      let u := eligible_head e a rest units hall
      let tail := assignWithin e bound rest (outside units [u.val]) (Nat.le_of_succ_le_succ le)
        ((List.sublist_cons_self a rest).nodup hn) ((outside_sublist _ _).nodup hu)
        (hall_erase_unit e a rest units u.val hu slack)
      exact cons_assignment u.property.1 u.property.2 tail

/-- Compute the assignment from the sublist inequalities, choosing a tight group or a head unit. -/
def assignmentOfHall [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {needs : List A} {units : List B} (hn : needs.Nodup) (hu : units.Nodup)
    (hall : Hall e needs units) : Assignment e needs units :=
  assignWithin e needs.length needs units (Nat.le_refl _) hn hu hall

/-- Finite Hall criterion for assigning one distinct eligible unit to every listed need. -/
theorem assignment_iff_hall [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {needs : List A} {units : List B} (hn : needs.Nodup) (hu : units.Nodup) :
    Nonempty (Assignment e needs units) ↔ Hall e needs units :=
  ⟨fun ⟨f⟩ => hall_of_assignment hn f,
   fun h => ⟨assignmentOfHall hn hu h⟩⟩

/-- With every edge allowed, the one-pool Hall test reduces to the whole headcount. -/
theorem hall_all_iff_headcount (ns : List A) (us : List B) :
    Hall (fun _ _ => true) ns us ↔ ns.length ≤ us.length := by
  have full (a : A) (s : List A) (xs : List B) :
      neighbors (fun _ _ => true) (a :: s) xs = xs := by
    induction xs with
    | nil => rfl
    | cons u rest ih => exact congrArg (u :: ·) ih
  constructor
  · intro h
    exact Nat.le_trans (h ns (.refl ns)) (neighbors_sublist (fun _ _ => true) ns us).length_le
  · intro h s sub
    cases s with
    | nil => exact Nat.zero_le _
    | cons a rest =>
      rw [full a rest us]
      exact Nat.le_trans sub.length_le h

/-- The range lists every position exactly once. In the right fold, the accumulated
suffix starts at or above the next position to be inserted. -/
private theorem finRange_nodup_and_all (n : Nat) :
    (List.finRange n).Nodup ∧ ∀ i : Fin n, i ∈ List.finRange n := by
  have loop (k : Nat) (bound : k ≤ n) (acc : List (Fin n)) (nd : acc.Nodup)
      (above : ∀ x, x ∈ acc → k ≤ x.val) :
      let xs := Fin.foldr.loop n (fun i tail => i :: tail) k bound acc
      xs.Nodup ∧ ∀ i : Fin n, i.val < k ∨ i ∈ acc → i ∈ xs := by
    induction k generalizing acc with
    | zero => exact ⟨nd, fun i h => h.elim (fun lt => False.elim (Nat.not_lt_zero _ lt)) id⟩
    | succ k ih =>
      let mid : Fin n := ⟨k, bound⟩
      have tail := ih (Nat.le_of_lt bound) (mid :: acc)
        (List.Pairwise.cons (fun x hx eq => Nat.not_succ_le_self k
          (Eq.subst (motive := fun y : Fin n => k.succ ≤ y.val) eq.symm (above x hx))) nd)
        (fun x hx => by
          cases hx with
          | head => exact Nat.le_refl k
          | tail _ h => exact Nat.le_trans (Nat.le_succ k) (above _ h))
      refine ⟨tail.1, fun i h => tail.2 i ?_⟩
      cases h with
      | inr hi => exact .inr (.tail _ hi)
      | inl lt =>
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
        | inl below => exact .inl below
        | inr eq => exact .inr ((Fin.ext eq : i = mid).symm ▸ List.Mem.head _)
  have range := loop n (Nat.le_refl n) [] .nil (fun _ h => nomatch h)
  exact ⟨range.1, fun i => range.2 i (.inl i.isLt)⟩

/-- With only a Boolean eligibility test on the labels, distinct eligible unit positions
can be assigned exactly when each sublist of need positions reaches enough unit positions.
Repeated occurrences count separately. On distinct lists with decidable equality,
`hall_iff_indexed_hall` identifies this condition with Hall's condition on labels. -/
theorem indexed_assignment_iff_hall (e : A → B → Bool) (needs : List A) (units : List B) :
    let edge := fun (i : Fin needs.length) (j : Fin units.length) => e (needs.get i) (units.get j)
    (∃ f : Fin needs.length → Fin units.length, (∀ i, edge i (f i) = true) ∧
      ∀ i j, f i = f j → i = j) ↔
    Hall edge (List.finRange needs.length) (List.finRange units.length) := by
  dsimp only
  have rows := finRange_nodup_and_all needs.length
  have cols := finRange_nodup_and_all units.length
  have law := assignment_iff_hall
    (e := fun i j => e (needs.get i) (units.get j)) rows.1 cols.1
  constructor
  · intro ⟨f, eligible, inj⟩
    exact law.mp ⟨⟨fun i => f i.val, fun i => cols.2 (f i.val),
      fun i => eligible i.val, fun i j eq => Subtype.ext (inj i.val j.val eq)⟩⟩
  · intro h
    obtain ⟨p⟩ := law.mpr h
    exact ⟨fun i => p.pick ⟨i, rows.2 i⟩, fun i => p.eligible ⟨i, rows.2 i⟩,
      fun i j eq => congrArg Subtype.val (p.injective ⟨i, rows.2 i⟩ ⟨j, rows.2 j⟩ eq)⟩

/-- Find an index by comparing labels, carrying the equality to the requested entry. -/
private def listedPosition [DecidableEq A] (x : A) :
    (xs : List A) → x ∈ xs → {i : Fin xs.length // xs.get i = x}
  | [], h => nomatch h
  | y :: ys, h =>
    if hit : y = x then ⟨⟨0, Nat.zero_lt_succ _⟩, hit⟩
    else
      let i := listedPosition x ys (mem_of_mem_cons_ne h (fun eq => hit eq.symm))
      ⟨i.val.succ, i.property⟩

private theorem get_injective_on_nodup : ∀ (xs : List A), xs.Nodup →
    ∀ i j : Fin xs.length, xs.get i = xs.get j → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | _ :: xs, .cons fresh _, ⟨0, _⟩, ⟨k+1, h⟩, eq =>
    False.elim (fresh _ (xs.get_mem ⟨k, Nat.lt_of_succ_lt_succ h⟩) eq)
  | _ :: xs, .cons fresh _, ⟨k+1, h⟩, ⟨0, _⟩, eq =>
    False.elim (fresh _ (xs.get_mem ⟨k, Nat.lt_of_succ_lt_succ h⟩) eq.symm)
  | _ :: xs, .cons _ nd, ⟨i+1, hi⟩, ⟨j+1, hj⟩, eq =>
    congrArg Fin.succ (get_injective_on_nodup xs nd
      ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ eq)

/-- On distinct rosters with decidable equality, reading and locating entries transport an
eligible injective assignment between labels and positions in both directions. -/
theorem assignment_iff_indexed_assignment [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {needs : List A} {units : List B} (hn : needs.Nodup) (hu : units.Nodup) :
    Nonempty (Assignment e needs units) ↔
    ∃ f : Fin needs.length → Fin units.length, (∀ i, e (needs.get i) (units.get (f i)) = true) ∧
      ∀ i j, f i = f j → i = j := by
  constructor
  · intro ⟨p⟩
    let need (i : Fin needs.length) : {x // x ∈ needs} := ⟨needs.get i, needs.get_mem i⟩
    let slot (i : Fin needs.length) := listedPosition (p.pick (need i)) units (p.available (need i))
    refine ⟨fun i => (slot i).val, ?_, ?_⟩
    · intro i
      exact (congrArg (e (needs.get i)) (slot i).property).trans (p.eligible (need i))
    · intro i j eq
      have same := ((slot i).property.symm.trans (congrArg units.get eq)).trans (slot j).property
      exact get_injective_on_nodup needs hn i j (congrArg Subtype.val (p.injective _ _ same))
  · intro ⟨f, eligible, inj⟩
    let slot (a : {x // x ∈ needs}) := listedPosition a.val needs a.property
    refine ⟨⟨fun a => units.get (f (slot a).val), fun a => units.get_mem _, ?_, ?_⟩⟩
    · intro a
      exact (congrArg (fun x => e x (units.get (f (slot a).val))) (slot a).property.symm).trans
        (eligible (slot a).val)
    · intro a b eq
      have same := inj _ _ (get_injective_on_nodup units hu _ _ eq)
      exact Subtype.ext (((slot a).property.symm.trans (congrArg needs.get same)).trans
        (slot b).property)

/-- On distinct lists with decidable equality, counting reachable labels and counting
reachable positions give equivalent Hall conditions. -/
theorem hall_iff_indexed_hall [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {needs : List A} {units : List B} (hn : needs.Nodup) (hu : units.Nodup) :
    Hall e needs units ↔ Hall (fun i j => e (needs.get i) (units.get j))
      (List.finRange needs.length) (List.finRange units.length) :=
  (assignment_iff_hall hn hu).symm.trans
    ((assignment_iff_indexed_assignment hn hu).trans (indexed_assignment_iff_hall e needs units))

/-- The slots of a single identifier, numbered from zero up to its quantity. -/
def block (a : A) (n : Nat) : List (A × Nat) :=
  (steps 0 n).map fun i => (a, i)

private theorem mem_block {a : A} {n : Nat} {p : A × Nat} :
    p ∈ block a n ↔ p.1 = a ∧ p.2 < n := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := preimage_of_mem_map (g := fun i => (a, i)) h
    exact ⟨rfl, Nat.lt_of_lt_of_le (steps_within hi) (Nat.le_of_eq (Nat.zero_add n))⟩
  · intro ⟨same, below⟩
    have inside : p.2 ∈ steps 0 n := steps_of_within (Nat.zero_le _)
      (Nat.lt_of_lt_of_le below (Nat.le_of_eq (Nat.zero_add n).symm))
    have hit : (a, p.2) ∈ block a n := mem_map_of (g := fun i => (a, i)) inside
    exact Eq.subst (motive := fun x => (x, p.2) ∈ block a n) same.symm hit

private theorem block_length (a : A) (n : Nat) : (block a n).length = n :=
  (length_map _ _).trans (steps_length 0 n)

private theorem block_nodup (a : A) (n : Nat) : (block a n).Nodup := by
  have toNodup (xs : List (A × Nat)) (hx : Distinct xs) : xs.Nodup := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      exact .cons (fun y hy same =>
        hx.1 (Eq.subst (motive := fun z => z ∈ xs) same.symm hy)) (ih hx.2)
  exact toNodup _ (distinct_map (g := fun i => (a, i))
    (fun _ _ eq => congrArg Prod.snd eq) (steps_distinct 0 n))

/-- Expand each listed identifier into its own numbered slots. -/
def tokens (ids : List A) (q : A → Nat) : List (A × Nat) :=
  ids.flatMap fun a => block a (q a)

private theorem mem_tokens {ids : List A} {q : A → Nat} {p : A × Nat} :
    p ∈ tokens ids q ↔ p.1 ∈ ids ∧ p.2 < q p.1 := by
  constructor
  · intro h
    obtain ⟨a, ha, hit⟩ := ListTests.mem_flatMap_iff.mp h
    obtain ⟨same, below⟩ := mem_block.mp hit
    exact ⟨same.symm ▸ ha, Eq.subst (motive := fun x => p.2 < q x) same.symm below⟩
  · intro ⟨ha, below⟩
    exact ListTests.mem_flatMap_iff.mpr ⟨p.1, ha, mem_block.mpr ⟨rfl, below⟩⟩

private theorem tokens_length (ids : List A) (q : A → Nat) :
    (tokens ids q).length = total ids q := by
  induction ids with
  | nil => rfl
  | cons a ids ih =>
    change (block a (q a) ++ tokens ids q).length = q a + total ids q
    exact (ListTests.length_append _ _).trans
      (((congrArg (· + (tokens ids q).length) (block_length a (q a))).trans
        (congrArg (q a + ·) ih)))

private theorem tokens_nodup {ids : List A} (q : A → Nat) (h : ids.Nodup) :
    (tokens ids q).Nodup := by
  induction ids with
  | nil => exact .nil
  | cons a ids ih =>
    cases h with
    | cons fresh rest =>
      exact nodup_append_of_apart (block_nodup a (q a)) (ih rest) fun p left right =>
        fresh p.1 (mem_tokens.mp right).1 (mem_block.mp left).1.symm

/-- A division sends each unit of a formation's need to a distinct provision slot
of a condition from which that formation is permitted to draw. -/
abbrev Division (e : A → B → Bool) (fs : List A) (cs : List B)
    (need : A → Nat) (cap : B → Nat) :=
  Assignment (fun (p : A × Nat) (q : B × Nat) => e p.1 q.1) (tokens fs need) (tokens cs cap)

/-- Each group of formations reaches conditions whose provision covers its combined need. -/
def ReachableProvision (e : A → B → Bool) (fs : List A) (cs : List B)
    (need : A → Nat) (cap : B → Nat) : Prop :=
  ∀ s : List A, s.Sublist fs → total s need ≤ total (neighbors e s cs) cap

instance decidableReachableProvision (e : A → B → Bool) (fs : List A) (cs : List B)
    (need : A → Nat) (cap : B → Nat) : Decidable (ReachableProvision e fs cs need cap) :=
  match scanSublists fs (fun s => total (neighbors e s cs) cap < total s need) with
  | .inl short => isFalse fun h => by
      obtain ⟨s, sub, lt⟩ := short
      exact Nat.not_lt_of_ge (h s sub) lt
  | .inr enough => isTrue fun s sub => Nat.le_of_not_lt (enough s sub)

/-- Counting the complete blocks of a group and taking the owners of a partial token
group translate the two families of inequalities in opposite directions. -/
private theorem token_bounds_iff_reachable_provision [DecidableEq A]
    {e : A → B → Bool} {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (hf : fs.Nodup) (hc : cs.Nodup) :
    Hall (fun (p : A × Nat) (q : B × Nat) => e p.1 q.1) (tokens fs need) (tokens cs cap) ↔
      ReachableProvision e fs cs need cap := by
  let edge := fun (p : A × Nat) (q : B × Nat) => e p.1 q.1
  have demandDistinct := tokens_nodup need hf
  have supplyDistinct := tokens_nodup cap hc
  constructor
  · intro bounds s hs
    have included : ∀ p, p ∈ tokens s need → p ∈ tokens fs need := by
      intro p hp
      have item := mem_tokens.mp hp
      exact mem_tokens.mpr ⟨hs.subset item.1, item.2⟩
    have bound := hall_of_subset bounds
      (tokens_nodup need (hs.nodup hf)) included supplyDistinct
    have cover : ∀ q, q ∈ neighbors edge (tokens s need) (tokens cs cap) →
        q ∈ tokens (neighbors e s cs) cap := by
      intro q hq
      obtain ⟨listed, p, hp, ok⟩ := mem_neighbors.mp hq
      have supply := mem_tokens.mp listed
      exact mem_tokens.mpr ⟨mem_neighbors.mpr ⟨supply.1, p.1, (mem_tokens.mp hp).1, ok⟩, supply.2⟩
    calc
      total s need = (tokens s need).length := (tokens_length s need).symm
      _ ≤ (neighbors edge (tokens s need) (tokens cs cap)).length := bound
      _ ≤ (tokens (neighbors e s cs) cap).length := length_le_of_sub
        (Flow.distinct_of_nodup ((neighbors_sublist _ _ _).nodup supplyDistinct)) cover
      _ = total (neighbors e s cs) cap := tokens_length _ _
  · intro enough r hr
    let owners := r.map Prod.fst
    let group := fs.filter fun a => owners.contains a
    have hg : group.Sublist fs := filtered_sublist _ _
    have included : ∀ p, p ∈ r → p ∈ tokens group need := by
      intro p hp
      have demand := mem_tokens.mp (hr.subset hp)
      have here : p.1 ∈ owners := ListTests.mem_map_of (f := Prod.fst) hp
      exact mem_tokens.mpr
        ⟨ListTests.mem_filter_iff.mpr ⟨demand.1, ListTests.contains_true_iff.mpr here⟩, demand.2⟩
    have cover : ∀ q, q ∈ tokens (neighbors e group cs) cap →
        q ∈ neighbors edge r (tokens cs cap) := by
      intro q hq
      obtain ⟨reachable, slot⟩ := mem_tokens.mp hq
      obtain ⟨listed, a, ha, ok⟩ := mem_neighbors.mp reachable
      have here : a ∈ owners := ListTests.contains_true_iff.mp (ListTests.mem_filter_iff.mp ha).2
      obtain ⟨p, hp, same⟩ := ListTests.mem_map_iff.mp here
      exact mem_neighbors.mpr ⟨mem_tokens.mpr ⟨listed, slot⟩, p, hp,
        Eq.subst (motive := fun x => e x q.1 = true) same.symm ok⟩
    calc
      r.length ≤ (tokens group need).length :=
        length_le_of_sub (Flow.distinct_of_nodup (hr.nodup demandDistinct)) included
      _ = total group need := tokens_length group need
      _ ≤ total (neighbors e group cs) cap := enough group hg
      _ = (tokens (neighbors e group cs) cap).length := (tokens_length _ _).symm
      _ ≤ (neighbors edge r (tokens cs cap)).length := length_le_of_sub
        (Flow.distinct_of_nodup (tokens_nodup cap ((neighbors_sublist e group cs).nodup hc))) cover

/-- When formations and conditions are each listed once, all integer demands can be
divided among eligible conditions within their provisions exactly when every group of
formations can reach enough provision for its total demand. -/
theorem division_iff_reachable_provision [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (hf : fs.Nodup) (hc : cs.Nodup) :
    Nonempty (Division e fs cs need cap) ↔ ReachableProvision e fs cs need cap :=
  (assignment_iff_hall (tokens_nodup need hf) (tokens_nodup cap hc)).trans
    (token_bounds_iff_reachable_provision hf hc)

/-- Compute the division of need tokens among provision slots when every group's
reachable provision covers its need. -/
def divisionOfReachableProvision [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (hf : fs.Nodup) (hc : cs.Nodup) (enough : ReachableProvision e fs cs need cap) :
    Division e fs cs need cap :=
  assignmentOfHall (tokens_nodup need hf) (tokens_nodup cap hc)
    ((token_bounds_iff_reachable_provision hf hc).mpr enough)

section Plans

variable {Need UnitId Form Cond : Type} {edge : Need → UnitId → Bool}
    {roster : List Need} {supply : List UnitId}

/-- One singleton leaf for each assigned unit, with an empty leaf for the empty tail. -/
private def planOfUnits : List UnitId → JointPlan (List UnitId)
  | [] => .leaf []
  | u :: us => .pair (.leaf [u]) (planOfUnits us)

private theorem draws_planOfUnits : ∀ us : List UnitId, (planOfUnits us).draws = us
  | [] => rfl
  | u :: us => congrArg (u :: ·) (draws_planOfUnits us)

/-- The plan's leaves carry units. For each listed need its assigned unit occurs among
the draws and passes that need's eligibility test. The footprints are disjoint at every split. -/
theorem exclusive_plan_of_assignment (f : Assignment edge roster supply) (hn : roster.Nodup) :
    ∃ p : JointPlan (List UnitId),
      JointPlan.Realizes ListFootprints.joint (Supports ListFootprints.support) supply p ∧
      p.draws.length = roster.length ∧ ∀ a, f.pick a ∈ p.draws ∧ edge a.val (f.pick a) = true := by
  let inside : roster ⊆ roster := fun {_} h => h
  let picked := assigned f roster inside
  refine ⟨planOfUnits picked, ListFootprints.realizes_of_supports _ _ ?_, ?_, ?_⟩
  · rw [draws_planOfUnits]
    refine ⟨assigned_nodup f roster inside hn, ?_⟩
    intro u hu
    obtain ⟨a, ha, rfl⟩ := mem_assigned f roster inside hu
    exact f.available ⟨a, ha⟩
  · rw [draws_planOfUnits]
    exact assigned_length f roster inside
  · intro a
    rw [draws_planOfUnits]
    exact ⟨pick_mem_assigned f roster inside a.property, f.eligible a⟩

/-- For one condition, headcount alone bounds the joint draw when the step takes
one unit per listed need and the listed supply fits within provision. -/
theorem withinJoint_of_headcount {L : Flow Form Cond} {t : Nat} {c : Cond}
    (count : roster.length ≤ supply.length) (drawn : L.taken t c = roster.length)
    (given : supply.length ≤ L.given t c) : L.WithinJoint t c :=
  Nat.le_trans (Nat.le_of_eq drawn) (Nat.le_trans count given)

end Plans

section ConditionPlans

variable {F C : Type} [DecidableEq C] {e : F → C → Bool} {fs : List F} {cs : List C}
    {need : F → Nat} {cap : C → Nat}

/-- The division's actual picks at condition `c`, in the order of the need tokens. -/
def drawsAt (d : Division e fs cs need cap) (c : C) : List (C × Nat) :=
  (assigned d (tokens fs need) (fun {_} h => h)).filter fun u => decide (u.1 = c)

/-- The footprint at a condition contains exactly the units picked there for eligible needs. -/
theorem mem_drawsAt (d : Division e fs cs need cap) (c : C) (u : C × Nat) :
    u ∈ drawsAt d c ↔ u.1 = c ∧ ∃ (a : F × Nat) (ha : a ∈ tokens fs need),
      d.pick ⟨a, ha⟩ = u ∧ e a.1 c = true := by
  constructor
  · intro member
    have h := ListTests.mem_filter_iff.mp member
    have tag : u.1 = c := ListTests.decide_true_iff.mp h.2
    obtain ⟨a, ha, picked⟩ := mem_assigned d (tokens fs need) (fun {_} m => m) h.1
    refine ⟨tag, a, ha, picked, ?_⟩
    exact Eq.subst (motive := fun z => e a.1 z = true) ((congrArg Prod.fst picked).trans tag)
      (d.eligible ⟨a, ha⟩)
  · intro witness
    obtain ⟨tag, a, ha, picked, _⟩ := witness
    apply ListTests.mem_filter_iff.mpr
    exact ⟨picked ▸ pick_mem_assigned d (tokens fs need) (fun {_} m => m) ha,
      ListTests.decide_true_iff.mpr tag⟩

/-- At each listed condition the division realizes a plan of exactly the distinct units
chosen there. Every leaf draw comes from a listed need whose formation may use this
condition. When the flow takes that many units and provision covers this condition's
capacity, its joint take is within provision at each listed condition. -/
theorem withinJoint_of_division {L : Flow F C} {t : Nat} (d : Division e fs cs need cap)
    (hf : fs.Nodup) (drawn : ∀ c, c ∈ cs → L.taken t c = (drawsAt d c).length)
    (given : ∀ c, c ∈ cs → cap c ≤ L.given t c) :
    ∀ c, c ∈ cs → ∃ p : JointPlan (List (C × Nat)),
      p.draws = drawsAt d c ∧
      JointPlan.Realizes ListFootprints.joint (Supports ListFootprints.support) (block c (cap c)) p ∧
      (∀ u, u ∈ p.draws ↔ u.1 = c ∧ ∃ (a : F × Nat) (ha : a ∈ tokens fs need),
        d.pick ⟨a, ha⟩ = u ∧ e a.1 c = true) ∧ L.WithinJoint t c := by
  intro c hc
  let p := planOfUnits (drawsAt d c)
  have leaves : p.draws = drawsAt d c := draws_planOfUnits _
  have realized : JointPlan.Realizes ListFootprints.joint (Supports ListFootprints.support)
      (block c (cap c)) p := by
    apply ListFootprints.realizes_of_supports
    rw [leaves]
    constructor
    · exact (filtered_sublist (fun u : C × Nat => decide (u.1 = c)) _).nodup
        (assigned_nodup d (tokens fs need) (fun {_} h => h) (tokens_nodup need hf))
    · intro u hu
      obtain ⟨tag, a, ha, picked, _⟩ := (mem_drawsAt d c u).mp hu
      have listed : u ∈ tokens cs cap := picked ▸ d.available ⟨a, ha⟩
      exact mem_block.mpr ⟨tag, Eq.subst (motive := fun z => u.2 < cap z)
        tag (mem_tokens.mp listed).2⟩
  refine ⟨p, leaves, realized, ?_, ?_⟩
  · rw [leaves]
    exact mem_drawsAt d c
  · exact Flow.withinJoint_of_plan ListFootprints.parts_within ListFootprints.parts_apart p
      realized (fun _ h => h) ((drawn c hc).trans (congrArg List.length leaves.symm))
      (Nat.le_trans (Nat.le_of_eq (block_length c (cap c))) (given c hc))

end ConditionPlans

section FormationTakes

variable {F C : Type} [DecidableEq C] {e : F → C → Bool} {fs : List F} {cs : List C}
    {need : F → Nat} {cap : C → Nat}

private theorem block_in_roster {f : F} (hf : f ∈ fs) :
    block f (need f) ⊆ tokens fs need :=
  fun {_} hp => ListTests.mem_flatMap_iff.mpr ⟨f, hf, hp⟩

private theorem tokens_in_roster {rs : List F} (sub : rs ⊆ fs) :
    tokens rs need ⊆ tokens fs need :=
  fun {_} hp => let h := mem_tokens.mp hp
                mem_tokens.mpr ⟨sub h.1, h.2⟩

/-- The number of this formation's demand tokens assigned to condition `c`. -/
def formationDraw (d : Division e fs cs need cap) (f : {a // a ∈ fs}) (c : C) : Nat :=
  ((assigned d (block f.val (need f.val)) (block_in_roster f.property)).filter
    fun u => decide (u.1 = c)).length

private theorem assigned_append {e' : A → B → Bool} {ns : List A} {us : List B}
    (d : Assignment e' ns us) (xs ys : List A) (sub : xs ++ ys ⊆ ns) :
    assigned d (xs ++ ys) sub =
      assigned d xs (fun {_} h => sub (mem_appended_left ys h)) ++
      assigned d ys (fun {_} h => sub (mem_appended_right h xs)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg (d.pick ⟨x, sub (.head _)⟩ :: ·) (ih (fun {_} h => sub (.tail x h)))

private theorem filter_at_append (p : A → Bool) (xs ys : List A) :
    (xs ++ ys).filter p = xs.filter p ++ ys.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (match p x with | true => x :: (xs ++ ys).filter p | false => (xs ++ ys).filter p) =
      (match p x with | true => x :: xs.filter p | false => xs.filter p) ++ ys.filter p
    cases p x
    · exact ih
    · exact congrArg (x :: ·) ih

private theorem formationDraw_zero (d : Division e fs cs need cap) (f : {a // a ∈ fs})
    (c : C) (barred : e f.val c = false) : formationDraw d f c = 0 := by
  let picked := assigned d (block f.val (need f.val)) (block_in_roster f.property)
  let hits := picked.filter fun u => decide (u.1 = c)
  have empty (u : C × Nat) (h : u ∈ hits) : False := by
    obtain ⟨mem, mark⟩ := ListTests.mem_filter_iff.mp h
    obtain ⟨p, hp, same⟩ := mem_assigned d _ (block_in_roster f.property) mem
    have tag := (congrArg Prod.fst same).trans (ListTests.decide_true_iff.mp mark)
    have allowed : e p.1 c = true := Eq.subst (motive := fun z => e p.1 z = true)
      tag (d.eligible ⟨p, block_in_roster f.property hp⟩)
    have own : e f.val c = true := Eq.subst (motive := fun z => e z c = true)
      (mem_block.mp hp).1 allowed
    exact Bool.noConfusion (barred.symm.trans own)
  cases eq : hits with
  | nil => exact congrArg List.length eq
  | cons u tail => exact False.elim (empty u (eq.symm ▸ List.Mem.head tail))

/-- Adding each participating formation's assigned draw recovers the footprint length at `c`. -/
theorem taken_eq_drawsAt_of_formation_takes {L : Flow F C} {t : Nat}
    (d : Division e fs cs need cap) (roster : fs = L.present t) (c : C)
    (drawn : ∀ a (ha : a ∈ fs), L.take t a c = formationDraw d ⟨a, ha⟩ c) :
    L.taken t c = (drawsAt d c).length := by
  let keep (u : C × Nat) := decide (u.1 = c)
  have sum (rs : List F) (sub : rs ⊆ fs) : total rs (fun f => L.take t f c) =
      ((assigned d (tokens rs need) (tokens_in_roster sub)).filter keep).length := by
    induction rs with
    | nil => rfl
    | cons a rs ih =>
      have present : a ∈ fs := sub (.head _)
      let rest : rs ⊆ fs := fun {_} h => sub (.tail a h)
      let front := assigned d (block a (need a)) (block_in_roster present)
      let tail := assigned d (tokens rs need) (tokens_in_roster rest)
      have picks : assigned d (tokens (a :: rs) need) (tokens_in_roster sub) = front ++ tail :=
        assigned_append d (block a (need a)) (tokens rs need) (tokens_in_roster sub)
      calc
        L.take t a c + total rs (fun f => L.take t f c) =
            (front.filter keep).length + (tail.filter keep).length :=
          (congrArg (· + total rs (fun f => L.take t f c)) (drawn a present)).trans
            (congrArg ((front.filter keep).length + ·) (ih rest))
        _ = ((front.filter keep) ++ (tail.filter keep)).length := (ListTests.length_append _ _).symm
        _ = ((front ++ tail).filter keep).length := congrArg List.length (filter_at_append _ _ _).symm
        _ = _ := congrArg (fun xs => (xs.filter keep).length) picks.symm
  exact (congrArg (fun rs => total rs (fun f => L.take t f c)) roster.symm).trans
    (sum fs (fun {_} h => h))

private theorem filter_eq_keep (p : A → Bool) : ∀ xs : List A, xs.filter p = GrammarLaws.keep p xs
  | [] => rfl
  | x :: xs => by
    change (match p x with | true => x :: xs.filter p | false => xs.filter p) =
      cond (p x) (x :: GrammarLaws.keep p xs) (GrammarLaws.keep p xs)
    cases p x
    · exact filter_eq_keep p xs
    · exact congrArg (x :: ·) (filter_eq_keep p xs)

/-- Summing a formation's draws over distinct listed conditions counts all its need tokens once. -/
theorem total_formationDraw (d : Division e fs cs need cap) (hc : cs.Nodup)
    (f : {a // a ∈ fs}) : total cs (formationDraw d f) = need f.val := by
  let picked := assigned d (block f.val (need f.val)) (block_in_roster f.property)
  let hit (c : C) (u : C × Nat) := mark (u.1 = c)
  have count (c : C) : formationDraw d f c = total picked (hit c) :=
    (congrArg List.length (filter_eq_keep (fun u : C × Nat => decide (u.1 = c)) picked)).trans
      ((GrammarLaws.length_keep _ _).trans (total_mark_eq_count (P := fun u : C × Nat => u.1 = c) picked).symm)
  have once (u : C × Nat) (hu : u ∈ picked) : total cs (fun c => hit c u) = 1 := by
    obtain ⟨p, hp, same⟩ := mem_assigned d _ (block_in_roster f.property) hu
    have avail : u ∈ tokens cs cap := same ▸ d.available ⟨p, block_in_roster f.property hp⟩
    exact Nat.le_antisymm
      (total_le_mark (P := True) (q := fun c => u.1 = c) (Flow.distinct_of_nodup hc)
        (fun _ _ _ _ ha hb => ha.symm.trans hb) (fun _ _ _ => True.intro))
      (Nat.le_trans (Nat.le_of_eq (mark_one (p := u.1 = u.1) rfl).symm)
        (le_total_of_mem (q := fun c => hit c u) (mem_tokens.mp avail).1))
  calc
    total cs (formationDraw d f) = total cs (fun c => total picked (hit c)) := total_congr count cs
    _ = total picked (fun u => total cs (fun c => hit c u)) := total_swap hit picked cs
    _ = total picked (fun _ => 1) := total_congr_on once
    _ = picked.length := total_ones picked
    _ = (block f.val (need f.val)).length := assigned_length d _ (block_in_roster f.property)
    _ = need f.val := block_length _ _

/-- When each participating formation takes exactly its assigned units and the conditions are
listed once, each condition stays within provision, forbidden takes are zero, and each
formation's combined take equals its need. -/
theorem withinJoint_and_zero_of_formation_takes {L : Flow F C} {t : Nat}
    (d : Division e fs cs need cap) (hf : fs.Nodup) (hc : cs.Nodup) (roster : fs = L.present t)
    (drawn : ∀ c, c ∈ cs → ∀ a (ha : a ∈ fs), L.take t a c = formationDraw d ⟨a, ha⟩ c)
    (given : ∀ c, c ∈ cs → cap c ≤ L.given t c) :
    (∀ c, c ∈ cs → L.WithinJoint t c ∧ ∀ a, a ∈ fs → e a c = false → L.take t a c = 0) ∧
    ∀ a, a ∈ fs → total cs (L.take t a) = need a := by
  constructor
  · have aggregate := fun c h => taken_eq_drawsAt_of_formation_takes d roster c (drawn c h)
    intro c h
    obtain ⟨_, _, _, _, within⟩ := withinJoint_of_division d hf aggregate given c h
    exact ⟨within, fun a ha barred => (drawn c h a ha).trans (formationDraw_zero d ⟨a, ha⟩ c barred)⟩
  · intro a ha
    exact (total_congr_on (fun c h => drawn c h a ha)).trans (total_formationDraw d hc ⟨a, ha⟩)

end FormationTakes

/-- If permitted takes serve each participating formation's need and the joint take at
each listed condition fits its provision, every group reaches provision for its whole need. -/
theorem reachable_provision_of_flow_takes {F C : Type} {L : Flow F C} {t : Nat}
    {fs : List F} {cs : List C} {need : F → Nat} {e : F → C → Bool}
    (hf : fs.Nodup) (roster : fs = L.present t)
    (served : ∀ a, a ∈ fs → need a ≤ total cs (L.take t a))
    (permitted : ∀ c, c ∈ cs → ∀ a, a ∈ fs → e a c = false → L.take t a c = 0)
    (within : ∀ c, c ∈ cs → L.WithinJoint t c) :
    ReachableProvision e fs cs need (L.given t) := by
  intro s hs
  let draw := fun c => total s fun a => L.take t a c
  have byCondition (ds : List C) (listed : ds ⊆ cs) :
      total ds draw ≤ total (neighbors e s ds) (L.given t) := by
    induction ds with
    | nil => exact Nat.le_refl 0
    | cons c ds ih =>
      have hc : c ∈ cs := listed (.head _)
      have tail := ih (fun {_} m => listed (.tail c m))
      change draw c + total ds draw ≤ total
        (match s.any (fun a => e a c) with
         | true => c :: neighbors e s ds
         | false => neighbors e s ds) (L.given t)
      cases reached : s.any (fun a => e a c) with
      | false =>
        have unused : draw c = 0 := total_eq_zero fun a ha =>
          permitted c hc a (hs.subset ha) (ListTests.false_iff_not.mpr fun edge =>
            Bool.noConfusion (reached.symm.trans (ListTests.any_true_iff.mpr ⟨a, ha, edge⟩)))
        exact Nat.le_trans (Nat.le_of_eq
          ((congrArg (· + total ds draw) unused).trans (Nat.zero_add _))) tail
      | true =>
        have part : draw c ≤ L.taken t c := Flow.rest_le_taken
          (Flow.distinct_of_nodup (hs.nodup hf)) (fun a ha _ => roster ▸ hs.subset ha)
        exact Nat.add_le_add (Nat.le_trans part (within c hc)) tail
  calc
    total s need ≤ total s (fun a => total cs (L.take t a)) :=
      total_le _ fun a ha => served a (hs.subset ha)
    _ = total cs draw := total_swap (L.take t) cs s
    _ ≤ total (neighbors e s cs) (L.given t) := byCondition cs (fun {_} h => h)

/-- At the given step, Hall's inequalities characterize the existence of feasible takes.
Keep the participants and gifts, and keep the takes at every other step. Each participating
formation can then receive its exact need from permitted listed conditions, with every
listed condition staying within its provision. -/
theorem feasible_flow_iff_reachable_provision {F C : Type} [DecidableEq F] [DecidableEq C]
    {L : Flow F C} {t : Nat} {fs : List F} {cs : List C} {need : F → Nat} {e : F → C → Bool}
    (hf : fs.Nodup) (hc : cs.Nodup) (roster : fs = L.present t) :
    (∃ M : Flow F C, M.present = L.present ∧ M.give = L.give ∧
      (∀ s, s ≠ t → M.take s = L.take s) ∧
      (∀ a, a ∈ fs → total cs (M.take t a) = need a) ∧
      (∀ a, a ∈ fs → ∀ c, 0 < M.take t a c → c ∈ cs ∧ e a c = true) ∧
      (∀ c, c ∈ cs → M.WithinJoint t c)) ↔ ReachableProvision e fs cs need (L.given t) := by
  constructor
  · intro ⟨M, present, gifts, _, paid, allowed, within⟩
    have barred (c : C) (_ : c ∈ cs) (a : F) (ha : a ∈ fs) (no : e a c = false) :
        M.take t a c = 0 :=
      Nat.eq_zero_of_not_pos fun pos => Bool.noConfusion (no.symm.trans (allowed a ha c pos).2)
    have bounds := reachable_provision_of_flow_takes hf (roster.trans (congrFun present t).symm)
      (fun a ha => Nat.le_of_eq (paid a ha).symm) barred within
    have same (c : C) : M.given t c = L.given t c := by
      change total (M.present t) (fun a => M.give t a c) = total (L.present t) (fun a => L.give t a c)
      rw [present, gifts]
    intro s hs
    exact Nat.le_trans (bounds s hs) (Nat.le_of_eq (total_congr same _))
  · intro enough
    let d := divisionOfReachableProvision hf hc enough
    let draw (a : F) (c : C) : Nat :=
      if ha : fs.contains a = true then
        if cs.contains c then formationDraw d ⟨a, ListTests.contains_true_iff.mp ha⟩ c else 0
      else L.take t a c
    let M : Flow F C := { L with take := fun s => if s = t then draw else L.take s }
    have atStep : M.take t = draw := if_pos rfl
    have onRoster (a : F) (ha : a ∈ fs) (c : C) :
        M.take t a c = (if cs.contains c then formationDraw d ⟨a, ha⟩ c else 0) := by
      rw [atStep]
      exact dif_pos (ListTests.contains_true_iff.mpr ha)
    have drawn (c : C) (listed : c ∈ cs) (a : F) (ha : a ∈ fs) :
        M.take t a c = formationDraw d ⟨a, ha⟩ c :=
      (onRoster a ha c).trans (if_pos (ListTests.contains_true_iff.mpr listed))
    have served := withinJoint_and_zero_of_formation_takes d hf hc (L := M) roster drawn
      (fun _ _ => Nat.le_refl _)
    refine ⟨M, rfl, rfl, fun s hs => if_neg hs, served.2, ?_, fun c h => (served.1 c h).1⟩
    intro a ha c pos
    have nonzero := Nat.ne_of_gt pos
    cases mark : cs.contains c with
    | false =>
      exact False.elim (nonzero ((onRoster a ha c).trans
        (if_neg (ListTests.false_iff_not.mp mark))))
    | true =>
      have listed := ListTests.contains_true_iff.mp mark
      refine ⟨listed, ?_⟩
      cases edge : e a c with
      | false => exact False.elim (nonzero ((served.1 c listed).2 a ha edge))
      | true => rfl

namespace Rations

def households : List Bool := [false, true]
def bags : List Bool := [false, true]
def stored (_household bag : Bool) : Bool := !bag
def released (household bag : Bool) : Bool := !bag || household

/-- Guanzi, 國蓄 73, V3M04 lines 22–26, and the two-bag model in the WT Chinese reading §E.
Two bags meet the headcount, but both households can reach only the first bag. -/
theorem enough_bags_without_assignment :
    households.length ≤ bags.length ∧ neighbors stored households bags = [false] ∧
    ¬ Nonempty (Assignment stored households bags) := by
  refine ⟨by decide, by decide, fun existsPick => ?_⟩
  exact (show ¬ Hall stored households bags by decide)
    ((assignment_iff_hall (by decide) (by decide)).1 existsPick)

/-- In the two-bag model of 國蓄 73, an unlabelled plan draws once on each bag.
A step taking two against provision of at least two meets the joint bound, while the
two households still cannot receive distinct accessible bags. -/
theorem withinJoint_without_assignment {Form Cond : Type} {L : Flow Form Cond} {t : Nat} {c : Cond}
    (drawn : L.taken t c = 2) (given : 2 ≤ L.given t c) :
    L.WithinJoint t c ∧ ¬ Nonempty (Assignment stored households bags) := by
  let p : JointPlan (List Bool) := .pair (.leaf [false]) (.leaf [true])
  have stock : Supports ListFootprints.support bags p.draws :=
    ⟨show bags.Nodup from by decide, fun _ member => member⟩
  have realized := ListFootprints.realizes_of_supports p bags stock
  exact ⟨Flow.withinJoint_of_plan (L := L) (t := t) (c := c) (avail := bags)
    ListFootprints.parts_within ListFootprints.parts_apart p realized (fun _ h => h)
    drawn given, enough_bags_without_assignment.2.2⟩

/-- Feasible variant of the 國蓄 73 example. Releasing the stored bag to the second
household lets both obtain a distinct bag. -/
theorem assignment_after_release : Nonempty (Assignment released households bags) :=
  (assignment_iff_hall (by decide) (by decide)).2 (by decide)

/-- A finite weighted variant. The first household needs two measures and its own store
holds one. Matching household names to stores and checking the total of three both pass.
Opening the second store to the first household lets the computed division give it
one measure from each store. -/
theorem restricted_store_cannot_meet_double_need :
    let need := fun h : Bool => if h then 1 else 2
    let capacity := fun c : Bool => if c then 2 else 1
    let localStore := fun h c : Bool => h == c
    let opened := fun h c : Bool => !h || c
    Hall localStore households bags ∧ total households need = total bags capacity ∧
      ¬ Nonempty (Division localStore households bags need capacity) ∧
      ∃ d : Division opened households bags need capacity,
        formationDraw d ⟨false, .head _⟩ false = 1 ∧ formationDraw d ⟨false, .head _⟩ true = 1 := by
  dsimp only
  refine ⟨by decide, rfl, fun d => ?_, ?_⟩
  · have pass := (division_iff_reachable_provision (by decide) (by decide)).mp d
    exact (show ¬ ReachableProvision (fun h c : Bool => h == c) households bags
      (fun h => if h then 1 else 2) (fun c => if c then 2 else 1) by decide) pass
  · let d : Division (fun h c : Bool => !h || c) households bags
        (fun h => if h then 1 else 2) (fun c => if c then 2 else 1) :=
      divisionOfReachableProvision (by decide) (by decide) (by decide)
    exact ⟨d, rfl, rfl⟩

end Rations

namespace CrewDays

inductive Day where
  | monday | tuesday | wednesday
  deriving DecidableEq

def fields : List Nat := [0, 1, 2]
def days : List Day := [.monday, .tuesday, .wednesday]

def workable (field : Nat) (day : Day) : Bool :=
  Day.casesOn (motive := fun _ => Bool) day
    (Nat.beq field 2)  -- Monday
    (Nat.ble field 1)  -- Tuesday
    (Nat.beq field 2)  -- Wednesday

def extended (field : Nat) (day : Day) : Bool :=
  Day.casesOn (motive := fun _ => Bool) day
    (Nat.beq field 1 || workable field .monday)
    (workable field .tuesday) (workable field .wednesday)

/-- Erickson, Huatta field study (1988), §6.2.1.1, pp. 317–318. In the WT reading's
three-field model (§E), each field reaches a day and together they reach every day.
The first two fields can use Tuesday only, so a joint assignment is impossible. -/
theorem each_field_has_day_without_assignment :
    fields.length ≤ days.length ∧ (∀ a, a ∈ fields → ∃ d, d ∈ days ∧ workable a d = true) ∧
    neighbors workable fields days = days ∧ neighbors workable [0, 1] days = [.tuesday] ∧
    ¬ Nonempty (Assignment workable fields days) := by
  refine ⟨by decide, by decide, by decide, by decide, fun existsPick => ?_⟩
  exact (show ¬ Hall workable fields days by decide)
    ((assignment_iff_hall (by decide) (by decide)).1 existsPick)

/-- Feasible variant of the model of seasonal competition for reciprocal work
in Erickson (1988), §6.2.1.1. Allowing the second field on Monday frees Tuesday for
the first and leaves Wednesday for the third. -/
theorem assignment_after_monday_opens : Nonempty (Assignment extended fields days) :=
  (assignment_iff_hall (by decide) (by decide)).2 (by decide)

end CrewDays

/-- Repeating a need counts it twice in Hall's test. A map on its value assigns it once. -/
theorem repeated_need_can_fail_hall :
    Nonempty (Assignment (fun _ _ : Unit => true) [(), ()] [()]) ∧
      ¬ Hall (fun _ _ : Unit => true) [(), ()] [()] := by
  refine ⟨⟨{
    pick := fun _ => ()
    available := fun _ => .head _
    eligible := fun _ => rfl
    injective := fun _ _ _ => Subtype.ext (Subsingleton.elim _ _)
  }⟩, by decide⟩

/-- Repeating a unit counts it twice in Hall's test. Both needs still draw on the same unit. -/
theorem repeated_unit_can_pass_hall :
    Hall (fun (_ : Bool) (_ : Unit) => true) [false, true] [(), ()] ∧
      ¬ Nonempty (Assignment (fun (_ : Bool) (_ : Unit) => true) [false, true] [(), ()]) := by
  refine ⟨by decide, fun ⟨f⟩ => ?_⟩
  let a : {x // x ∈ [false, true]} := ⟨false, .head _⟩
  let b : {x // x ∈ [false, true]} := ⟨true, .tail _ (.head _)⟩
  have same : a = b := f.injective a b (Subsingleton.elim _ _)
  exact Bool.noConfusion (show false = true from congrArg Subtype.val same)

end DivisionAcrossConditions
end Becoming
