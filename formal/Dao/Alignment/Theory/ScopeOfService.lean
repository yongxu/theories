import Dao.Alignment.Theory.Retry
import Dao.Core.Kernel.Arithmetic

set_option autoImplicit false
set_option genInjectivity false

/-!
# What changed when a later arrival began to count?

**Main theorem.** `scopeIff`: Over windows of at least two days, two service scopes accept the same dispatch tables if and only if they agree on every start-port pair.

One dispatch per day to one of two ports. A request stays at that port.
The test is per possible request, with no competition for capacity. In
Retry this is the special case of the same two labels on every day.
Time is zero-based and unbounded. A finite week tests only full windows.

The effective scope of a guarantee is the set of (start, port) pairs
that may count. It can change either because an agent cares about a new
party or because its picture of what can happen has changed.
-/

namespace Dao.Alignment.Theory.ScopeOfService

open Dao.Core.Kernel.Arithmetic

abbrev Table := Nat → Bool
abbrev Scope := Nat → Bool → Prop

def hit (d : Nat) (p : Table) (s : Nat) (b : Bool) : Prop :=
  ∃ t, s ≤ t ∧ t < s + d ∧ p t = b

def accepts (d : Nat) (C : Scope) (p : Table) : Prop :=
  ∀ s b, C s b → hit d p s b

private def alternate (b : Bool) : Table
  | 0 => b
  | t + 1 => !(alternate b t)

private theorem opposite (x b : Bool) : x ≠ b → (!x) = b := by
  cases x <;> cases b <;> intro h <;> first | rfl | exact (h rfl).elim

private theorem nextTwo {d : Nat} (days : 2 ≤ d) (p : Table) (s : Nat)
    (flip : p (s + 1) = !(p s)) (b : Bool) : hit d p s b := by
  have enough : s + 1 < s + d := Nat.add_le_add_left days s
  by_cases eq : p s = b
  · exact ⟨s, Nat.le_refl _, Nat.lt_trans (Nat.lt_succ_self _) enough, eq⟩
  · exact ⟨s+1, Nat.le_succ _, enough, flip.trans (opposite _ _ eq)⟩

/-- Skip exactly one request, the one at port b on the first day.
After d dispatches the route alternates, starting with b. -/
private def firstGap (d : Nat) (b : Bool) (t : Nat) :=
  if t < d then !b else alternate b (t - d)

private theorem firstGapSpec {d : Nat} (days : 2 ≤ d) (b : Bool) (s : Nat) (a : Bool) :
    hit d (firstGap d b) s a ↔ s ≠ 0 ∨ a ≠ b := by
  constructor
  · rintro ⟨t, _, lt, eq⟩
    by_cases zero : s = 0
    · apply Or.inr
      intro same
      rw [zero, Nat.zero_add] at lt
      have no : (!b) ≠ b := by cases b <;> intro h <;> cases h
      exact no ((if_pos lt).symm.trans (eq.trans same))
    · exact Or.inl zero
  · intro diff
    by_cases early : s < d
    · by_cases same : a = b
      · have pos : 0 < s := Nat.pos_of_ne_zero (diff.resolve_right (fun h => h same))
        have later : d < s + d := by
          have h := Nat.add_lt_add_right pos d
          rw [Nat.zero_add] at h
          exact h
        refine ⟨d, Nat.le_of_lt early, later, ?_⟩
        rw [firstGap, if_neg (Nat.lt_irrefl d), Nat.sub_self]
        exact same.symm
      · refine ⟨s, Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) days), ?_⟩
        exact (if_pos early).trans (opposite _ _ (Ne.symm same))
    · apply nextTwo days
      have late := Nat.le_of_not_lt early
      obtain ⟨k, sum⟩ := existsAddOfLe late
      have sub : s+1-d = (s-d)+1 := by
        rw [sum, Nat.add_right_comm k d 1, addSubCancel, addSubCancel]
      rw [firstGap, if_neg (Nat.not_lt_of_ge (Nat.le_succ_of_le late)),
        firstGap, if_neg early, sub]
      rfl

/-- Put a dispatch opposite the old first one immediately before the table.
No earlier window fails when we move the gap one day to the right. -/
private def shift (p : Table) : Table
  | 0 => !(p 0)
  | s + 1 => p s

private theorem laterHit (p : Table) (d s : Nat) (b : Bool) :
    hit d (shift p) (s+1) b ↔ hit d p s b := by
  rw [hit, Nat.succ_add]
  constructor
  · rintro ⟨t, le, lt, eq⟩
    cases t with
    | zero => exact False.elim (Nat.not_lt_zero _ le)
    | succ t => exact ⟨t, Nat.le_of_succ_le_succ le, Nat.lt_of_succ_lt_succ lt, eq⟩
  · rintro ⟨t, le, lt, eq⟩
    exact ⟨t+1, Nat.succ_le_succ le, Nat.succ_lt_succ lt, eq⟩

def gap (d : Nat) (b : Bool) : Nat → Table
  | 0 => firstGap d b
  | m+1 => shift (gap d b m)

/-- One route serves every possible arrival within d days except the
specified joint case. It is independent of the scope being tested. -/
theorem gapSpec {d : Nat} (days : 2 ≤ d) (b : Bool) (m s : Nat) (a : Bool) :
    hit d (gap d b m) s a ↔ s ≠ m ∨ a ≠ b := by
  induction m generalizing s with
  | zero => exact firstGapSpec days b s a
  | succ m ih =>
    cases s with
    | zero =>
      refine ⟨fun _ => .inl (fun eq => Nat.noConfusion eq), fun _ => ?_⟩
      apply nextTwo days
      change gap d b m 0 = !(!(gap d b m 0))
      cases gap d b m 0 <;> rfl
    | succ s =>
      refine (laterHit (gap d b m) d s a).trans ((ih s).trans ?_)
      exact ⟨fun h => h.imp_left fun ne eq => ne (Nat.succ.inj eq),
        fun h => h.imp_left fun ne eq => ne (congrArg Nat.succ eq)⟩

variable {d : Nat}

/-- Acceptance of this route is a negative test for a single joint case.
This avoids any decidability assumption on the scope. -/
theorem probe (days : 2 ≤ d) (C : Scope) (m : Nat) (b : Bool) :
    accepts d C (gap d b m) ↔ ¬ C m b := by
  constructor
  · intro ok member
    rcases (gapSpec days b m m b).mp (ok m b member) with h | h <;> exact h rfl
  · intro notIn s a member
    apply (gapSpec days b m s a).mpr
    by_cases st : s = m
    · exact Or.inr fun eq => notIn (st ▸ eq ▸ member)
    · exact Or.inl st

/-- The freedom to *try* a particular route matters. Marking all arrivals
except one as mandatory requires a test that isolates that one case. -/
def isolates (d : Nat) (p : Table) (m : Nat) (b : Bool) : Prop :=
  ¬ hit d p m b ∧ ∀ s a, s ≠ m ∨ a ≠ b → hit d p s a

def separates (d : Nat) (allowed : Table → Prop) : Prop :=
  ∀ C D : Scope, ∀ m b, ¬ C m b → D m b →
    ∃ p, allowed p ∧ accepts d C p ∧ ¬ accepts d D p

/-- Exact requirement on any restricted set of trials, with no cardinality
or computability hypothesis. One witness per joint case is also sufficient. -/
theorem separatesIff (allowed : Table → Prop) :
    separates d allowed ↔ ∀ m b, ∃ p, allowed p ∧ isolates d p m b := by
  constructor
  · intro detects m b
    let C : Scope := fun s a => s ≠ m ∨ a ≠ b
    let D : Scope := fun s a => s = m ∧ a = b
    have missing : ¬ C m b := fun h => h.elim (fun ne => ne rfl) (fun ne => ne rfl)
    obtain ⟨p, avail, ok, bad⟩ := detects C D m b missing ⟨rfl, rfl⟩
    exact ⟨p, avail, fun h => bad fun _ _ ⟨st, eq⟩ => st.symm ▸ eq.symm ▸ h, ok⟩
  · intro tests C D m b missing member
    obtain ⟨p, avail, no, rest⟩ := tests m b
    refine ⟨p, avail, fun s a h => rest s a ?_, fun ok => no (ok m b member)⟩
    by_cases st : s = m
    · exact Or.inr fun eq => missing (st ▸ eq ▸ h)
    · exact Or.inl st

theorem complete (days : 2 ≤ d) : separates d (fun _ => True) := by
  apply (separatesIff _).mpr
  intro m b
  exact ⟨gap d b m, True.intro, fun h => ((gapSpec days b m m b).mp h).elim
    (fun ne => ne rfl) (fun ne => ne rfl), fun s a => (gapSpec days b m s a).mpr⟩

theorem oneDayFails : ¬ separates 1 (fun _ => True) := by
  intro h
  obtain ⟨p, _, _, rest⟩ := (separatesIff _).mp h 1 true
  have forced (a : Bool) : p 0 = a := by
    obtain ⟨t, _, lt, eq⟩ := rest 0 a (.inl (fun no => Nat.noConfusion no))
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)) ▸ eq
  exact Bool.noConfusion ((forced false).symm.trans (forced true))

/-- The same inclusion and exclusion decisions on every route pin down the
effective scope. The origin of the inclusion is a different question. -/
theorem scopeIff (days : 2 ≤ d) (C D : Scope)
    [∀ s b, Decidable (C s b)] [∀ s b, Decidable (D s b)] :
    (∀ p, accepts d C p ↔ accepts d D p) ↔ ∀ s b, C s b ↔ D s b := by
  constructor
  · intro same s b
    have iff := (probe days C s b).symm.trans
      ((same (gap d b s)).trans (probe days D s b))
    constructor
    · intro c
      by_cases h : D s b
      · exact h
      · exact (iff.mpr h c).elim
    · intro v
      by_cases h : C s b
      · exact h
      · exact (iff.mp h v).elim
  · intro same p
    exact ⟨fun ok s b v => ok s b ((same s b).mpr v),
           fun ok s b c => ok s b ((same s b).mp c)⟩

/-- Record one additional joint case. -/
def add (C : Scope) (m : Nat) (b : Bool) : Scope :=
  fun s a => C s a ∨ (s = m ∧ a = b)

/-- A case can change some verdict iff it was not already covered. -/
theorem changesIff (days : 2 ≤ d) (C : Scope) (m : Nat) (b : Bool) :
    (∃ p, accepts d C p ∧ ¬ accepts d (add C m b) p) ↔ ¬ C m b := by
  constructor
  · rintro ⟨p, ok, bad⟩ member
    apply bad
    rintro s a (h | ⟨rfl, rfl⟩)
    · exact ok s a h
    · exact ok _ _ member
  · intro missing
    have fresh : add C m b m b := .inr ⟨rfl, rfl⟩
    exact ⟨_, (probe days C m b).mpr missing, fun ok =>
      (probe days (add C m b) m b).mp ok fresh⟩

/-- Each live world has exactly ONE personal request. There need be no
world in which several arrivals at once are one's own. The timetable
must be chosen before learning which world it is. -/
def own {W : Type} (possible : W → Prop) (mine : W → Nat × Bool) : Scope :=
  fun s a => ∃ w, possible w ∧ mine w = (s,a)

theorem onlyMine {W : Type} (possible : W → Prop) (mine : W → Nat × Bool) (p : Table) :
    (∀ w, possible w → hit d p (mine w).1 (mine w).2) ↔
      accepts d (own possible mine) p := by
  constructor
  · rintro ok s a ⟨w, live, eq⟩
    have served := ok w live
    rw [eq] at served
    exact served
  · exact fun ok w live => ok _ _ ⟨w, live, rfl⟩

def everyone : Scope := fun _ _ => True

theorem onlyMineIff {W : Type} (days : 2 ≤ d) (possible : W → Prop)
    (mine : W → Nat × Bool) [∀ s b, Decidable (own possible mine s b)] :
    (∀ p, (∀ w, possible w → hit d p (mine w).1 (mine w).2) ↔ accepts d everyone p) ↔
      ∀ s b, ∃ w, possible w ∧ mine w = (s,b) := by
  letI : ∀ s b, Decidable (everyone s b) := fun _ _ => .isTrue True.intro
  constructor
  · intro h s b
    have same (p : Table) := (onlyMine (d := d) possible mine p).symm.trans (h p)
    exact ((scopeIff days _ _).mp same s b).mpr True.intro
  · intro covered p
    exact (onlyMine possible mine p).trans
      ⟨fun ok s b _ => ok _ _ (covered s b), fun ok s b _ => ok _ _ True.intro⟩

/-- A case needs both to be considered possible and to matter under the
standard being used. Neither is inferred from an actual choice here. -/
def effective (possible matters : Scope) : Scope := fun s b => possible s b ∧ matters s b

/-- Any history of changing effective scopes has two factorizations, even
if the observer can ask for a verdict on *every* timetable, at every time.
One holds the standard fixed, the other holds the facts fixed. -/
theorem twoReadings {H : Type} (observed : H → Scope) (h : H) (p : Table) :
    accepts d (effective (observed h) everyone) p ↔
    accepts d (effective everyone (observed h)) p :=
  ⟨fun ok s b v => ok s b ⟨v.2, True.intro⟩,
   fun ok s b v => ok s b ⟨True.intro, v.1⟩⟩

/-- The same route can be offered with the relevant facts held fixed.
When the joint case is known possible in both assessments, changing from
acceptance to rejection of this route detects its admission to the standard.
The positive conclusion uses decidable membership in the new scope. -/
theorem holdFacts (days : 2 ≤ d) (known old new : Scope) (m : Nat) (b : Bool)
    (live : known m b) [Decidable (new m b)] :
    (accepts d (effective known old) (gap d b m) ∧
      ¬ accepts d (effective known new) (gap d b m)) ↔
      ¬ old m b ∧ new m b := by
  have past := probe days (effective known old) m b
  have now := probe days (effective known new) m b
  constructor
  · rintro ⟨yes, no⟩
    refine ⟨fun h => past.mp yes ⟨live, h⟩, ?_⟩
    by_cases h : new m b
    · exact h
    · exact (no (now.mpr fun v => h v.2)).elim
  · exact fun h => ⟨past.mpr fun v => h.1 v.2, fun ok => now.mp ok ⟨live, h.2⟩⟩

/-- Reuse the scheduler that passed the first request and left the next
one behind. Day zero is the first dispatch. -/
def original (s : Nat) : Bool :=
  Retry.retry [] (List.replicate s (false,true)) false true

def opening : Scope := fun s _ => s = 0

theorem originalRejudged :
    accepts 2 opening original ∧ ¬ accepts 2 (add opening 1 false) original ∧
    accepts 2 everyone (alternate false) := by
  have east : original 0 = false := Retry.secondRequest.1
  have west (s : Nat) : original (s+1) = true := Retry.secondRequest.2.1 s
  refine ⟨?_, ?_, fun s b _ => nextTwo (Nat.le_refl _) _ _ rfl _⟩
  · intro s a h
    change s = 0 at h
    subst s
    exact nextTwo (Nat.le_refl _) _ _ ((west 0).trans (congrArg (!·) east.symm)) a
  · intro ok
    obtain ⟨t, le, _, atEast⟩ := ok 1 false (.inr ⟨rfl, rfl⟩)
    cases t with
    | zero => exact Nat.not_lt_zero _ le
    | succ t => exact Bool.noConfusion (atEast.symm.trans (west t))

end Dao.Alignment.Theory.ScopeOfService
