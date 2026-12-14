import Dao.Core.Unfolding
import Dao.Core.CausalPosetAndFeedback

set_option autoImplicit false

/-!
Process-level mother criterion for locally ordered causal event nets (`ProcessOrder`):

For an arbitrary `Dao.Core.Unfolding.Process S A` and fixed initial state `s : S`, without
redistribution laws, coordinates, conservation, or determinism, events are indexed as
`(a, k) : A × Nat` (the `(k + 1)`-st occurrence of action `a`), and readiness is read from
`Enabled proc t a` at the actual end-state `t` of each finite reachable trace `Trace proc s w t`.

This module depends only on `Dao.Core.Unfolding` and `Dao.Core.CausalPosetAndFeedback` (and also
hosts the generic list/order helpers in `namespace Redistribution` for downstream compatibility):

1. `Frontier proc s P` characterizes the actual next enabled event across all reachable traces.
2. `Persistent proc s` states that pointwise larger action counts with the same target count
   preserve `Enabled` (covering distinct paths and nondeterministic end-states with equal counts).
3. Even when `MeetClosed` fails (disjunctive alternatives, e.g. `2, 1, 2`), every enabling prefix
   dominates at least one multiset-minimal enabling history `MinimalHistory proc s f u`. Allowing
   alternative minimal histories (`DisjunctiveFrontier proc s`, a mathematical relation rather than
   an effective enumeration) characterizes `Persistent proc s` exactly without requiring
   `MeetClosed`.
4. Under `Persistent proc s`, `MeetClosed proc s` is equivalent to `UniqueMinimalSupport proc s`
   (all minimal histories of an event share the same action-count multiset), and a locally ordered
   `CausalEventNet (A × Nat)` satisfying `Frontier proc s net.prec` exists iff
   `Persistent proc s ∧ MeetClosed proc s`:
   - Necessity uses `Redistribution.keepCommon` (`keepCommon_count`, `keepCommon_snoc`) along the
     original trace to obtain a legal common subsequence.
   - Sufficiency constructs the canonical strict partial order `causalNet proc s` (explicitly
     guarding impossible events by `Possible` so irreflexivity and transitivity hold without
     vacuity) and derives `Frontier` directly from `Persistent` and `UniqueMinimalSupport`.

The bridge `persistent_imp_reads_all` and the redistribution specialization live in
`EventDependency.lean` and `Intersection.lean` respectively.
-/

namespace Redistribution

/-- Strict same-action occurrence order: earlier occurrences of an action precede later ones. -/
def LocalOrder {V : Type} (P : V × Nat → V × Nat → Prop) : Prop :=
  ∀ (p : V) (i j : Nat), i < j → P (p, i) (p, j)

section ListHelpers
variable {V : Type} [DecidableEq V]

theorem count_snoc (w : List V) (a p : V) :
    (w ++ [a]).count p = w.count p + if a = p then 1 else 0 := by
  rw [List.count_append]
  by_cases h : a = p
  · subst h
    simp
  · simp [h]

/-- Keep from `w` exactly those occurrences `(a, k)` that also appear in `v` (`k < v.count a`),
preserving their order in `w`. -/
def keepCommon : List V → List V → List V
  | [], _ => []
  | a :: ws, v => if a ∈ v then a :: keepCommon ws (v.erase a) else keepCommon ws v

theorem keepCommon_sublist (w v : List V) : (keepCommon w v).Sublist w := by
  induction w generalizing v with
  | nil => exact .slnil
  | cons a ws ih =>
    unfold keepCommon
    split
    · exact .cons_cons a (ih _)
    · exact .cons a (ih _)

theorem keepCommon_count (w v : List V) (p : V) :
    (keepCommon w v).count p = min (w.count p) (v.count p) := by
  induction w generalizing v with
  | nil => simp [keepCommon]
  | cons a ws ih =>
    unfold keepCommon
    by_cases hmem : a ∈ v
    · rw [if_pos hmem]
      by_cases hap : a = p
      · subst hap
        rw [List.count_cons_self, List.count_cons_self, ih, List.count_erase_self]
        have hpos : 0 < v.count a := List.count_pos_iff.mpr hmem
        omega
      · rw [List.count_cons_of_ne hap, List.count_cons_of_ne hap, ih,
          List.count_erase_of_ne (fun h => hap h.symm)]
    · rw [if_neg hmem]
      by_cases hap : a = p
      · subst hap
        have hzero : v.count a = 0 := List.count_eq_zero.mpr hmem
        rw [ih, hzero]
        omega
      · rw [List.count_cons_of_ne hap, ih]

theorem keepCommon_snoc (w v : List V) (a : V) :
    keepCommon (w ++ [a]) v =
      if w.count a < v.count a then keepCommon w v ++ [a] else keepCommon w v := by
  induction w generalizing v with
  | nil =>
    simp only [List.nil_append, keepCommon, List.count_nil]
    by_cases hmem : a ∈ v
    · rw [if_pos hmem, if_pos (List.count_pos_iff.mpr hmem)]
    · rw [if_neg hmem, if_neg (mt List.count_pos_iff.mp hmem)]
  | cons b ws ih =>
    simp only [List.cons_append, keepCommon]
    by_cases hmem : b ∈ v
    · rw [if_pos hmem, if_pos hmem, ih (v.erase b)]
      have hiff : ws.count a < (v.erase b).count a ↔ (b :: ws).count a < v.count a := by
        by_cases hba : b = a
        · subst hba
          rw [List.count_cons_self, List.count_erase_self]
          have hpos : 0 < v.count b := List.count_pos_iff.mpr hmem
          omega
        · rw [List.count_cons_of_ne hba, List.count_erase_of_ne (fun h => hba h.symm)]
      by_cases hlt : ws.count a < (v.erase b).count a
      · rw [if_pos hlt, if_pos (hiff.mp hlt), List.cons_append]
      · rw [if_neg hlt, if_neg (mt hiff.mpr hlt)]
    · rw [if_neg hmem, if_neg hmem, ih v]
      have hiff : ws.count a < v.count a ↔ (b :: ws).count a < v.count a := by
        by_cases hba : b = a
        · subst hba
          have hzero : v.count b = 0 := List.count_eq_zero.mpr hmem
          omega
        · rw [List.count_cons_of_ne hba]
      by_cases hlt : ws.count a < v.count a
      · rw [if_pos hlt, if_pos (hiff.mp hlt)]
      · rw [if_neg hlt, if_neg (mt hiff.mpr hlt)]

end ListHelpers
end Redistribution

namespace ProcessOrder
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback

section Generic
variable {S A : Type} [DecidableEq A]

/-! ## 1. Core process-level definitions -/

/-- Event `f = (a, k)` is actually possible from `s`: some reachable finite trace has `k`
prior occurrences of `a` and ends in a state where `a` is `Enabled`. -/
def Possible (proc : Process S A) (s : S) (f : A × Nat) : Prop :=
  ∃ (w : List A) (t : S),
    Trace proc s w t ∧ w.count f.1 = f.2 ∧ Enabled proc t f.1

/-- Event `e` is necessary for `f`: in every reachable finite trace ending in a state where
`f` is enabled as the next occurrence of `f.1`, `e` has already occurred. -/
def Necessary (proc : Process S A) (s : S) (e f : A × Nat) : Prop :=
  ∀ (w : List A) (t : S),
    Trace proc s w t → w.count f.1 = f.2 → Enabled proc t f.1 →
    e.2 < w.count e.1

/-- Exact next-event frontier reading across all reachable finite traces and their actual
end-states: `f = (a, k)` is the next enabled occurrence at `a` after `(w, t)` iff `f` is
`Possible`, has not yet occurred in `w`, and all of its `P`-predecessors have occurred in `w`. -/
def Frontier (proc : Process S A) (s : S) (P : A × Nat → A × Nat → Prop) : Prop :=
  ∀ (f : A × Nat) (w : List A) (t : S),
    Trace proc s w t →
    ((w.count f.1 = f.2 ∧ Enabled proc t f.1) ↔
      (Possible proc s f ∧ ¬ (f.2 < w.count f.1) ∧ ∀ e, P e f → e.2 < w.count e.1))

/-- Reachable action-count multisets from `s` are closed under pointwise minimum. -/
def MeetClosed (proc : Process S A) (s : S) : Prop :=
  ∀ (w v : List A) (t u : S),
    Trace proc s w t →
    Trace proc s v u →
    ∃ (z : List A) (r : S),
      Trace proc s z r ∧ ∀ p, z.count p = min (w.count p) (v.count p)

/-- Persistence across reachable prefixes: whenever one reachable prefix has pointwise no
greater action counts than another and the same count at `q`, `Enabled` at `q` transfers from
the first end-state to the second (including distinct paths or end-states with equal counts). -/
def Persistent (proc : Process S A) (s : S) : Prop :=
  ∀ (w v : List A) (t u : S) (q : A),
    Trace proc s w t →
    Trace proc s v u →
    w.count q = v.count q →
    (∀ p, w.count p ≤ v.count p) →
    Enabled proc t q →
    Enabled proc u q

/-! ## 2. Prefix extraction and necessity (`Frontier → Persistent ∧ MeetClosed`) -/

/-- From any reachable trace in which event `e` has occurred, extract the legal prefix
immediately before `e`, where `e` is `Enabled` at the actual boundary state. -/
theorem prefix_before_event {proc : Process S A} {s t : S} {w : List A} {e : A × Nat}
    (hw : Trace proc s w t) (hocc : e.2 < w.count e.1) :
    ∃ (u : List A) (r : S),
      Trace proc s u r ∧ u.count e.1 = e.2 ∧ Enabled proc r e.1 ∧
        ∀ p, u.count p ≤ w.count p := by
  rw [← List.reverse_reverse w] at hw hocc ⊢
  generalize w.reverse = rv at hw hocc ⊢
  induction rv generalizing t with
  | nil => simp at hocc
  | cons a rv ih =>
    rw [List.reverse_cons] at hw hocc ⊢
    obtain ⟨m, hpre, hlast⟩ := traceAppendIff.mp hw
    have hstep : proc.step m a t := traceSingletonIff.mp hlast
    by_cases hlt : e.2 < rv.reverse.count e.1
    · obtain ⟨u, r, hu, hcnt, hen, hle⟩ := ih hpre hlt
      exact ⟨u, r, hu, hcnt, hen, fun p =>
        Nat.le_trans (hle p) (by rw [Redistribution.count_snoc]; split <;> omega)⟩
    · rw [Redistribution.count_snoc] at hocc
      by_cases hae : a = e.1
      · subst hae
        rw [if_pos rfl] at hocc
        exact ⟨rv.reverse, m, hpre, by omega, ⟨t, hstep⟩,
          fun p => by rw [Redistribution.count_snoc]; split <;> omega⟩
      · rw [if_neg hae] at hocc
        omega

theorem frontier_imp_persistent {proc : Process S A} {s : S}
    {P : A × Nat → A × Nat → Prop} (hF : Frontier proc s P) :
    Persistent proc s := by
  intro w v t u q hw hv hcnt hle hen
  obtain ⟨hPoss, _, hall⟩ := (hF (q, w.count q) w t hw).mp ⟨rfl, hen⟩
  have hvu := (hF (q, w.count q) v u hv).mpr
    ⟨hPoss, by dsimp only; omega, fun e hPe => Nat.lt_of_lt_of_le (hall e hPe) (hle e.1)⟩
  exact hvu.2

/-- Under `Frontier proc s P`, keeping from a legal trace `w` the occurrences that also appear
in another legal trace `v` yields a legal subsequence `keepCommon w v`. -/
theorem keepCommon_trace_of_frontier {proc : Process S A} {s t u : S} {w v : List A}
    {P : A × Nat → A × Nat → Prop} (hF : Frontier proc s P)
    (hw : Trace proc s w t) (hv : Trace proc s v u) :
    ∃ r, Trace proc s (Redistribution.keepCommon w v) r := by
  rw [← List.reverse_reverse w] at hw ⊢
  generalize w.reverse = rv at hw ⊢
  induction rv generalizing t with
  | nil => exact ⟨s, .nil s⟩
  | cons a rv ih =>
    rw [List.reverse_cons] at hw ⊢
    obtain ⟨m, hw', hlast⟩ := traceAppendIff.mp hw
    have hstep : proc.step m a t := traceSingletonIff.mp hlast
    obtain ⟨r', hz'⟩ := ih hw'
    rw [Redistribution.keepCommon_snoc]
    by_cases hlt : rv.reverse.count a < v.count a
    · rw [if_pos hlt]
      have hcntz : (Redistribution.keepCommon rv.reverse v).count a = rv.reverse.count a := by
        rw [Redistribution.keepCommon_count]
        omega
      obtain ⟨hPoss, _, hall_w⟩ := (hF (a, rv.reverse.count a) rv.reverse m hw').mp ⟨rfl, ⟨t, hstep⟩⟩
      obtain ⟨v', u', hv', hcntv', henv', hlev'⟩ :=
        prefix_before_event hv (e := (a, rv.reverse.count a)) hlt
      obtain ⟨_, _, hall_v'⟩ := (hF (a, rv.reverse.count a) v' u' hv').mp ⟨hcntv', henv'⟩
      have hall_z : ∀ e, P e (a, rv.reverse.count a) →
          e.2 < (Redistribution.keepCommon rv.reverse v).count e.1 := by
        intro e hPe
        rw [Redistribution.keepCommon_count]
        have h1 : e.2 < rv.reverse.count e.1 := hall_w e hPe
        have h2 : e.2 < v.count e.1 := Nat.lt_of_lt_of_le (hall_v' e hPe) (hlev' e.1)
        omega
      obtain ⟨_, ⟨r, hstep'⟩⟩ :=
        (hF (a, rv.reverse.count a) _ r' hz').mpr ⟨hPoss, by dsimp only; omega, hall_z⟩
      exact ⟨r, traceAppendIff.mpr ⟨r', hz', traceSingletonIff.mpr hstep'⟩⟩
    · rw [if_neg hlt]
      exact ⟨r', hz'⟩

theorem frontier_imp_meetClosed {proc : Process S A} {s : S}
    {P : A × Nat → A × Nat → Prop} (hF : Frontier proc s P) :
    MeetClosed proc s := fun w v _ _ hw hv =>
  let ⟨r, hr⟩ := keepCommon_trace_of_frontier hF hw hv
  ⟨Redistribution.keepCommon w v, r, hr, Redistribution.keepCommon_count w v⟩

/-! ## 3. Minimal enabling histories and disjunctive reading (without `MeetClosed`) -/

private theorem exists_min_nat_le {P : Nat → Prop} :
    ∀ n, (∃ k, k ≤ n ∧ P k) → ∃ k, P k ∧ ∀ m, m < k → ¬ P m
  | 0, ⟨k, hk, hPk⟩ =>
    ⟨0, Nat.eq_zero_of_le_zero hk ▸ hPk, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
  | n + 1, ⟨k, hk, hPk⟩ => by
    by_cases h : ∃ j, j ≤ n ∧ P j
    · exact exists_min_nat_le n h
    · have hkeq : k = n + 1 := by
        have hnot : ¬ k ≤ n := fun hle => h ⟨k, hle, hPk⟩
        omega
      exact ⟨n + 1, hkeq ▸ hPk, fun m hm hPm => h ⟨m, Nat.le_of_lt_succ hm, hPm⟩⟩

private theorem length_le_of_count_le :
    ∀ {xs ys : List A}, (∀ p, xs.count p ≤ ys.count p) → xs.length ≤ ys.length
  | [], _, _ => Nat.zero_le _
  | a :: xs, ys, hle => by
    have hpos : 0 < ys.count a := by
      have ha := hle a
      rw [List.count_cons_self] at ha
      omega
    have hmem : a ∈ ys := List.count_pos_iff.mp hpos
    have hsub : ∀ p, xs.count p ≤ (ys.erase a).count p := by
      intro p
      have hp := hle p
      by_cases hpa : p = a
      · subst hpa
        rw [List.count_cons_self] at hp
        rw [List.count_erase_self]
        omega
      · have hap : a ≠ p := fun h => hpa h.symm
        rw [List.count_cons_of_ne hap] at hp
        rw [List.count_erase_of_ne hpa]
        exact hp
    have ih := length_le_of_count_le hsub
    have herase : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem hmem
    have hylen : 0 < ys.length := List.length_pos_of_mem hmem
    simp only [List.length_cons]
    omega

private theorem count_eq_of_count_le_of_length_le {xs ys : List A}
    (hle : ∀ p, xs.count p ≤ ys.count p) (hlen : ys.length ≤ xs.length) (q : A) :
    xs.count q = ys.count q := by
  apply Nat.le_antisymm (hle q)
  apply Nat.le_of_not_lt
  intro hlt
  have hcons : ∀ p, (q :: xs).count p ≤ ys.count p := by
    intro p
    by_cases hqp : q = p
    · subst hqp
      rw [List.count_cons_self]
      omega
    · rw [List.count_cons_of_ne hqp]
      exact hle p
  have hclen := length_le_of_count_le hcons
  simp only [List.length_cons] at hclen
  omega

/-- A multiset-minimal enabling history for event `f = (a, k)`: `u` is a reachable finite prefix
enabling `f` next, and every enabling prefix of `f` whose action counts are pointwise `≤ u`
has the exact same action counts as `u` (minimal under pointwise count order, not necessarily
globally shortest in length). -/
def MinimalHistory (proc : Process S A) (s : S) (f : A × Nat) (u : List A) : Prop :=
  (∃ r, Trace proc s u r ∧ u.count f.1 = f.2 ∧ Enabled proc r f.1) ∧
  ∀ (v : List A) (rv : S),
    Trace proc s v rv → v.count f.1 = f.2 → Enabled proc rv f.1 →
    (∀ p, v.count p ≤ u.count p) →
    ∀ p, v.count p = u.count p

/-- Every enabling prefix `w` of `f` dominates (pointwise in action counts) at least one
`MinimalHistory` of `f`, obtained as a shortest enabling prefix bounded pointwise by `w`. -/
theorem exists_minimalHistory_le {proc : Process S A} {s t : S} {w : List A} {f : A × Nat}
    (hw : Trace proc s w t) (hcnt : w.count f.1 = f.2) (hen : Enabled proc t f.1) :
    ∃ u : List A, MinimalHistory proc s f u ∧ ∀ p, u.count p ≤ w.count p := by
  let Q : Nat → Prop := fun n =>
    ∃ (u : List A) (r : S),
      u.length = n ∧ Trace proc s u r ∧ u.count f.1 = f.2 ∧ Enabled proc r f.1 ∧
      ∀ p, u.count p ≤ w.count p
  obtain ⟨_, ⟨u, r, hlen, hu, hcntu, henu, hle_uw⟩, hmin⟩ :=
    exists_min_nat_le (P := Q) w.length
      ⟨w.length, Nat.le_refl _, w, t, rfl, hw, hcnt, hen, fun _ => Nat.le_refl _⟩
  refine ⟨u, ⟨⟨r, hu, hcntu, henu⟩, fun v rv hv hcntv henv hle_vu => ?_⟩, hle_uw⟩
  have hle_vw : ∀ p, v.count p ≤ w.count p := fun p => Nat.le_trans (hle_vu p) (hle_uw p)
  have hlen_le : u.length ≤ v.length := by
    apply Nat.le_of_not_lt
    intro hlt
    exact hmin v.length (hlen ▸ hlt) ⟨v, rv, rfl, hv, hcntv, henv, hle_vw⟩
  exact count_eq_of_count_le_of_length_le hle_vu hlen_le

/-- Exact disjunctive enabling reading: at every reachable finite trace and actual end-state,
`a` is `Enabled` next iff some `MinimalHistory` of `(a, w.count a)` has all action counts `≤ w`.
This is a mathematical characterization over reachable prefixes, not an effective enumeration. -/
def DisjunctiveFrontier (proc : Process S A) (s : S) : Prop :=
  ∀ (w : List A) (t : S) (a : A),
    Trace proc s w t →
    (Enabled proc t a ↔
      ∃ u : List A, MinimalHistory proc s (a, w.count a) u ∧ ∀ p, u.count p ≤ w.count p)

/-- Allowing alternative minimal enabling histories characterizes `Persistent` exactly,
without requiring `MeetClosed`. -/
theorem disjunctiveFrontier_iff_persistent (proc : Process S A) (s : S) :
    DisjunctiveFrontier proc s ↔ Persistent proc s := by
  constructor
  · intro hD w v t u q hw hv hcnt hle hen
    obtain ⟨u₀, hmin, hle_u₀w⟩ := (hD w t q hw).mp hen
    refine (hD v u q hv).mpr ⟨u₀, ?_, fun p => Nat.le_trans (hle_u₀w p) (hle p)⟩
    rwa [← hcnt]
  · intro hP w t a hw
    constructor
    · intro hen
      exact exists_minimalHistory_le hw rfl hen
    · rintro ⟨u, ⟨⟨r, hu, hcntu, henu⟩, _⟩, hle⟩
      exact hP u w r t a hu hw hcntu hle henu

/-- Under `MeetClosed proc s`, any `MinimalHistory` of `f` has action counts pointwise
`≤` every enabling prefix of `f`. -/
theorem minimalHistory_le_of_meetClosed {proc : Process S A} {s : S}
    (hM : MeetClosed proc s) {f : A × Nat} {u : List A}
    (hMin : MinimalHistory proc s f u)
    {v : List A} {rv : S}
    (hv : Trace proc s v rv) (hcntv : v.count f.1 = f.2) (henv : Enabled proc rv f.1) :
    ∀ p, u.count p ≤ v.count p := by
  rcases hMin with ⟨⟨r, hu, hcntu, ⟨r', hstep_u⟩⟩, hmin_u⟩
  rcases henv with ⟨rv', hstep_v⟩
  have huf : Trace proc s (u ++ [f.1]) r' :=
    traceAppendIff.mpr ⟨r, hu, traceSingletonIff.mpr hstep_u⟩
  have hvf : Trace proc s (v ++ [f.1]) rv' :=
    traceAppendIff.mpr ⟨rv, hv, traceSingletonIff.mpr hstep_v⟩
  obtain ⟨z, rz, hz, hmin_cnt⟩ := hM (u ++ [f.1]) (v ++ [f.1]) r' rv' huf hvf
  have hocc : f.2 < z.count f.1 := by
    rw [hmin_cnt f.1, Redistribution.count_snoc, Redistribution.count_snoc, if_pos rfl]
    omega
  obtain ⟨u', r'', hu', hcntu', henu', hlez⟩ := prefix_before_event hz hocc
  have hle_uv : ∀ p, u'.count p ≤ u.count p ∧ u'.count p ≤ v.count p := by
    intro p
    by_cases hpf : f.1 = p
    · subst hpf; omega
    · have hp := hlez p
      rw [hmin_cnt p, Redistribution.count_snoc, Redistribution.count_snoc, if_neg hpf] at hp
      omega
  have heq_u : ∀ p, u'.count p = u.count p :=
    hmin_u u' r'' hu' hcntu' henu' (fun p => (hle_uv p).1)
  intro p
  rw [← heq_u p]
  exact (hle_uv p).2

/-- Every event has at most one minimal enabling history up to action-count multiset
(unique minimal event support, independent of execution ordering). -/
def UniqueMinimalSupport (proc : Process S A) (s : S) : Prop :=
  ∀ (f : A × Nat) (u v : List A),
    MinimalHistory proc s f u → MinimalHistory proc s f v →
    ∀ p, u.count p = v.count p

theorem meetClosed_imp_uniqueMinimalSupport {proc : Process S A} {s : S}
    (hM : MeetClosed proc s) : UniqueMinimalSupport proc s := by
  intro f u v hMinU hMinV p
  obtain ⟨ru, hu, hcntu, henu⟩ := hMinU.1
  obtain ⟨rv, hv, hcntv, henv⟩ := hMinV.1
  exact Nat.le_antisymm
    (minimalHistory_le_of_meetClosed hM hMinU hv hcntv henv p)
    (minimalHistory_le_of_meetClosed hM hMinV hu hcntu henu p)

/-! ## 4. Canonical strict partial order, sufficiency, and unique minimal support -/

/-- Canonical strict precedence combining strict same-site order with necessity into every
possible occurrence at or before the target site index. Guarding by `Possible` prevents
vacuous precedence on impossible events while keeping transitivity across impossible targets. -/
def CausalPrec (proc : Process S A) (s : S) (e f : A × Nat) : Prop :=
  (e.1 = f.1 ∧ e.2 < f.2) ∨
  ∃ k, k ≤ f.2 ∧ Possible proc s (f.1, k) ∧ Necessary proc s e (f.1, k)

theorem causalPrec_localOrder (proc : Process S A) (s : S) :
    Redistribution.LocalOrder (CausalPrec proc s) :=
  fun _ _ _ hij => .inl ⟨rfl, hij⟩

theorem causalPrec_imp_necessary {proc : Process S A} {s : S} {e f : A × Nat}
    (hP : CausalPrec proc s e f) : Necessary proc s e f := by
  intro w t hw hcnt hen
  rcases hP with ⟨hsite, hlt⟩ | ⟨k, hle, _, hN⟩
  · rw [hsite, hcnt]
    exact hlt
  · cases Nat.lt_or_eq_of_le hle with
    | inl hlt =>
      have hocc : k < w.count f.1 := by omega
      obtain ⟨u, r, hu, hcntu, henu, hleu⟩ := prefix_before_event hw (e := (f.1, k)) hocc
      exact Nat.lt_of_lt_of_le (hN u r hu hcntu henu) (hleu e.1)
    | inr heq =>
      exact hN w t hw (by dsimp only; omega) hen

theorem causalPrec_iff_necessary_of_possible {proc : Process S A} {s : S} {e f : A × Nat}
    (hPoss : Possible proc s f) :
    CausalPrec proc s e f ↔ Necessary proc s e f :=
  ⟨causalPrec_imp_necessary, fun hN => .inr ⟨f.2, Nat.le_refl _, hPoss, hN⟩⟩

theorem causalPrec_irrefl (proc : Process S A) (s : S) (e : A × Nat) :
    ¬ CausalPrec proc s e e := by
  rintro (⟨_, hlt⟩ | ⟨k, hle, ⟨w, t, hw, hcnt, hen⟩, hN⟩)
  · exact Nat.lt_irrefl _ hlt
  · have hlt : e.2 < w.count e.1 := hN w t hw hcnt hen
    dsimp only at hcnt
    omega

theorem causalPrec_trans {proc : Process S A} {s : S} {a b c : A × Nat}
    (hab : CausalPrec proc s a b) (hbc : CausalPrec proc s b c) :
    CausalPrec proc s a c := by
  rcases hab with ⟨hab1, hab2⟩ | ⟨k₁, hk₁, hPoss₁, hNab⟩
  · rcases hbc with ⟨hbc1, hbc2⟩ | ⟨k₂, hk₂, hPoss₂, hNbc⟩
    · exact .inl ⟨hab1.trans hbc1, Nat.lt_trans hab2 hbc2⟩
    · refine .inr ⟨k₂, hk₂, hPoss₂, fun w t hw hcnt hen => ?_⟩
      have hlt : b.2 < w.count b.1 := hNbc w t hw hcnt hen
      rw [hab1]
      exact Nat.lt_trans hab2 hlt
  · rcases hbc with ⟨hbc1, hbc2⟩ | ⟨k₂, hk₂, hPoss₂, hNbc⟩
    · refine .inr ⟨k₁, Nat.le_of_lt (Nat.lt_of_le_of_lt hk₁ hbc2), ?_, ?_⟩
      · rwa [← hbc1]
      · rwa [← hbc1]
    · refine .inr ⟨k₂, hk₂, hPoss₂, fun w t hw hcnt hen => ?_⟩
      have hlt : b.2 < w.count b.1 := hNbc w t hw hcnt hen
      have hocc : k₁ < w.count b.1 := Nat.lt_of_le_of_lt hk₁ hlt
      obtain ⟨u, r, hu, hcntu, henu, hleu⟩ := prefix_before_event hw (e := (b.1, k₁)) hocc
      exact Nat.lt_of_lt_of_le (hNab u r hu hcntu henu) (hleu a.1)

/-- The canonical locally ordered `CausalEventNet (A × Nat)` of `(proc, s)`. -/
def causalNet (proc : Process S A) (s : S) : CausalEventNet (A × Nat) where
  prec := CausalPrec proc s
  precIrrefl := causalPrec_irrefl proc s
  precTrans := causalPrec_trans

/-- Under `UniqueMinimalSupport proc s`, every `Possible` event admits a least enabling prefix
whose action counts are pointwise no greater than those of every enabling prefix of `f`. -/
private theorem exists_min_enabling_prefix_of_unique {proc : Process S A} {s : S}
    (hU : UniqueMinimalSupport proc s) {f : A × Nat} (hPoss : Possible proc s f) :
    ∃ (u : List A) (r : S),
      Trace proc s u r ∧ u.count f.1 = f.2 ∧ Enabled proc r f.1 ∧
      ∀ (v : List A) (rv : S),
        Trace proc s v rv → v.count f.1 = f.2 → Enabled proc rv f.1 →
        ∀ p, u.count p ≤ v.count p := by
  rcases hPoss with ⟨w₀, t₀, hw₀, hcnt₀, hen₀⟩
  obtain ⟨u, hMinU, _⟩ := exists_minimalHistory_le hw₀ hcnt₀ hen₀
  obtain ⟨r, hu, hcntu, henu⟩ := hMinU.1
  refine ⟨u, r, hu, hcntu, henu, fun v rv hv hcntv henv p => ?_⟩
  obtain ⟨u', hMinU', hle⟩ := exists_minimalHistory_le hv hcntv henv
  rw [hU f u u' hMinU hMinU' p]
  exact hle p

theorem causalNet_frontier_of_unique {proc : Process S A} {s : S}
    (hP : Persistent proc s) (hU : UniqueMinimalSupport proc s) :
    Frontier proc s (causalNet proc s).prec := by
  intro f w t hw
  constructor
  · rintro ⟨hcnt, hen⟩
    exact ⟨⟨w, t, hw, hcnt, hen⟩, by omega,
      fun e hPrec => causalPrec_imp_necessary hPrec w t hw hcnt hen⟩
  · rintro ⟨hPoss, hnlt, hall⟩
    have hcnt : w.count f.1 = f.2 := by
      apply Nat.le_antisymm (Nat.le_of_not_lt hnlt)
      apply Nat.le_of_not_lt
      intro hlt
      have hPrec : CausalPrec proc s (f.1, w.count f.1) f := .inl ⟨rfl, hlt⟩
      exact Nat.lt_irrefl _ (hall (f.1, w.count f.1) hPrec)
    obtain ⟨u, r, hu, hcntu, henu, hmin⟩ := exists_min_enabling_prefix_of_unique hU hPoss
    have hle_uw : ∀ p, u.count p ≤ w.count p := by
      intro p
      cases hup : u.count p with
      | zero => exact Nat.zero_le _
      | succ m =>
        have hNec : Necessary proc s (p, m) f := fun v rv hv hcntv henv => by
          have hle := hmin v rv hv hcntv henv p
          dsimp only
          omega
        have hPrec : CausalPrec proc s (p, m) f :=
          .inr ⟨f.2, Nat.le_refl _, hPoss, hNec⟩
        have hlt : m < w.count p := hall (p, m) hPrec
        omega
    exact ⟨hcnt, hP u w r t f.1 hu hw (hcntu.trans hcnt.symm) hle_uw henu⟩

theorem causalNet_frontier {proc : Process S A} {s : S}
    (hP : Persistent proc s) (hM : MeetClosed proc s) :
    Frontier proc s (causalNet proc s).prec :=
  causalNet_frontier_of_unique hP (meetClosed_imp_uniqueMinimalSupport hM)

/-- Under `Persistent proc s`, `MeetClosed` is equivalent to every event having a unique
minimal enabling history up to action-count multiset. -/
theorem meetClosed_iff_uniqueMinimalSupport_of_persistent {proc : Process S A} {s : S}
    (hP : Persistent proc s) :
    MeetClosed proc s ↔ UniqueMinimalSupport proc s :=
  ⟨meetClosed_imp_uniqueMinimalSupport,
   fun hU => frontier_imp_meetClosed (causalNet_frontier_of_unique hP hU)⟩

/-- Process-level mother theorem: a locally ordered `CausalEventNet (A × Nat)` characterizes
the exact next-event `Frontier` across all reachable finite traces and end-states iff the
process from `s` is both `Persistent` and `MeetClosed`. -/
theorem exists_localOrder_frontier_net_iff (proc : Process S A) (s : S) :
    (∃ net : CausalEventNet (A × Nat),
      Redistribution.LocalOrder net.prec ∧ Frontier proc s net.prec) ↔
      (Persistent proc s ∧ MeetClosed proc s) :=
  ⟨fun ⟨_, _, hF⟩ => ⟨frontier_imp_persistent hF, frontier_imp_meetClosed hF⟩,
   fun ⟨hP, hM⟩ => ⟨causalNet proc s, causalPrec_localOrder proc s, causalNet_frontier hP hM⟩⟩

end Generic

end ProcessOrder
