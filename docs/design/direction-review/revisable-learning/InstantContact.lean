import ContactChange
import EventDependency

/-!
Per-release contact change counterexample to reading next-step enabledness from occurrence counts.

Over an arbitrary site type `V` and roster, `instant roster` checks readiness under
`contactLaw roster st.pos`, fires `st.stock`, and immediately updates positions by
`shiftPos roster st.pos [p]` so the very next release reads the recomputed `contactLaw`
(in contrast to `ContactChange`, which settles to rest at fixed coordinates, and `locked roster`,
which keeps positions fixed via `noShift`).

On three sites `u = (0, -1), i = (1, 0), j = (3, -1)` with initial stock `2, 2, 1` and
`roster = [u, i, j]`:
1. Both `[u, i]` and `[i, u]` are legal traces with identical counts, yet `u` first pushes `i`
   to `(1, 1)` out of contact with `j`, leaving `j` disabled after `[u, i]` and enabled after
   `[i, u]`. By the general lemma `not_reads_of_count_eq_split`, no relation `P` (hence no
   `CausalEventNet`) satisfies `EventDependency.Reads`.
2. Exhausting all legal traces shows that the reachable count vectors are exactly the six
   downward-closed vectors `DownClosed` (each site `≤ 1`, and `j ≤ i`), closed under both
   pointwise `min` (`meetClosed`) and pointwise `max` (`joinClosed`), while `[u, i, j]` has
   `DownClosed` at every prefix yet is not feasible. Thus closure of reachable count sets under
   intersections does not by itself yield an event partial order once order-dependent law updates
   break count-invariance of enabledness.
3. Under the static control `locked roster` from the same `init`, equal counts always preserve
   enabledness and both `[u, i]` and `[i, u]` leave `j` enabled.
-/

namespace Redistribution.InstantContact
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback
open Redistribution Redistribution.MovingContact Redistribution.ContactChange

section General

/-- General obstruction: two legal prefixes with identical occurrence counts that separate
next-step readiness rule out every `EventDependency.Reads` relation `P`. -/
theorem not_reads_of_count_eq_split {S A : Type} [DecidableEq A]
    {proc : Process S A} {ready : S → A → Prop} {s : S}
    {w v : List A} {t u : S} {q : A}
    (hw : Trace proc s w t) (hv : Trace proc s v u)
    (heq : ∀ a, w.count a = v.count a)
    (hsep : ¬ (ready t q ↔ ready u q))
    (P : A × Nat → A × Nat → Prop) :
    ¬ EventDependency.Reads proc ready s P := fun hR =>
  hsep (hR w v t u q hw hv (heq q) fun e _ => by rw [heq e.1])

variable {V : Type} [DecidableEq V]

/-- Single-release state update under a position update rule `upd`. -/
def stepWith (roster : List V) (upd : PosUpd V) (st : State V) (p : V) : State V :=
  ⟨fire (contactLaw roster st.pos) st.stock p, upd st.pos [p]⟩

/-- Release process on `State V` parameterized by a per-release position update `upd`. -/
def withUpd (roster : List V) (upd : PosUpd V) : Process (State V) V where
  step st p st' :=
    Ready (contactLaw roster st.pos) st.stock p ∧ st' = stepWith roster upd st p

/-- Immediate per-release displacement: each firing shifts positions by `[p]` at once, so the
next firing evaluates `contactLaw` at the updated positions. -/
def instant (roster : List V) : Process (State V) V :=
  withUpd roster (shiftPos roster)

/-- Static-position control on the same `State V`: positions remain locked across releases. -/
def locked (roster : List V) : Process (State V) V :=
  withUpd roster noShift

theorem enabled_withUpd_iff (roster : List V) (upd : PosUpd V) (st : State V) (p : V) :
    Enabled (withUpd roster upd) st p ↔ Ready (contactLaw roster st.pos) st.stock p :=
  ⟨fun ⟨_, hr, _⟩ => hr, fun hr => ⟨_, hr, rfl⟩⟩

theorem enabled_instant_iff (roster : List V) (st : State V) (p : V) :
    Enabled (instant roster) st p ↔ Ready (contactLaw roster st.pos) st.stock p :=
  enabled_withUpd_iff roster (shiftPos roster) st p

theorem enabled_locked_iff (roster : List V) (st : State V) (p : V) :
    Enabled (locked roster) st p ↔ Ready (contactLaw roster st.pos) st.stock p :=
  enabled_withUpd_iff roster noShift st p

/-- Locking positions reproduces fixed-law `Redistribution.process` on `st.stock`. -/
theorem trace_locked_iff (roster : List V) (st st' : State V) (w : List V) :
    Trace (locked roster) st w st' ↔
      Trace (process (contactLaw roster st.pos)) st.stock w st'.stock ∧ st'.pos = st.pos := by
  induction w generalizing st with
  | nil =>
    rw [traceNilIff, traceNilIff]
    cases st; cases st'
    simp only [State.mk.injEq, eq_comm]
  | cons a as ih =>
    rw [traceConsIff, traceConsIff]
    constructor
    · rintro ⟨m, ⟨hr, rfl⟩, hrest⟩
      obtain ⟨hrest', hpos⟩ := (ih _).mp hrest
      exact ⟨⟨_, ⟨hr, rfl⟩, hrest'⟩, hpos⟩
    · rintro ⟨⟨m, ⟨hr, rfl⟩, hrest⟩, hpos⟩
      exact ⟨stepWith roster noShift st a, ⟨hr, rfl⟩, (ih _).mpr ⟨hrest, hpos⟩⟩

/-- Under locked positions, equal occurrence counts always determine the same enabledness. -/
theorem enabled_locked_iff_of_count_eq {roster : List V} {st t u : State V} {w v : List V}
    (hw : Trace (locked roster) st w t) (hv : Trace (locked roster) st v u)
    (heq : ∀ p, w.count p = v.count p) (q : V) :
    Enabled (locked roster) t q ↔ Enabled (locked roster) u q := by
  obtain ⟨hw', hpt⟩ := (trace_locked_iff roster st t w).mp hw
  obtain ⟨hv', hpu⟩ := (trace_locked_iff roster st u v).mp hv
  rw [enabled_locked_iff, enabled_locked_iff, hpt, hpu]
  exact ready_iff_of_count_eq hw' hv' heq q

end General

/-! ## Three-site instance: order-dependent contact break with meet/join-closed counts -/

inductive Site where
  | u | i | j
  deriving DecidableEq, Repr

def roster : List Site := [.u, .i, .j]

def initPos : Site → Pos
  | .u => ⟨0, -1⟩
  | .i => ⟨1, 0⟩
  | .j => ⟨3, -1⟩

def initStock : Field Site
  | .u => 2
  | .i => 2
  | .j => 1

def init : State Site := ⟨initStock, initPos⟩

private abbrev next (st : State Site) (p : Site) : State Site :=
  stepWith roster (shiftPos roster) st p

def sU : State Site := next init .u
def sUI : State Site := next sU .i
def sI : State Site := next init .i
def sIU : State Site := next sI .u
def sIJ : State Site := next sI .j
def sIUJ : State Site := next sIU .j
def sIJU : State Site := next sIJ .u

private theorem step_init_iff {p : Site} {t : State Site} :
    (instant roster).step init p t ↔ (p = .u ∧ t = sU) ∨ (p = .i ∧ t = sI) := by
  constructor
  · rintro ⟨hr, rfl⟩
    cases p with
    | u => exact Or.inl ⟨rfl, rfl⟩
    | i => exact Or.inr ⟨rfl, rfl⟩
    | j => exact absurd hr (by unfold Ready; decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by unfold Ready; decide, rfl⟩

private theorem step_sU_iff {p : Site} {t : State Site} :
    (instant roster).step sU p t ↔ p = .i ∧ t = sUI := by
  constructor
  · rintro ⟨hr, rfl⟩
    cases p with
    | i => exact ⟨rfl, rfl⟩
    | u | j => exact absurd hr (by unfold Ready; decide)
  · rintro ⟨rfl, rfl⟩; exact ⟨by unfold Ready; decide, rfl⟩

private theorem not_step_sUI {p : Site} {t : State Site} :
    ¬ (instant roster).step sUI p t := by
  rintro ⟨hr, _⟩
  cases p <;> exact absurd hr (by unfold Ready; decide)

private theorem step_sI_iff {p : Site} {t : State Site} :
    (instant roster).step sI p t ↔ (p = .u ∧ t = sIU) ∨ (p = .j ∧ t = sIJ) := by
  constructor
  · rintro ⟨hr, rfl⟩
    cases p with
    | u => exact Or.inl ⟨rfl, rfl⟩
    | j => exact Or.inr ⟨rfl, rfl⟩
    | i => exact absurd hr (by unfold Ready; decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by unfold Ready; decide, rfl⟩

private theorem step_sIU_iff {p : Site} {t : State Site} :
    (instant roster).step sIU p t ↔ p = .j ∧ t = sIUJ := by
  constructor
  · rintro ⟨hr, rfl⟩
    cases p with
    | j => exact ⟨rfl, rfl⟩
    | u | i => exact absurd hr (by unfold Ready; decide)
  · rintro ⟨rfl, rfl⟩; exact ⟨by unfold Ready; decide, rfl⟩

private theorem step_sIJ_iff {p : Site} {t : State Site} :
    (instant roster).step sIJ p t ↔ p = .u ∧ t = sIJU := by
  constructor
  · rintro ⟨hr, rfl⟩
    cases p with
    | u => exact ⟨rfl, rfl⟩
    | i | j => exact absurd hr (by unfold Ready; decide)
  · rintro ⟨rfl, rfl⟩; exact ⟨by unfold Ready; decide, rfl⟩

private theorem not_step_sIUJ {p : Site} {t : State Site} :
    ¬ (instant roster).step sIUJ p t := by
  rintro ⟨hr, _⟩
  cases p <;> exact absurd hr (by unfold Ready; decide)

private theorem not_step_sIJU {p : Site} {t : State Site} :
    ¬ (instant roster).step sIJU p t := by
  rintro ⟨hr, _⟩
  cases p <;> exact absurd hr (by unfold Ready; decide)

/-- Firing `u` first pushes `i` to `(1, 1)`, breaking its contact with `j = (3, -1)`. -/
theorem after_u_contact_lost :
    sU.pos .i = ⟨1, 1⟩ ∧ ¬ InContact (sU.pos .i) (sU.pos .j) ∧
    (contactLaw roster sU.pos).send .i = [] :=
  ⟨by decide, by decide, by decide⟩

theorem trace_u : Trace (instant roster) init [.u] sU :=
  .cons (step_init_iff.mpr (Or.inl ⟨rfl, rfl⟩)) (.nil _)

theorem trace_ui : Trace (instant roster) init [.u, .i] sUI :=
  .cons (step_init_iff.mpr (Or.inl ⟨rfl, rfl⟩))
    (.cons (step_sU_iff.mpr ⟨rfl, rfl⟩) (.nil _))

theorem trace_i : Trace (instant roster) init [.i] sI :=
  .cons (step_init_iff.mpr (Or.inr ⟨rfl, rfl⟩)) (.nil _)

theorem trace_iu : Trace (instant roster) init [.i, .u] sIU :=
  .cons (step_init_iff.mpr (Or.inr ⟨rfl, rfl⟩))
    (.cons (step_sI_iff.mpr (Or.inl ⟨rfl, rfl⟩)) (.nil _))

theorem trace_ij : Trace (instant roster) init [.i, .j] sIJ :=
  .cons (step_init_iff.mpr (Or.inr ⟨rfl, rfl⟩))
    (.cons (step_sI_iff.mpr (Or.inr ⟨rfl, rfl⟩)) (.nil _))

theorem trace_iuj : Trace (instant roster) init [.i, .u, .j] sIUJ :=
  .cons (step_init_iff.mpr (Or.inr ⟨rfl, rfl⟩))
    (.cons (step_sI_iff.mpr (Or.inl ⟨rfl, rfl⟩))
      (.cons (step_sIU_iff.mpr ⟨rfl, rfl⟩) (.nil _)))

theorem trace_iju : Trace (instant roster) init [.i, .j, .u] sIJU :=
  .cons (step_init_iff.mpr (Or.inr ⟨rfl, rfl⟩))
    (.cons (step_sI_iff.mpr (Or.inr ⟨rfl, rfl⟩))
      (.cons (step_sIJ_iff.mpr ⟨rfl, rfl⟩) (.nil _)))

theorem counts_ui_eq_iu (p : Site) :
    ([Site.u, .i]).count p = ([Site.i, .u]).count p := by
  cases p <;> decide

/-- After `[u, i]`, `j` has stock `1` and is disabled; after `[i, u]`, `j` has stock `2` and is
enabled. -/
theorem after_ui_not_enabled_j : ¬ Enabled (instant roster) sUI .j :=
  fun ⟨_, hs⟩ => not_step_sUI hs

theorem after_iu_enabled_j : Enabled (instant roster) sIU .j :=
  ⟨sIUJ, step_sIU_iff.mpr ⟨rfl, rfl⟩⟩

theorem no_reads (P : Site × Nat → Site × Nat → Prop) :
    ¬ EventDependency.Reads (instant roster) (Enabled (instant roster)) init P :=
  not_reads_of_count_eq_split trace_ui trace_iu counts_ui_eq_iu
    (fun hiff => after_ui_not_enabled_j (hiff.mpr after_iu_enabled_j)) P

theorem no_causalEventNet_reads :
    ¬ ∃ net : CausalEventNet (Site × Nat),
      EventDependency.Reads (instant roster) (Enabled (instant roster)) init net.prec :=
  fun ⟨net, hR⟩ => no_reads net.prec hR

/-! ## Exhaustive trace and reachable count-vector classification -/

/-- Exact exhaustion of all legal traces of `instant roster` from `init` (8 traces in total). -/
theorem trace_iff (w : List Site) (t : State Site) :
    Trace (instant roster) init w t ↔
      (w = [] ∧ t = init) ∨
      (w = [.u] ∧ t = sU) ∨
      (w = [.u, .i] ∧ t = sUI) ∨
      (w = [.i] ∧ t = sI) ∨
      (w = [.i, .u] ∧ t = sIU) ∨
      (w = [.i, .j] ∧ t = sIJ) ∨
      (w = [.i, .u, .j] ∧ t = sIUJ) ∨
      (w = [.i, .j, .u] ∧ t = sIJU) := by
  constructor
  · intro hw
    cases hw with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons h1 r1 =>
      rcases step_init_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases r1 with
        | nil => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | cons h2 r2 =>
          obtain ⟨rfl, rfl⟩ := step_sU_iff.mp h2
          cases r2 with
          | nil => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          | cons h3 _ => exact absurd h3 not_step_sUI
      · cases r1 with
        | nil => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        | cons h2 r2 =>
          rcases step_sI_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · cases r2 with
            | nil => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            | cons h3 r3 =>
              obtain ⟨rfl, rfl⟩ := step_sIU_iff.mp h3
              cases r3 with
              | nil => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
              | cons h4 _ => exact absurd h4 not_step_sIUJ
          · cases r2 with
            | nil => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
            | cons h3 r3 =>
              obtain ⟨rfl, rfl⟩ := step_sIJ_iff.mp h3
              cases r3 with
              | nil => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
              | cons h4 _ => exact absurd h4 not_step_sIJU
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .nil _
    · exact trace_u
    · exact trace_ui
    · exact trace_i
    · exact trace_iu
    · exact trace_ij
    · exact trace_iuj
    · exact trace_iju

/-- Abstract downward-closed count predicate for the three-event poset `i < j` (with `u`
incomparable): each site occurs at most once, and `j` occurs only if `i` does. -/
def DownClosed (c : Site → Nat) : Prop :=
  (∀ p, c p ≤ 1) ∧ c .j ≤ c .i

theorem downClosed_iff_six (c : Site → Nat) :
    DownClosed c ↔
      (c .u, c .i, c .j) ∈
        [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 1, 1), (1, 1, 1)] := by
  constructor
  · rintro ⟨h1, hji⟩
    have hu := h1 .u; have hi := h1 .i; have hj := h1 .j
    have hcu : c .u = 0 ∨ c .u = 1 := by omega
    have hci : c .i = 0 ∨ c .i = 1 := by omega
    have hcj : c .j = 0 ∨ c .j = 1 := by omega
    rcases hcu with hu' | hu' <;> rcases hci with hi' | hi' <;> rcases hcj with hj' | hj'
    all_goals simp [hu', hi', hj'] at hji ⊢
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨hu, hi, hj⟩ | ⟨hu, hi, hj⟩ | ⟨hu, hi, hj⟩ |
                  ⟨hu, hi, hj⟩ | ⟨hu, hi, hj⟩ | ⟨hu, hi, hj⟩
    all_goals exact ⟨fun p => by cases p <;> omega, by omega⟩

theorem downClosed_min {c₁ c₂ : Site → Nat} (h₁ : DownClosed c₁) (h₂ : DownClosed c₂) :
    DownClosed (fun p => min (c₁ p) (c₂ p)) :=
  ⟨fun p => by dsimp only; have := h₁.1 p; omega,
   by dsimp only; have := h₁.2; have := h₂.2; omega⟩

theorem downClosed_max {c₁ c₂ : Site → Nat} (h₁ : DownClosed c₁) (h₂ : DownClosed c₂) :
    DownClosed (fun p => max (c₁ p) (c₂ p)) :=
  ⟨fun p => by dsimp only; have := h₁.1 p; have := h₂.1 p; omega,
   by dsimp only; have := h₁.2; have := h₂.2; omega⟩

/-- The reachable occurrence count vectors from `init` under `instant roster` are exactly the
six downward-closed vectors in `DownClosed`. -/
theorem reachable_count_iff (c : Site → Nat) :
    (∃ w t, Trace (instant roster) init w t ∧ ∀ p, w.count p = c p) ↔ DownClosed c := by
  constructor
  · rintro ⟨w, t, hw, hcnt⟩
    rcases (trace_iff w t).mp hw with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    all_goals exact ⟨fun p => by rw [← hcnt p]; cases p <;> decide,
      by rw [← hcnt .j, ← hcnt .i]; decide⟩
  · intro hc
    have h6 := (downClosed_iff_six c).mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h6
    rcases h6 with ⟨hu, hi, hj⟩ | ⟨hu, hi, hj⟩ | ⟨hu, hi, hj⟩ |
                   ⟨hu, hi, hj⟩ | ⟨hu, hi, hj⟩ | ⟨hu, hi, hj⟩
    · exact ⟨[], init, .nil _, fun p => by cases p <;> simp [hu, hi, hj]⟩
    · exact ⟨[.u], sU, trace_u, fun p => by cases p <;> simp [hu, hi, hj]⟩
    · exact ⟨[.i], sI, trace_i, fun p => by cases p <;> simp [hu, hi, hj]⟩
    · exact ⟨[.i, .u], sIU, trace_iu, fun p => by cases p <;> simp [hu, hi, hj]⟩
    · exact ⟨[.i, .j], sIJ, trace_ij, fun p => by cases p <;> simp [hu, hi, hj]⟩
    · exact ⟨[.i, .u, .j], sIUJ, trace_iuj, fun p => by cases p <;> simp [hu, hi, hj]⟩

theorem meetClosed :
    ∀ (w v : List Site) (t u : State Site),
      Trace (instant roster) init w t →
      Trace (instant roster) init v u →
      ∃ (z : List Site) (r : State Site),
        Trace (instant roster) init z r ∧ ∀ p, z.count p = min (w.count p) (v.count p) :=
  fun w v t u hw hv =>
    (reachable_count_iff (fun p => min (w.count p) (v.count p))).mpr
      (downClosed_min
        ((reachable_count_iff _).mp ⟨w, t, hw, fun _ => rfl⟩)
        ((reachable_count_iff _).mp ⟨v, u, hv, fun _ => rfl⟩))

theorem joinClosed :
    ∀ (w v : List Site) (t u : State Site),
      Trace (instant roster) init w t →
      Trace (instant roster) init v u →
      ∃ (z : List Site) (r : State Site),
        Trace (instant roster) init z r ∧ ∀ p, z.count p = max (w.count p) (v.count p) :=
  fun w v t u hw hv =>
    (reachable_count_iff (fun p => max (w.count p) (v.count p))).mpr
      (downClosed_max
        ((reachable_count_iff _).mp ⟨w, t, hw, fun _ => rfl⟩)
        ((reachable_count_iff _).mp ⟨v, u, hv, fun _ => rfl⟩))

/-- Every prefix of `w` satisfies `DownClosed` (i.e. `w` is a linear extension of a
downward-closed subset of `i < j, u`). -/
def DownClosedPrefixes (w : List Site) : Prop :=
  ∀ pre suf, pre ++ suf = w → DownClosed (fun p => pre.count p)

theorem trace_downClosedPrefixes {w : List Site} {t : State Site}
    (hw : Trace (instant roster) init w t) : DownClosedPrefixes w := by
  intro pre suf hcat
  subst hcat
  obtain ⟨m, hpre, _⟩ := traceAppendIff.mp hw
  exact (reachable_count_iff _).mp ⟨pre, m, hpre, fun _ => rfl⟩

/-- `[u, i, j]` respects `DownClosed` at every prefix and its count vector is reachable
(via `[i, u, j]`), yet the word `[u, i, j]` itself is not feasible under `instant roster`. -/
theorem downClosedPrefixes_uij : DownClosedPrefixes [.u, .i, .j] := by
  intro pre suf hcat
  cases pre with
  | nil => exact ⟨fun p => by cases p <;> decide, by decide⟩
  | cons a pre1 =>
    simp only [List.cons_append, List.cons.injEq] at hcat
    obtain ⟨rfl, hcat1⟩ := hcat
    cases pre1 with
    | nil => exact ⟨fun p => by cases p <;> decide, by decide⟩
    | cons b pre2 =>
      simp only [List.cons_append, List.cons.injEq] at hcat1
      obtain ⟨rfl, hcat2⟩ := hcat1
      cases pre2 with
      | nil => exact ⟨fun p => by cases p <;> decide, by decide⟩
      | cons c pre3 =>
        simp only [List.cons_append, List.cons.injEq] at hcat2
        obtain ⟨rfl, hcat3⟩ := hcat2
        cases pre3 with
        | nil => exact ⟨fun p => by cases p <;> decide, by decide⟩
        | cons _ _ => simp at hcat3

theorem count_uij_reachable :
    ∃ w t, Trace (instant roster) init w t ∧ ∀ p, w.count p = ([Site.u, .i, .j]).count p :=
  ⟨[.i, .u, .j], sIUJ, trace_iuj, fun p => by cases p <;> decide⟩

theorem not_feasible_uij : ¬ Feasible (instant roster) init [.u, .i, .j] := by
  rintro ⟨t, ht⟩
  rcases (trace_iff [.u, .i, .j] t).mp ht with
    ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩ |
    ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩ <;>
    cases hw

/-! ## Static-position control from the same `init` -/

private abbrev nextLocked (st : State Site) (p : Site) : State Site :=
  stepWith roster noShift st p

def lU : State Site := nextLocked init .u
def lUI : State Site := nextLocked lU .i
def lI : State Site := nextLocked init .i
def lIU : State Site := nextLocked lI .u

theorem locked_trace_ui : Trace (locked roster) init [.u, .i] lUI :=
  .cons ⟨by unfold Ready; decide, rfl⟩
    (.cons ⟨by unfold Ready; decide, rfl⟩ (.nil _))

theorem locked_trace_iu : Trace (locked roster) init [.i, .u] lIU :=
  .cons ⟨by unfold Ready; decide, rfl⟩
    (.cons ⟨by unfold Ready; decide, rfl⟩ (.nil _))

/-- Locking positions at `init` keeps `i` in contact with `j`, so both `[u, i]` and `[i, u]`
leave `j` enabled (and `[u, i, j]` becomes feasible). -/
theorem locked_both_enable_j :
    Enabled (locked roster) lUI .j ∧ Enabled (locked roster) lIU .j :=
  ⟨⟨nextLocked lUI .j, by unfold Ready; decide, rfl⟩,
   ⟨nextLocked lIU .j, by unfold Ready; decide, rfl⟩⟩

theorem locked_feasible_uij : Feasible (locked roster) init [.u, .i, .j] :=
  ⟨nextLocked lUI .j,
    traceAppendIff.mpr ⟨lUI, locked_trace_ui,
      traceSingletonIff.mpr ⟨by unfold Ready; decide, rfl⟩⟩⟩

end Redistribution.InstantContact
