import Trial
import ProcessLanguage

/-!
# When can an experiment actually be made in time?

A process governs which actions can occur. Each label performs a
fixed finite word of contacts, possibly empty. The process state
does not depend on the integer field. A plan is chosen before seeing
hidden branch choices. Its every step must be available on every
actual branch. Only then is the final selector tested.
-/

namespace Scheduled

open Dao.Core.Unfolding ProcessOrder ProcessLanguage
open Contact Remaining
open JumpReading (modulus)

variable {A S : Type} {proc : Process S A} {s : S}

/-- No vacuous success at a state having no next action. -/
def Runs (proc : Process S A) (t : S) : List A → Prop
  | [] => True
  | a :: tail => Enabled proc t a ∧ ∀ r, proc.step t a r → Runs proc r tail

theorem feasible {u : List A} (ok : Runs proc s u) : Feasible proc s u := by
  induction u generalizing s with
  | nil => exact ⟨s,.nil _⟩
  | cons a u ih =>
    obtain ⟨⟨t,h⟩,next⟩ := ok
    obtain ⟨z,r⟩ := ih (next t h)
    exact ⟨z,.cons h r⟩

variable [DecidableEq A]

def Usable (proc : Process S A) (s : S) (w u : List A) :=
  ∀ v t, Trace proc s v t → (∀ a, v.count a = w.count a) → Runs proc t u

/-- Equality of permissions at equal counts is weaker than requiring
persistence under increased counts. It is exact for lifting all
possible continuations to plans safe against hidden branching. -/
def SameOptions (proc : Process S A) (s : S) :=
  ∀ w v t r, Trace proc s w t → Trace proc s v r →
    (∀ a, v.count a = w.count a) → ∀ a, Enabled proc t a → Enabled proc r a

theorem fromFrontier {P : A × Nat → A × Nat → Prop} (front : Frontier proc s P) :
    SameOptions proc s :=
  fun w v t r hw hv counts a =>
    frontier_imp_persistent front w v t r a hw hv (counts a).symm
      (fun p => Nat.le_of_eq (counts p).symm)

theorem liftPlan (same : SameOptions proc s) {w u : List A}
    (possible : Feasible proc s (w ++ u)) : Usable proc s w u := by
  induction u generalizing w with
  | nil => exact fun _ _ _ _ => trivial
  | cons a u ih =>
    intro v t hv counts
    obtain ⟨r,hw,_,tail⟩ := feasibleAppendIff.mp possible
    cases tail with
    | cons step rest =>
      refine ⟨same w v r t hw hv counts a ⟨_,step⟩,?_⟩
      intro x act
      have goal : Feasible proc s ((w ++ [a]) ++ u) := by
        rw [List.append_assoc]
        exact possible
      apply ih goal (v ++ [a]) x (traceAppendIff.mpr ⟨t,hv,traceSingletonIff.mpr act⟩)
      intro b
      rw [List.count_append,List.count_append,counts b]

theorem liftIff : SameOptions proc s ↔
    ∀ w u, Feasible proc s (w ++ u) → Usable proc s w u := by
  refine ⟨fun h _ _ => liftPlan h,?_⟩
  rintro lift w v t r hw hv counts a ⟨z,step⟩
  have path : Feasible proc s (w ++ [a]) :=
    ⟨z,traceAppendIff.mpr ⟨t,hw,traceSingletonIff.mpr step⟩⟩
  exact (lift w [a] path v r hv counts).1

/-- Here the event-order result supplies the actual permission
needed at each step, not just the existence of an ordering. -/
theorem graphIff {P : A × Nat → A × Nat → Prop} (loc : ProcessOrder.LocalOrder P)
    (spells : ∀ v, Feasible proc s v ↔ Spells proc s P v)
    (same : Uniform proc s) (w u : List A) (start : Feasible proc s w) :
    Usable proc s w u ↔ Spells proc s P (w ++ u) := by
  have front := (frontier_iff_spells_and_uniform_of_localOrder proc s loc).mpr ⟨spells,same⟩
  rw [← spells]
  constructor
  · intro plan
    obtain ⟨t,h⟩ := start
    exact feasibleAppendIff.mpr ⟨t,h,feasible (plan w t h (fun _ => rfl))⟩
  · exact liftPlan (fromFrontier front)

variable {V : Type} [DecidableEq V] {G : V → V → Prop}
  (emit : A → Word G)

def histories (proc : Process S A) (s : S) (w : List A) (z : Word G) :=
  ∃ v, Feasible proc s v ∧ (∀ a, v.count a = w.count a) ∧ z = v.flatMap emit

omit [DecidableEq V] in
theorem present {w : List A} (hw : Feasible proc s w) :
    histories emit proc s w (w.flatMap emit) := ⟨w,hw,fun _ => rfl,rfl⟩

omit [DecidableEq V] in
theorem sameOrders (w : List A) (v : Word G) (h : histories emit proc s w v) :
    v.Perm (w.flatMap emit) := by
  obtain ⟨p,_,counts,rfl⟩ := h
  exact List.Perm.flatMap_right emit (ContactOrder.fromCounts counts)

open Reopen (extend due)
open Signal (available)
open Trial (Covered Works book)

variable (m n : Nat) (e a : Edge G) (pool : Word G) (mask : V → Int) (sites : List V)

/-- Training may use any of the admitted histories, independently
on each trial. At deployment the schedule must work on all branches.
One unit of budget pays for one process action, not a contact. -/
def By (proc : Process S A) (s : S) (w : List A) (k : Nat) :=
  ∃ u : List A, u.length ≤ k ∧ Usable proc s w u ∧
    let L := extend (histories emit proc s w) (u.flatMap emit)
    ∀ episode : V → Word G, (∀ i ∈ e.src :: sites, L (episode i)) →
      Works e a m n pool mask L sites (book e a sites episode)

/-- The graph alone does not promise that actions remain enabled.
Uniformity is used precisely to lift the graph plan to every endpoint. -/
theorem byIff {P : A × Nat → A × Nat → Prop} (loc : ProcessOrder.LocalOrder P)
    (spells : ∀ v, Feasible proc s v ↔ Spells proc s P v) (same : Uniform proc s)
    (w : List A) (hw : Feasible proc s w) (k : Nat)
    (g : modulus m n = 4) (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (cover : Covered m pool mask sites) (ha : a ∈ pool) (dst : a.dst = e.dst) :
    By emit m n e a pool mask sites proc s w k ↔
      ∃ u : List A, u.length ≤ k ∧ Spells proc s P (w ++ u) ∧
        ∀ i, (i ≠ e.dst ∨ ¬ (2:Int) ∣ available m pool mask e.dst) →
          ((Marks.marks (u.flatMap emit) e.dst (available m pool mask)).count i % 2 = 1 ↔
            i ∈ due (e :: w.flatMap emit) e.dst (available m pool mask)) := by
  refine exists_congr fun u => and_congr Iff.rfl (and_congr
    (graphIff loc spells same w u hw) ?_)
  let L := extend (histories emit proc s w) (u.flatMap emit)
  let v := w.flatMap emit ++ u.flatMap emit
  have hp : L v := ⟨_,present emit hw,rfl⟩
  have perm (z : Word G) (hz : L z) : z.Perm v := by
    obtain ⟨p,h,rfl⟩ := hz
    exact (sameOrders emit w _ h).append_right _
  have main := Reopen.extendedIff m n e g room ne (w.flatMap emit) pool mask
      (histories emit proc s w) (present emit hw) (sameOrders emit w) ⟨a,ha,dst⟩ (u.flatMap emit)
  rw [← Reopen.afterIff,← main]
  constructor
  · intro succeeds
    exact ⟨_,succeeds (fun _ => v) (fun _ _ => hp)⟩
  · intro exactRule _ episode given
    exact (Trial.learnsIff e a m n g room ne v pool mask L hp perm sites cover episode
      given ha dst).mpr exactRule

#print axioms feasible
#print axioms fromFrontier
#print axioms liftPlan
#print axioms liftIff
#print axioms graphIff
#print axioms present
#print axioms sameOrders
#print axioms byIff

end Scheduled
