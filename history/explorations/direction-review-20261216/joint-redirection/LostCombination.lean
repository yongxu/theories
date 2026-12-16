import JointDecision
import JointLoss

/-!
From a physical loss to a minimal combination of demands.
Every demand has a source, not necessarily the place that later reports it.
The source can be an event recovered from the unlabelled step relation.
-/
set_option autoImplicit false
namespace JointDecision
open Intrinsic Intrinsic.System Possibility

universe u v w z
variable {S : Type u} {E : Type v} {I : Type w} {T : Type z}
    {D : System S} {a : E → S} {x y : S}

/-- One continuation for *all* requested events. -/
def together (D : System S) (a : E → S) (x : S) (r : E → Prop) :=
  ∃ t, D.Reach x t ∧ ∀ e, r e → D.Reach (a e) t

structure Critical (D : System S) (a : E → S) (x y : S) : Prop where
  before : together D a x (fun _ => True)
  lost : ¬ together D a y (fun _ => True)
  withoutOne : ∀ e, together D a y (fun d => d ≠ e)

def loss (D : System S) (a : E → S) (x y : S) (r : E → Prop) :=
  together D a x r ∧ ¬ together D a y r

theorem Critical.available (h : Critical D a x y) (r : E → Prop) :
    together D a x r := by
  obtain ⟨t, reach, all⟩ := h.before
  exact ⟨t, reach, fun e _ => all e trivial⟩

theorem Critical.lossIff (h : Critical D a x y) (r : E → Prop) :
    loss D a x y r ↔ full r := by
  constructor
  · intro bad e
    apply Classical.byContradiction
    intro no
    obtain ⟨t, reach, rest⟩ := h.withoutOne e
    exact bad.2 ⟨t, reach, fun i m => rest i (fun eq => no (eq ▸ m))⟩
  · refine fun all => ⟨h.available r, ?_⟩
    rintro ⟨t, reach, hit⟩
    exact h.lost ⟨t, reach, fun i _ => hit i (all i)⟩

abbrev restrictTo (a : E → S) (xs : List E) (e : {e // e ∈ xs}) := a e.val

theorem extract (xs : List E) (old : Can D a x xs) (no : ¬ Can D a y xs) :
    ∃ ys : List E, ys ⊆ xs ∧ ys ≠ [] ∧ Critical D (restrictTo a ys) x y := by
  classical
  by_cases sub : ∃ ys : List E, ys ⊆ xs ∧ ys.length < xs.length ∧ ¬ Can D a y ys
  · obtain ⟨ys, inc, lt, bad⟩ := sub
    obtain ⟨t, reach, all⟩ := old
    obtain ⟨zs, sm, ne, core⟩ :=
      extract ys ⟨t, reach, fun _ m => all _ (inc m)⟩ bad
    exact ⟨zs, List.Subset.trans sm inc, ne, core⟩
  obtain ⟨t, reach, all⟩ := old
  refine ⟨xs, fun _ p => p, ?_, ⟨t, reach, fun i _ => all i i.property⟩, ?_, ?_⟩
  · rintro rfl
    exact no ⟨y, .refl _, fun _ m => by nomatch m⟩
  · rintro ⟨u, r, hit⟩
    exact no ⟨u, r, fun i m => hit ⟨i, m⟩ trivial⟩
  · intro e
    let ys := xs.filter fun i => decide (i ≠ e.val)
    have lt : ys.length < xs.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨e.val, e.property, by simp⟩
    have ok : Can D a y ys := Classical.byContradiction fun bad =>
      sub ⟨ys, List.filter_sublist.subset, lt, bad⟩
    obtain ⟨u, r, hit⟩ := ok
    exact ⟨u, r, fun i diff => hit i.val (List.mem_filter.mpr
      ⟨i.property, decide_eq_true (fun eq => diff (Subtype.ext eq))⟩)⟩
termination_by xs.length

/-- Find the events rather than starting with a pre-labelled dispute.
Different minimal groups need not coincide. -/
theorem intrinsic (h : D.Laws) :
    ¬ Keeps D x y ↔ ∃ xs : List D.Event, xs ≠ [] ∧
      Critical D (restrictTo (fun e : D.Event => e.val) xs) x y := by
  rw [keepsTests (FutureEvents.basis h) (h.rooted _)]
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    apply no
    intro xs before
    exact Classical.byContradiction fun lost => by
      obtain ⟨ys, _, ne, core⟩ := extract xs before lost
      exact none ⟨ys, ne, core⟩
  · rintro ⟨xs, _, c⟩ keep
    obtain ⟨t, r, on⟩ := c.before
    obtain ⟨u, q, hit⟩ := keep xs ⟨t, r, fun e m => on ⟨e, m⟩ trivial⟩
    exact c.lost ⟨u, q, fun e _ => hit e e.property⟩

/-- Informational and physical witnesses of the same loss. A local fork
can be reached by postponing precisely the step in question. -/
theorem fork (h : D.Laws) (xy : D.step x y) :
    (∃ xs : List D.Event, xs ≠ [] ∧
      Critical D (restrictTo (fun e : D.Event => e.val) xs) x y) ↔
      ∃ z u v e, D.Reach x z ∧ D.Join y z u ∧ D.LastStep x y e ∧
        D.LastStep z u e ∧ D.step z v ∧ D.Neighbor u v :=
  (intrinsic h).symm.trans (FutureEvents.lossIff h xy)

theorem criterion (h : Critical D a x y) (V : I → E → Prop)
    {g : T → Team I → Prop} (mono : ∀ t, Increasing (g t)) :
    (∃ vote, Exact (read V) (fun _ => g) (loss D a x y) vote) ↔
      ∃ C, Covers V g C := by
  rw [show loss D a x y = full from funext fun r => propext (h.lossIff r)]
  exact coverIff mono

/-- Arbitrarily many essential inputs, realized by the previously verified
event system. Nothing in its one-step rule mentions a decision mechanism. -/
noncomputable def others (k : Nat) (i : Fin (k+1)) := ((JointLoss.view k).event i.succ).val

open JointLoss in
theorem anySize (k : Nat) :
    Critical (sys k) (others k) (sys k).root (first k) := by
  obtain ⟨_, _, ⟨t, old, hits⟩, gone⟩ := lost k
  refine ⟨⟨t, old, fun i _ => hits _ (List.mem_map.mpr
    ⟨i, List.mem_finRange _, rfl⟩)⟩, ?_, ?_⟩
  · rintro ⟨u, after, all⟩
    apply gone
    refine ⟨u, after, ?_⟩
    intro e m
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp m
    exact all i trivial
  · intro i
    let u : State k := ⟨fun j => j ≠ i.succ, i.succ, fun h => h rfl⟩
    refine ⟨u, ((view k).reach_iff _ _).mpr ?_, ?_⟩
    · intro j eq
      change j = 0 at eq
      exact eq.symm ▸ Ne.symm (Fin.succ_ne_zero i)
    · intro j ne
      exact ((view k).seen_iff_present u j.succ).mp (fun eq => ne (Fin.succ_inj.mp eq))

end JointDecision
