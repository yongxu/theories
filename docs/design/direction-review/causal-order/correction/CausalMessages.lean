import Presentation
import Network
import Fold

/-!
# CausalMessages: Local Message Passing over Causal Presentations

- `Wiring H P` allows inputs only from chosen strict causal predecessors.
- `Machine P M` updates uniformly from `kind` and wired-input messages, with no
  access to event names, step numbers, or unseen events.
- `Local L free b` combines a given forced-pass set `free` (not a label on other
  signals) with `m.grant`; decisions never inspect which events have not occurred.
- `step_eval_eq_fold` shows partial histories on `H.seen s` (arbitrary elsewhere)
  evaluate any fresh step event `e` identically to the global fold on `L.view e`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System
open Intrinsic.Formation

universe u

/-- Abstract local-permission channel over `H`: `exact_iff` is an obligation to be
proved by each concrete mechanism rather than assumed. -/
structure Channel {S E : Type u} {D : System S} (H : Presentation D E) where
  Signal : Type u
  view : E → Signal
  can : (E → Prop) → (E → Prop) → Prop
  exact_iff : ∀ {free b : E → Prop},
    can free b ↔ ∃ read : Signal → Prop, ∀ e, b e ↔ free e ∨ read (view e)

/-- Strictly earlier wired input ports per event (not all causal predecessors are sources). -/
structure Wiring {S E A : Type u} {D : System S} (H : Presentation D E) (P : A → Type u) where
  kind : E → A
  src : ∀ e, P (kind e) → E
  earlier : ∀ e i, H.net.prec (src e i) e

/-- Uniform local machine: updates from constructor and wired inputs only (no event names/steps). -/
structure Machine {A : Type u} (P : A → Type u) (M : Type u) where
  step : ∀ a, (P a → M) → M
  grant : M → Prop

/-- Strict causal precedence is well-founded, derived from `H.visible`, `H.finite`, and `H.down`. -/
theorem prec_wf {S E : Type u} {D : System S} (H : Presentation D E) :
    WellFounded H.net.prec := by
  refine WellFounded.intro fun e => Classical.byContradiction fun hna => ?_
  rcases H.visible e with ⟨x, hxe⟩
  have hfin : FinitePred (fun f => H.seen x f ∧ ¬ Acc H.net.prec f) :=
    (H.finite x).subset (fun _ hf => hf.1)
  rcases hfin.exists_minimal H.net.prec ⟨e, hxe, hna⟩ H.net.precIrrefl H.net.precTrans with
    ⟨m, ⟨hxm, hnam⟩, hmin⟩
  refine hnam (Acc.intro m fun y hym => Classical.byContradiction fun hnay => ?_)
  exact hmin y ⟨H.down x hym hxm, hnay⟩ hym

section

variable {S E A : Type u} {D : System S} {H : Presentation D E} {P : A → Type u}

/-- Every event already seen at `x` only reads wired inputs already seen at `x`. -/
theorem Wiring.src_seen (L : Wiring H P) {x : S} {e : E}
    (hxe : H.seen x e) (i : P (L.kind e)) : H.seen x (L.src e i) :=
  H.down x (L.earlier e i) hxe

/-- When `D.step x y` freshly adds `e`, every wired input of `e` is already seen at `x`. -/
theorem Wiring.src_seen_of_step (L : Wiring H P) {x y : S} {e : E}
    (hxy : D.step x y) (hnxe : ¬ H.seen x e) (hye : H.seen y e)
    (i : P (L.kind e)) : H.seen x (L.src e i) := by
  rcases (H.seen_step_iff hxy hnxe hye (L.src e i)).mp (L.src_seen hye i) with hxsrc | hEq
  · exact hxsrc
  · have hlt := L.earlier e i
    rw [hEq] at hlt
    exact False.elim (H.net.precIrrefl e hlt)

/-- Formation diagram induced by `L` with `r` as a placeholder root. -/
def Wiring.diagram (L : Wiring H P) (r : E) : Diagram P E where
  root := r
  op := L.kind
  src := L.src

/-- Immediate wired-input dependency along `L.src` is well-founded. -/
theorem Wiring.diagram_wf (L : Wiring H P) (r : E) :
    WellFounded (L.diagram r).Earlier := by
  have hsub : Subrelation (L.diagram r).Earlier H.net.prec := by
    intro m n hmn
    rcases hmn with ⟨i, rfl⟩
    exact L.earlier n i
  exact Subrelation.wf hsub (prec_wf H)

private theorem Wiring.exists_view (L : Wiring H P) :
    ∃ v : E → Formation.Tree P, ∀ e, v e = .node (L.kind e) (fun i => v (L.src e i)) := by
  by_cases hne : Nonempty E
  · rcases hne with ⟨r⟩
    exact (L.diagram r).unfolds_iff.mpr (L.diagram_wf r)
  · exact ⟨fun e => False.elim (hne ⟨e⟩), fun e => False.elim (hne ⟨e⟩)⟩

/-- Unique pointwise causal view of each event as a formation tree over its wired inputs. -/
noncomputable def Wiring.view (L : Wiring H P) (e : E) : Formation.Tree P :=
  Classical.choose L.exists_view e

/-- Unfolding equation for `L.view`. -/
theorem Wiring.view_eq (L : Wiring H P) (e : E) :
    L.view e = .node (L.kind e) (fun i => L.view (L.src e i)) :=
  Classical.choose_spec L.exists_view e

/-- Any pointwise solution to the unfolding equation of `L` coincides with `L.view`. -/
theorem Wiring.view_unique (L : Wiring H P) {v : E → Formation.Tree P}
    (hv : ∀ e, v e = .node (L.kind e) (fun i => v (L.src e i))) : v = L.view := by
  funext e
  exact congrFun ((L.diagram e).unfolds_unique hv L.view_eq) e

/-- Global message assignment realized by running `m` along wiring `L`. -/
def Runs {M : Type u} (L : Wiring H P) (m : Machine P M) (v : E → M) : Prop :=
  ∀ e, v e = m.step (L.kind e) (fun i => v (L.src e i))

/-- Local realizability with given forced-pass events `free` (not a label on other signals;
decisions never inspect which events have not occurred). -/
def Local (L : Wiring H P) (free b : E → Prop) : Prop :=
  ∃ (M : Type u) (m : Machine P M) (v : E → M), Runs L m v ∧ ∀ e, b e ↔ free e ∨ m.grant (v e)

/-- Folding `m.step` over `L.view` witnesses a run of `m` along `L`. -/
theorem fold_runs {M : Type u} (L : Wiring H P) (m : Machine P M) :
    Runs L m (fun e => foldTree m.step (L.view e)) := by
  intro e
  change foldTree m.step (L.view e) = m.step (L.kind e) (fun i => foldTree m.step (L.view (L.src e i)))
  rw [L.view_eq e, foldTree_node]

/-- By well-founded induction along `L.src`, any run equals `foldTree m.step` on `L.view`. -/
theorem runs_eq_fold {M : Type u} {L : Wiring H P} {m : Machine P M} {v : E → M}
    (hv : Runs L m v) (e : E) : v e = foldTree m.step (L.view e) := by
  refine (L.diagram_wf e).induction (C := fun d => v d = foldTree m.step (L.view d)) e ?_
  intro d ih
  rw [hv d, L.view_eq d, foldTree_node]
  exact congrArg (m.step (L.kind d)) (funext fun i => ih (L.src d i) ⟨i, rfl⟩)

/-- Local realizability coincides with reading `L.view` (witnessed in reverse by `Tree.node`). -/
theorem local_iff {L : Wiring H P} {free b : E → Prop} :
    Local L free b ↔ ∃ read : Formation.Tree P → Prop, ∀ e, b e ↔ free e ∨ read (L.view e) := by
  constructor
  · rintro ⟨_, m, v, hv, hb⟩
    refine ⟨fun t => m.grant (foldTree m.step t), fun e => ?_⟩
    change b e ↔ free e ∨ m.grant (foldTree m.step (L.view e))
    rw [← runs_eq_fold hv e]
    exact hb e
  · rintro ⟨read, hb⟩
    exact ⟨Formation.Tree P, ⟨Tree.node, read⟩, L.view, L.view_eq, hb⟩

/-- Concrete `Channel H` induced by a wiring `L`, discharging `exact_iff` via the proved `local_iff`. -/
noncomputable def Wiring.channel (L : Wiring H P) : Channel H where
  Signal := Formation.Tree P
  view := L.view
  can := Local L
  exact_iff := by intro free b; exact local_iff

/-- Partial run on `H.seen s`; `v` is arbitrary on unseen events. -/
def RunsOn {M : Type u} (L : Wiring H P) (m : Machine P M) (s : S) (v : E → M) : Prop :=
  ∀ e, H.seen s e → v e = m.step (L.kind e) (fun i => v (L.src e i))

/-- A partial run on `H.seen s` agrees with `foldTree m.step ∘ L.view` via strict inputs in `s`. -/
theorem runsOn_eq_fold {M : Type u} {L : Wiring H P} {m : Machine P M} {s : S} {v : E → M}
    (hv : RunsOn L m s v) {e : E} (hse : H.seen s e) :
    v e = foldTree m.step (L.view e) := by
  refine (L.diagram_wf e).induction
    (C := fun d => H.seen s d → v d = foldTree m.step (L.view d)) e ?_ hse
  intro d ih hsd
  rw [hv d hsd, L.view_eq d, foldTree_node]
  exact congrArg (m.step (L.kind d))
    (funext fun i => ih (L.src d i) ⟨i, rfl⟩ (L.src_seen hsd i))

/-- Evaluating `m.step` on a partial history `v` (arbitrary outside `H.seen s`) for a fresh step
event `e` equals the global fold `foldTree m.step (L.view e)`. -/
theorem step_eval_eq_fold {M : Type u} {L : Wiring H P} {m : Machine P M}
    {s y : S} {v : E → M} {e : E}
    (hv : RunsOn L m s v) (hsy : D.step s y) (hnse : ¬ H.seen s e) (hye : H.seen y e) :
    m.step (L.kind e) (fun i => v (L.src e i)) = foldTree m.step (L.view e) := by
  rw [L.view_eq e, foldTree_node]
  exact congrArg (m.step (L.kind e))
    (funext fun i => runsOn_eq_fold hv (L.src_seen_of_step hsy hnse hye i))

end

end Intrinsic.Repair
