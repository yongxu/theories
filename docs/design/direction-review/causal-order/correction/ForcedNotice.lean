import ChainLag

/-!
# ForcedNotice: Exact Characterization of Mandatory Side-Channel Notices under Causal-Chain Lag

Characterizes which side-channel reports must appear in every reading admissible under `chainLag`,
where the candidate action's own feed view cannot lag while side-channel notices lag by causal
successor chain length:
- `forced`: reports along `C` from events that are either strict causal predecessors of `d` or
  `n`-mature at `x`.
- `least_chain`: when `d` is available at `x`, `(I.view d, forced I C n x d)` is itself an
  admissible `chainLag` reading and its notice set is contained in every admissible `chainLag`
  reading's notice set.
- `forced_iff`: a report appears in every admissible `chainLag` reading at `(x, d)` iff it is
  `forced`.
- `sinks_bare`: if every event visible along `C` is causally maximal (a sink), then at lag `n + 1`
  the bare reading `bare (I.view d)` is admissible.

Scope note: this establishes only individual forced message arrival and the existence of a least
simultaneously readable notice set; it does not claim that every larger notice set is an admissible
snapshot, nor that this lag law follows from the bare causal partial order alone.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- Side-channel reports forced to appear at `(x, d)` under causal-chain lag `n`: reports along `C`
from strict causal predecessors of `d` or `n`-mature events of `x`. -/
def forced (I : Feed H) (C : E → E → Prop) (n : Nat) (x : S) (d : E) (p : Report.{u}) : Prop :=
  ∃ e, C e d ∧ (H.net.prec e d ∨ Mature H x n e) ∧ I.view e = p

/-- When `d` is available at `x`, `(I.view d, forced I C n x d)` is an admissible `chainLag`
reading whose notice set is minimal among all `chainLag` readings at `(x, d)`. -/
theorem least_chain (I : Feed H) (C : E → E → Prop) (n : Nat) {x : S} {d : E}
    (a : Available H d x) :
    chainLag I C n x d (I.view d, forced I C n x d) ∧
      ∀ o, chainLag I C n x d o → ∀ p, forced I C n x d p → o.2 p := by
  have hrx : Ready H.net (H.seen x) d :=
    let ⟨_, h⟩ := a
    AddsOne.ready h
  constructor
  · have hsub : ∀ e, (H.net.prec e d ∨ Mature H x n e) → H.seen x e := fun e h =>
      h.elim (hrx.2 e) mature_seen
    have hdown : Down H.net (fun e => H.net.prec e d ∨ Mature H x n e) := by
      intro _ _ hpq hq
      cases hq with
      | inl hqd => exact Or.inl (H.net.precTrans hpq hqd)
      | inr hqm => exact Or.inr (mature_down H x n hpq hqm)
    rcases H.realize x (fun e => H.net.prec e d ∨ Mature H x n e) hsub hdown with ⟨z, hz⟩
    have hzx : D.Reach z x :=
      (H.reach_iff z x).mpr fun e hze => hsub e ((hz e).mp hze)
    have hrz : Ready H.net (H.seen z) d :=
      ⟨fun hzd => hrx.1 (hsub d ((hz d).mp hzd)), fun e hed => (hz e).mpr (Or.inl hed)⟩
    rcases (available_iff hrx).mp a with ⟨w, hxw, hdw⟩
    have haz : Available H d z := (available_iff hrz).mpr ⟨w, hzx.trans hxw, hdw⟩
    have hnot : notice C (record H I.view z) d = forced I C n x d := by
      funext _
      apply propext
      constructor
      · rintro ⟨e, hed, hze, hvp⟩
        exact ⟨e, hed, (hz e).mp hze, hvp⟩
      · rintro ⟨e, hed, hU, hvp⟩
        exact ⟨e, hed, (hz e).mpr hU, hvp⟩
    have hobs : observation I C z d = (I.view d, forced I C n x d) :=
      congrArg (Prod.mk (I.view d)) hnot
    exact ⟨z, Or.inr haz, hzx, fun e hm => (hz e).mpr (Or.inr hm), hobs⟩
  · intro o ho p hp
    rcases ho with ⟨z, hz, _, hcov, rfl⟩
    rcases hp with ⟨e, hed, hU, rfl⟩
    refine ⟨e, hed, ?_, rfl⟩
    rcases hU with hprec | hm
    · rcases hz with rfl | haz'
      · exact hrx.2 e hprec
      · have hrz' : Ready H.net (H.seen z) d :=
          let ⟨_, h⟩ := haz'
          AddsOne.ready h
        exact hrz'.2 e hprec
    · exact hcov e hm

/-- A report `p` appears in every admissible `chainLag` reading at `(x, d)` iff `forced I C n x d p`. -/
theorem forced_iff (I : Feed H) (C : E → E → Prop) (n : Nat) {x : S} {d : E}
    (a : Available H d x) (p : Report.{u}) :
    (∀ o, chainLag I C n x d o → o.2 p) ↔ forced I C n x d p := by
  rcases least_chain I C n a with ⟨hlag, hmin⟩
  exact ⟨fun hall => hall _ hlag, fun hf o ho => hmin o ho p hf⟩

/-- If every event visible along `C` has no strict causal successor, then at lag `n + 1` the bare
reading `bare (I.view d)` is admissible under `chainLag`. -/
theorem sinks_bare (I : Feed H) {C : E → E → Prop}
    (sinks : ∀ e d, C e d → ∀ f, ¬H.net.prec e f)
    (n : Nat) {x : S} {d : E} (a : Available H d x) :
    chainLag I C (n + 1) x d (bare (I.view d)) := by
  have hfalse : forced I C (n + 1) x d = fun _ => False := by
    funext _
    apply propext
    refine ⟨?_, False.elim⟩
    rintro ⟨e, hed, hprec | hm, _⟩
    · exact sinks e d hed d hprec
    · rcases hm with ⟨f, hef, _⟩
      exact sinks e d hed f hef
  have hlag := (least_chain I C (n + 1) a).1
  rw [hfalse] at hlag
  exact hlag

end Intrinsic.Repair
