import ReleaseCriterion
import AfterEither
import ThreeOutputs
import PanelState

/-!
# PublicRelease: Downstream Release Criterion on the `sent` Channel

Applies the duplicate-replay release criterion (`ReleaseCriterion`) to the sink-wired public
channel `publish out`:
- `publish out` routes `some (out e)` when `sent e = true` and `none` otherwise.
- Under `Anchored B`, `sent` coincides with the pure causal-order sink channel
  `outputs B.grow.model` (`Background.sent_iff`); without `Anchored B`, `sent` is simply an
  explicit physical wiring predicate.
- `BeforeJob.different`: if `c` precedes an admitted `job T` step along a reachable gated history
  and `sent c = true`, operability of `seen · (job T)` requires `out (job T) ≠ out c`.
- `Background.blind`: any set-valued immediate-predecessor signal assignment (`Signals`) followed
  by `send` fails operability for `job T`, since `v (job T) = v (.inr first)`.
- `Background.resume_iff`: operability of `seen · (job T)` on `publish out` holds iff `out (job T)`
  is distinct from all four receipt outputs (`first`, `second`, `report`, and `review`).
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint Receipt

universe u

/-- Public release route gated by the explicit wiring predicate `sent` (which coincides with the
pure order-theoretic sink channel `outputs B.grow.model` under `Anchored B` via
`Background.sent_iff`). -/
def publish {T W : Type u} (out : Node (Plus T) → W) (e : Node (Plus T)) : Option W :=
  if sent e then some (out e) else none

/-- Any wired event `c` already seen before a reachable admitted `job T` step must emit a value
distinct from `out (job T)` for `seen · (job T)` to be operable under duplicate replay. -/
theorem BeforeJob.different {T U W : Type u} {B : Background T}
    {gate : Cut B.grow → Node (Plus T) → Prop} {c : Node (Plus T)} {L : System U}
    (prod : ∃ q, L.step L.root q ∧ L.root ≠ q) {out : Node (Plus T) → W}
    (pre : BeforeJob B gate c) (hs : sent c = true)
    (live : Operable B.grow.model gate (publish out) True L
      (fun x => B.grow.model.seen x (job T))) :
    out (job T) ≠ out c := by
  rcases pre with ⟨x, y, hx, hxc, hadd, hg⟩
  rcases live.fresh prod hx hadd hg (fun h => hadd.2.1 (h.mpr hadd.2.2)) with ⟨m, hm, hfresh⟩
  have hpub_job : publish out (job T) = some (out (job T)) := if_pos (rfl : sent (job T) = true)
  have hpub_c : publish out c = some (out c) := if_pos hs
  rw [hpub_job] at hm
  injection hm with hm'
  intro heq
  apply hfresh c hxc
  rw [hpub_c, ← heq, hm']

/-- Under any `Backup` controller, any set-updated immediate-predecessor signal assignment `v`
composed with `send` cannot make `seen · (job T)` operable on `publish`, because
`v (job T) = v (.inr first)`. -/
theorem Background.blind {T U : Type u} (B : Background T) {L : System U}
    (prod : ∃ q, L.step L.root q ∧ L.root ≠ q)
    {I : Feed B.grow.model} {C : Node (Plus T) → Node (Plus T) → Prop}
    {gate : Cut B.grow → Node (Plus T) → Prop} (run : Backup B I C gate)
    {M W : Type u} {up : (M → Prop) → M} {v : Node (Plus T) → M}
    (hv : Signals (immediate B.grow.model) up v) (send : M → W) :
    ¬Operable B.grow.model gate (publish (fun e => send (v e))) True L
      (fun x => B.grow.model.seen x (job T)) := by
  intro live
  exact (B.before_both run).1.different prod rfl live
    (congrArg send ((at_one hv B.job_short).trans (at_one hv B.endpoint_heights.1).symm))

/-- Under any `Backup` controller and a productive downstream root, operability of `seen · (job T)`
over `publish out` is equivalent to `out (job T)` being distinct from all four receipt outputs
`out (.inr first)`, `out (.inr second)`, `out (.inr report)`, and `out (.inr review)`. -/
theorem Background.resume_iff {T U : Type u} (B : Background T) {L : System U}
    (prod : ∃ q, L.step L.root q ∧ L.root ≠ q)
    {I : Feed B.grow.model} {C : Node (Plus T) → Node (Plus T) → Prop}
    {gate : Cut B.grow → Node (Plus T) → Prop} (run : Backup B I C gate)
    {W : Type u} (out : Node (Plus T) → W) :
    Operable B.grow.model gate (publish out) True L (fun x => B.grow.model.seen x (job T)) ↔
      out (job T) ≠ out (.inr first) ∧ out (job T) ≠ out (.inr second) ∧
        out (job T) ≠ out (.inr report) ∧ out (job T) ≠ out (.inr review) := by
  constructor
  · intro live
    rcases B.before_both run with ⟨h1, h2⟩
    rcases B.delivery run with ⟨_, _, _, _, _, _, _, j, l, t⟩
    have hj_reach : (gated B.grow.model gate).Reach B.grow.world.root j :=
      Reach.tail t.race.firstOutcome ⟨fixup T, t.repair, t.enabled⟩
    have hjq : B.grow.model.seen j (.inr report) :=
      (t.repair.seen (.inr report)).mpr (Or.inl
        ((t.race.late.seen (.inr report)).mpr (Or.inl
          ((t.race.actFirst.seen (.inr report)).mpr (Or.inl t.turn.forward.first.2.2)))))
    have hjs : B.grow.model.seen j (.inr review) :=
      (t.repair.seen (.inr review)).mpr (Or.inl t.race.late.2.2)
    have hq : BeforeJob B gate (.inr report) := ⟨j, l, hj_reach, hjq, t.perform, t.permitted⟩
    have hs : BeforeJob B gate (.inr review) := ⟨j, l, hj_reach, hjs, t.perform, t.permitted⟩
    exact ⟨h1.different prod rfl live, h2.different prod rfl live,
      hq.different prod rfl live, hs.different prod rfl live⟩
  · rintro ⟨h1, h2, hq, hs⟩
    refine release_marker (m := out (job T)) prod ?_
    intro e
    constructor
    · intro he
      cases e with
      | inr t =>
        have hp : publish out (.inr t) = some (out (.inr t)) := if_pos rfl
        rw [hp] at he
        injection he with he'
        cases t with
        | first => exact False.elim (h1 he'.symm)
        | second => exact False.elim (h2 he'.symm)
        | report => exact False.elim (hq he'.symm)
        | review => exact False.elim (hs he'.symm)
      | inl a =>
        cases a with
        | inl b =>
          have hp : publish out (.inl (.inl b)) = none := if_neg (by intro h; cases h)
          rw [hp] at he
          cases he
        | inr a =>
          cases a with
          | repair =>
            have hp : publish out (.inl (.inr .repair)) = none := if_neg (by intro h; cases h)
            rw [hp] at he
            cases he
          | nextTask => rfl
    · intro he
      subst he
      exact if_pos (rfl : sent (job T) = true)

end Intrinsic.Repair.Expansion
