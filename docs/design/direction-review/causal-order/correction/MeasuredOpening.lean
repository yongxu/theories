import ActualAccess
import WorkingRule

/-!
# MeasuredOpening: Reopening an Actionable Follow-Up Job and Finite-Signal Realization

Specializes the post-hoc recovery mechanism in `B.grow.model` to show that the newly enabled
consequence is an actionable, admitted follow-up step (`job T`), that the repair step `fixup T`
alone is insufficient, and that every `Backup` controller admits a finite-signal operational run:
- `Delivery` packages one gated history from the root connecting a `Turn` and irreversible `Race`
  (leading to the premature-commitment outcome `w` where `access B.grow.model (job T) w (.inr second)`
  fails) to an admitted `fixup T` repair step (`w → j`) and an immediately permitted `job T` step
  (`j → l`).
- `Background.delivery` derives `Delivery` for any `Backup` controller from `B.corrected`.
- `Background.opens_job` follows as a short corollary of `Background.delivery`, recovering the
  downstream availability, reachability, persistence of `second`, and exclusion of `first`.
- `Background.not_by_itself` exhibits an ungated physical step from `B.grow.world.root` taking
  `fixup T` alone to a state `j` where `access B.grow.model (job T) j (.inr second)` still fails,
  because `job T` also depends on at least one strict background predecessor of `B.d`.
- `Background.finite_run` constructs a finite list covering all of `Node (Plus T)` from
  `B.grow.finite` and compiles any `Backup` controller into an operational `Realized` execution.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

variable {T : Type u}

/-- Witness along one gated history from the root connecting a `Turn` and irreversible `Race`
(leading to the premature-commitment outcome `w` where `job T` is not yet accessible) to an
admitted `fixup T` repair step (`w → j`) and an immediately permitted `job T` step (`j → l`). -/
structure Delivery (B : Background T) (gate : Cut B.grow → Node (Plus T) → Prop)
    (x y v z i w u j l : Cut B.grow) : Prop where
  turn : Turn B.grow.model gate (.inr first) (.inr second) (.inr report) (.inr review) x y v z
  race : Race B.grow.model gate (.inr first) (.inr second) (.inr review) y z i w u
  closed : ¬access B.grow.model (job T) w (.inr second)
  repair : AddsOne B.grow.model (fixup T) w j
  enabled : gate w (fixup T)
  perform : AddsOne B.grow.model (job T) j l
  permitted : gate j (job T)
  reached : (gated B.grow.model gate).Reach B.grow.world.root l

/-- Under any `Backup` controller, along one gated history from the root, a `Turn` and irreversible
`Race` lead to the premature-commitment outcome `w` where `job T` is inaccessible, followed by an
admitted `fixup T` step `w → j` and an admitted `job T` step `j → l`. -/
theorem Background.delivery (B : Background T) {I : Feed B.grow.model}
    {C : Node (Plus T) → Node (Plus T) → Prop} {gate : Cut B.grow → Node (Plus T) → Prop}
    (run : Backup B I C gate) :
    ∃ x y v z i w u j l, Delivery B gate x y v z i w u j l := by
  let H := B.grow.model
  rcases B.corrected run with
    ⟨x, y, v, z, i, w, u, d, j, _, turn, race, hnotfix, hd, hdw, hgw, _, _, _, _, _, _, _, _⟩
  subst hd
  have hwb : H.seen w (.inr second) := race.possible.2.2
  have hnwj : ¬ H.seen w (job T) := fun h => hnotfix (Or.inl h)
  have hjb : H.seen j (.inr second) := (hdw.seen (.inr second)).mpr (Or.inl hwb)
  have hnj : ¬ H.seen j (job T) := by
    intro hjj
    rcases (hdw.seen (job T)).mp hjj with hwj | hEq
    · exact hnwj hwj
    · cases hEq
  have hready : Ready H.net (H.seen j) (job T) := by
    refine ⟨hnj, fun p hp => ?_⟩
    rcases B.reserve.other p hp with rfl | ⟨hpb, _⟩
    · exact hdw.2.2
    · exact H.down j hpb hjb
  rcases B.reserve.readyK j hready with ⟨l, hjl⟩
  have hgj : gate j (job T) :=
    run.free j (job T) (by rintro (h | h) <;> cases h) (by intro h; cases h)
  have hgl : (gated H gate).Reach B.grow.world.root l :=
    Reach.tail (Reach.tail race.firstOutcome ⟨fixup T, hdw, hgw⟩) ⟨job T, hjl, hgj⟩
  exact ⟨x, y, v, z, i, w, u, j, l, ⟨turn, race, hnotfix, hdw, hgw, hjl, hgj, hgl⟩⟩

/-- Under any `Backup` controller, along one gated history from the root, `job T` is initially
unavailable at the premature-commitment outcome `w`, an admitted `fixup T` step `w → j` renders
`job T` available and admitted (`j → l`), and at `l` the earlier commitment `second` persists
while `first` remains permanently excluded. -/
theorem Background.opens_job (B : Background T) {I : Feed B.grow.model}
    {C : Node (Plus T) → Node (Plus T) → Prop} {gate : Cut B.grow → Node (Plus T) → Prop}
    (run : Backup B I C gate) :
    let H := B.grow.model
    ∃ w j l, (gated H gate).Reach B.grow.world.root w ∧ H.seen w (.inr second) ∧ H.seen w (.inr review) ∧
      ¬ Available H (job T) w ∧ AddsOne H (fixup T) w j ∧ gate w (fixup T) ∧
      AddsOne H (job T) j l ∧ gate j (job T) ∧ (gated H gate).Reach B.grow.world.root l ∧
      H.seen l (.inr second) ∧ ¬H.seen l (.inr first) := by
  intro H
  rcases B.delivery run with ⟨_, _, _, _, _, w, _, j, l, d⟩
  have hwb : H.seen w (.inr second) := d.race.possible.2.2
  have hjb : H.seen j (.inr second) := (d.repair.seen (.inr second)).mpr (Or.inl hwb)
  have hlb : H.seen l (.inr second) :=
    (AddsOne.seen (H := H) (e := job T) d.perform (.inr second)).mpr (Or.inl hjb)
  have hwl : B.grow.world.Reach w l := Reach.tail (Reach.ofStep d.repair.1) d.perform.1
  exact ⟨w, j, l, d.race.firstOutcome, hwb, d.race.late.2.2,
    fun h => d.closed (Or.inr h), d.repair, d.enabled, d.perform, d.permitted, d.reached,
    hlb, d.race.irreversible l hwl⟩

/-- Along an ungated physical trajectory from `B.grow.world.root`, taking `fixup T` alone is not
enough to open `job T`: `job T` also requires at least one strict background predecessor of `B.d`,
so `access B.grow.model (job T) j (.inr second)` still fails after `fixup T` occurs by itself. -/
theorem Background.not_by_itself (B : Background T) :
    ∃ j, AddsOne B.grow.model (fixup T) B.grow.world.root j ∧
      ¬ access B.grow.model (job T) j (.inr second) := by
  rcases B.reserve.readyR B.grow.world.root (B.grow.model.empty (fixup T)) with ⟨j, hj⟩
  refine ⟨j, hj, ?_⟩
  intro hacc
  rcases B.hasD with ⟨v, hv⟩
  have hprec : B.grow.model.net.prec (.inl (.inl v)) (job T) :=
    (B.job_prior (.inl (.inl v))).mpr (Or.inr ⟨v, rfl, hv⟩)
  have hvj : B.grow.model.seen j (.inl (.inl v)) := by
    rcases hacc with hjj | ⟨_, hadd⟩
    · exact B.grow.model.down j hprec hjj
    · exact (AddsOne.ready (H := B.grow.model) (e := job T) hadd).2 (.inl (.inl v)) hprec
  rcases (AddsOne.seen (H := B.grow.model) (e := fixup T) hj (.inl (.inl v))).mp hvj with hroot | hEq
  · exact B.grow.model.empty (.inl (.inl v)) hroot
  · cases hEq

/-- Every `Backup` controller over the finite node universe `Node (Plus T)` admits an operational
finite-signal `Realized` execution. -/
theorem Background.finite_run (B : Background T) {I : Feed B.grow.model}
    {C : Node (Plus T) → Node (Plus T) → Prop} {gate : Cut B.grow → Node (Plus T) → Prop}
    (run : Backup B I C gate) :
    ∃ n, Realized I C (fun e => ¬ (EitherAct (.inr first) (.inr second) e ∨ e = fixup T)) gate n := by
  rcases B.grow.finite with ⟨xs, hxs⟩
  let ys : List (Node (Plus T)) :=
    xs.map Sum.inl ++ [.inr first, .inr second, .inr report, .inr review]
  have hall : ∀ e : Node (Plus T), e ∈ ys := by
    intro e
    rw [List.mem_append]
    cases e with
    | inl i =>
      exact Or.inl (List.mem_map.mpr ⟨i, hxs i True.intro, rfl⟩)
    | inr t =>
      refine Or.inr ?_
      cases t with
      | first => exact List.Mem.head _
      | second => exact List.Mem.tail _ (List.Mem.head _)
      | report => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | review => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hcov : Covers I C (fun e => ¬ (EitherAct (.inr first) (.inr second) e ∨ e = fixup T)) ys :=
    { down := fun _ _ d _ => hall d
      site := fun e _ => hall e
      sources := fun _ _ d _ => hall d }
  rcases (finite_feedback_iff hcov).mp run.1 with ⟨V, up, test, v, hsig, hgate, hsize⟩
  exact ⟨ys.length + 1, V, up, test, v, hsig, hsize, action_iff hsig hgate, running_root_iff hsig hgate⟩

end Intrinsic.Repair.Expansion
