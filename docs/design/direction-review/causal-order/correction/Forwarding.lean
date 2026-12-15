import UsableAfter
import AlreadyRead
import EvidenceLeft

/-!
# Forwarding: Post-Hoc Recovery Under Downstream Handoff

Strengthens the `Backup` post-hoc recovery criterion on `B.grow.model` by requiring that,
whenever a commitment `c` is recovered via `access B.grow.model (job T)`, its forwarded output
`out c` is also compatible with `out (job T)` under `AllReceivers`:
- `Transferable` packages this strengthened `Joint` mandate for an output map `out`.
- `Background.transferable_iff` proves that for any uniform anonymous signal assignment `v` over
  `immediate B.grow.model` and any forwarding map `send : M → W`, the same controller `gate`
  satisfies `Transferable` iff it satisfies `Backup` and `send` merges `v (.inr second)` with
  `v (.inr first)`.
- `Background.forwarding_iff` combines this with `Background.machine_iff` on the sink output bus
  `outputs B.grow.model`: a `runOn` controller realizing `Transferable` exists iff `Adequate v`
  and `send (v (.inr second)) = send (v (.inr first))`.
- `Background.raw_fails` shows that forwarding the raw signal `v` itself (`send := id`) cannot
  satisfy `Transferable` for any `runOn` controller, because `Background.four_values` requires
  `v (.inr first) ≠ v (.inr second)`.

Scope boundaries:
- The universal quantification in `AllReceivers` ranges only over handing the two designated
  interface outputs (`out c` and `out (job T)`) to an arbitrary determinate (possibly partial)
  well-founded receiver diagram that retains an already-read old input; it does not claim that
  every individual receiver requires equality.
- This does not claim that every output event is filtered and forwarded downstream.
- The same actual signal assignment `v` is fixed by `runOn` for both internal control and
  forwarding via `send`, and nothing here claims how `send` is learned.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System Intrinsic.Repair.Handoff EndPoint

universe u

variable {T M W : Type u}

/-- A `Joint` controller governing `{first, second}` and `{fixup T}` against
`disputed B.grow.model (.inr report) (.inr review)` whose post-hoc recovery criterion requires both
`access B.grow.model (job T)` and universal post-consumption compatibility `AllReceivers` between
`out c` and `out (job T)`. -/
abbrev Transferable (B : Background T) (I : Feed B.grow.model)
    (C : Node (Plus T) → Node (Plus T) → Prop) (out : Node (Plus T) → W)
    (gate : Cut B.grow → Node (Plus T) → Prop) : Prop :=
  Joint I C (EitherAct (.inr first) (.inr second)) (fun d => d = fixup T)
    (wanted (.inr first) (.inr second) (disputed B.grow.model (.inr report) (.inr review)))
    (fun x c => access B.grow.model (job T) x c ∧ AllReceivers (out c) (out (job T))) gate

variable (B : Background T) {C : Node (Plus T) → Node (Plus T) → Prop}
  {v : Node (Plus T) → M} {up : (M → Prop) → M}

/-- For a uniform anonymous signal assignment `v` over `immediate B.grow.model` and any forwarding
map `send : M → W`, the same controller `gate` satisfies `Transferable` iff it satisfies `Backup`
and `send` equates `v (.inr second)` with `v (.inr first)`. -/
theorem Background.transferable_iff (send : M → W)
    {gate : Cut B.grow → Node (Plus T) → Prop} (hv : Signals (immediate B.grow.model) up v) :
    Transferable B (immediate B.grow.model) C (fun c => send (v c)) gate ↔
    Backup B (immediate B.grow.model) C gate ∧ send (v (.inr second)) = send (v (.inr first)) := by
  have jobEq : v (job T) = v (.inr first) :=
    (at_one hv B.job_short).trans (at_one hv B.endpoint_heights.1).symm
  have hsteady : NoRelabel B.grow.model (EitherAct (.inr first) (.inr second))
      (fun d => d = fixup T)
      (wanted (.inr first) (.inr second) (disputed B.grow.model (.inr report) (.inr review))) :=
    paired_stable (repair := fun d => d = fixup T) (by intro h; cases h) (by intro h; cases h)
  have hstr :=
    strengthen_iff (Q := fun c => AllReceivers (send (v c)) (send (v (job T))))
      (fixed := access B.grow.model (job T)) (gate := gate)
      B.grow.exclusive (fun _ _ _ h1 h2 _ _ => h1.trans h2.symm) hsteady
  constructor
  · intro ht
    rcases hstr.mp ht.2 with ⟨hreact, hQ⟩
    have run : Backup B (immediate B.grow.model) C gate := ⟨ht.1, hreact⟩
    rcases B.delivery run with ⟨_, _, _, _, _, w, _, _, _, t⟩
    have hnw : ¬wanted (.inr first : Node (Plus T)) (.inr second)
        (disputed B.grow.model (.inr report) (.inr review)) w (.inr second) := by
      rintro (⟨hba, _⟩ | ⟨_, hdw⟩)
      · cases hba
      · exact hdw.2 t.race.late.2.2
    have hall : AllReceivers (send (v (.inr second))) (send (v (job T))) :=
      hQ (.inr second) ⟨Or.inr rfl, w, t.race.firstOutcome, t.race.possible.2.2, hnw⟩
    exact ⟨run, ((all_receivers_iff _ _).mp hall).trans (congrArg send jobEq)⟩
  · rintro ⟨run, hEq⟩
    refine ⟨run.1, hstr.mpr ⟨run.2, ?_⟩⟩
    intro c hexp
    rcases hexp.1 with rfl | rfl
    · exact (all_receivers_iff _ _).mpr (congrArg send jobEq).symm
    · exact (all_receivers_iff _ _).mpr (hEq.trans (congrArg send jobEq).symm)

/-- Over the sink output bus `outputs B.grow.model` under `Anchored B`, a `runOn` controller
realizing `Transferable` for `fun c => send (v c)` exists iff `Adequate v` and `send` equates
`v (.inr second)` with `v (.inr first)`. -/
theorem Background.forwarding_iff (send : M → W) (trim : Anchored B)
    (hv : Signals (immediate B.grow.model) up v) :
    (∃ read, Transferable B (immediate B.grow.model) (outputs B.grow.model)
      (fun c => send (v c))
      (runOn B.grow.model (outputs B.grow.model) (.inr first) (.inr second) (fixup T) v read)) ↔
    Adequate v ∧ send (v (.inr second)) = send (v (.inr first)) := by
  constructor
  · rintro ⟨read, ht⟩
    rcases (B.transferable_iff send hv).mp ht with ⟨run, hEq⟩
    exact ⟨(B.machine_iff trim hv).mp ⟨read, run⟩, hEq⟩
  · rintro ⟨ha, hEq⟩
    rcases (B.machine_iff trim hv).mpr ha with ⟨read, run⟩
    exact ⟨read, (B.transferable_iff send hv).mpr ⟨run, hEq⟩⟩

/-- Forwarding the raw signal `v` directly (`send := id`) fails `Transferable` for every `runOn`
controller, since internal `Backup` control already forces `v (.inr first) ≠ v (.inr second)`. -/
theorem Background.raw_fails (hv : Signals (immediate B.grow.model) up v)
    (read : M → (M → Prop) → Prop) :
    ¬Transferable B (immediate B.grow.model) C v
      (runOn B.grow.model C (.inr first) (.inr second) (fixup T) v read) := by
  intro ht
  rcases (B.transferable_iff id hv).mp ht with ⟨run, hEq⟩
  exact (B.four_values run).1 hEq.symm

end Intrinsic.Repair.Expansion
