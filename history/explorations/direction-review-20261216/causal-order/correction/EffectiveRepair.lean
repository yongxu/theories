import FiveSignals
import FiveNecessary
import AfterDelivery
import AlphabetSize

/-!
# EffectiveRepair: Uniform Five-Signal Realization on the Anchored Expansion Family

Shows that the single fixed anonymous five-signal update rule `update5` paired with the single
fixed local readout `readFive` (neither depending on graph or event names) realizes `Backup`
and operational five-signal execution uniformly across every anchored `Expansion` background:
- `readFive` specializes `address` to the five fixed `Letter` constants `.low`, `.two`, `.mixed`,
  `.plain`, `.root`.
- `operate` instantiates `runOn` on `outputs B.grow.model` with `readFive`.
- `Background.codes` fixes `v (fixup T) = .root`, `v (job T) = .low`, and `Adequate v` for every
  `Signals (immediate B.grow.model) update5 v`.
- `Background.implements` proves `Backup B (immediate B.grow.model) (outputs B.grow.model) (operate B v)`
  under `Anchored B`.
- `five_sufficient` establishes `CoversFamily update5.{u}`, matching the five-signal lower bound
  in `FiveNecessary`.
- `Background.operational` compiles `operate B v` into a 5-signal operational `Realized` execution.
- `working_family` combines `three_chains`, `signals_exist`, `Background.implements`, and
  `Background.delivery` to witness a non-vacuous anchored `Expansion` background with a complete
  `Delivery` run.

Scope and boundaries (核验界限):
- 本模块核验的是给定终端旁路（`outputs B.grow.model`）、指定可控事件
  （`first`、`second`、`fixup T`）、精确读数与预置决策目标（`wanted` / `access`）。
- 所用谓词与更新规则为经典逻辑定义（`Classical.propDecidable`）。
- 五个值（`Letter`）限制的是单个事件发出的信号值，不限制全局历史记录 `record` 的大小或状态空间。
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint

universe u

variable {T : Type u}

/-- Fixed anonymous local readout over the five-element alphabet `Letter`, independent of graph
and event names. -/
def readFive : Letter.{u} → (Letter.{u} → Prop) → Prop :=
  address .low .two .mixed .plain .root

/-- Uniform local-feedback gate on `outputs B.grow.model` controlling `first`, `second`, and
`fixup T` via the fixed readout `readFive`. -/
abbrev operate (B : Background T) (v : Node (Plus T) → Letter.{u}) :=
  runOn B.grow.model (outputs B.grow.model) (.inr first) (.inr second) (fixup T) v readFive

/-- Every `update5` signal assignment on `B.grow.model` maps `fixup T` to `.root`, `job T` to
`.low`, and satisfies `Adequate v`. -/
theorem Background.codes (B : Background T) {v : Node (Plus T) → Letter.{u}}
    (hv : Signals (immediate B.grow.model) update5 v) :
    v (fixup T) = .root ∧ v (job T) = .low ∧ Adequate v := by
  rcases B.grow.five hv with ⟨h1, h2, hq, hs⟩
  have hfix0 : height B.grow.model (fixup T) = 0 := by
    rcases height_cases B.grow.model (fixup T) with h0 | ⟨d, hd, _⟩
    · exact h0
    · exact False.elim (B.fixup_source d hd)
  have hr : v (fixup T) = .root := (at_zero hv hfix0).trans bottom5
  have hj : v (job T) = .low :=
    ((at_one hv B.job_short).trans (at_one hv B.endpoint_heights.1).symm).trans h1
  refine ⟨hr, hj, ?_⟩
  unfold Adequate DistinctFour
  simp [h1, h2, hq, hs, hr]

/-- Under `Anchored B`, any `update5` signal assignment paired with the fixed readout `readFive`
implements `Backup` on `outputs B.grow.model`. -/
theorem Background.implements (B : Background T) (trim : Anchored B)
    {v : Node (Plus T) → Letter.{u}}
    (hv : Signals (immediate B.grow.model) update5 v) :
    Backup B (immediate B.grow.model) (outputs B.grow.model) (operate B v) := by
  rcases B.grow.five hv with ⟨h1, h2, hq, hs⟩
  rcases B.codes hv with ⟨hr, hj, had⟩
  have hrun := B.reserve.by_values hv (B.legible trim had (hj.trans h1.symm))
  rw [h1, h2, hq, hs, hr] at hrun
  exact hrun

/-- The fixed anonymous five-signal rule `update5` covers the entire anchored `Expansion` family
using the single fixed readout `readFive`. -/
theorem five_sufficient : CoversFamily update5.{u} := by
  intro _ B trim
  rcases signals_exist (immediate B.grow.model) update5.{u} with ⟨v, hv⟩
  exact ⟨v, readFive.{u}, hv, B.implements trim hv⟩

/-- Operational five-signal `Realized` execution of `operate B v` on `outputs B.grow.model`. -/
theorem Background.operational (B : Background T) {v : Node (Plus T) → Letter.{u}}
    (hv : Signals (immediate B.grow.model) update5 v) :
    Realized (immediate B.grow.model) (outputs B.grow.model)
      (fun e => ¬(EitherAct (.inr first) (.inr second) e ∨ e = fixup T)) (operate B v) 5 := by
  have hb : ∀ x e, operate B v x e ↔
      (¬(EitherAct (.inr first) (.inr second) e ∨ e = fixup T)) ∨
        readFive (v e) (notice (outputs B.grow.model) (record B.grow.model v x) e) :=
    fun _ _ => Iff.rfl
  refine ⟨Letter.{u}, update5.{u}, readFive.{u}, v, hv,
    ⟨[.root, .low, .plain, .two, .mixed], Nat.le_refl 5, ?_⟩,
    action_iff hv hb, running_root_iff hv hb⟩
  intro m
  cases m with
  | root => exact List.Mem.head _
  | low => exact List.Mem.tail _ (List.Mem.head _)
  | plain => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | two => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | mixed =>
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

/-- Non-vacuous witness of an anchored `Expansion` background admitting an `update5` signal
assignment, a `Backup` realization via `operate B v`, and a complete `Delivery` history.
Verified under the given sink output bypass `outputs B.grow.model`, designated controllable events
`{first, second, fixup T}`, exact signal readouts, and preset decision target (`wanted`/`access`),
with classical predicates; the five-value bound restricts each emitted signal, not the global
history record. -/
theorem working_family :
    ∃ (T : Type u) (B : Background T) (v : Node (Plus T) → Letter.{u}),
      Anchored B ∧ Signals (immediate B.grow.model) update5 v ∧
      Backup B (immediate B.grow.model) (outputs B.grow.model) (operate B v) ∧
      ∃ x y h z i w u' j l, Delivery B (operate B v) x y h z i w u' j l := by
  rcases three_chains.{u} with ⟨T, B, trim⟩
  rcases signals_exist (immediate B.grow.model) update5.{u} with ⟨v, hv⟩
  have run : Backup B (immediate B.grow.model) (outputs B.grow.model) (operate B v) :=
    B.implements trim hv
  exact ⟨T, B, v, trim, hv, run, B.delivery run⟩

end Intrinsic.Repair.Expansion
