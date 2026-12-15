import PanelDecision
import StorageBound
import ReplayPanel

/-!
# OnlineControl: Sharp Streaming Memory Bounds on the Anchored Expansion Family

Connects the panel-based online summary (`PanelDecision`), the general streaming state-separation
lower bounds (`StorageBound`), and the concrete four-state (`cyclic`) and seven-state (`replay`)
panels:
- `Background.reader` packages any `Panel V` as a streaming `Reader` for `operate B v` on the
  watched events `watched T` (`first`, `second`, and `fixup T`).
- `Background.repeats` lifts `Retries P` to duplicate-message tolerance (`Repeats`).
- `Background.streaming` shows that `monitored` starting from `P.pack false false false false`
  reaches the exact same `Cut B.grow` states as `gated B.grow.model (operate B v)`.
- `Background.bounds` proves that any streaming `Reader` realizing a `Backup` controller on
  `B.grow.model` must distinguish at least 4 internal memory states in `V`, and at least 7
  internal memory states when `report` and `review` (`q, s`) may repeat (`RepeatsOn`).
- `Background.sharp` instantiates the matching upper bounds with the 4-state `cyclic` panel
  (`Residue`) and the 7-state duplicate-tolerant `replay` panel (`Register`).

Scope and boundaries (核验界限):
- 4 与 7 计数的是流式控制器内部记忆/摘要类型 `V` 的可区分状态数，不同于单个事件发出的消息值数
  （5 个 `Letter` 值），也不同于底层系统的全部历史状态空间（`Cut B.grow`）。
- 上界（`cyclic`、`replay`）针对同一受控系统 `operate B v` 在受控事件 `watched T` 上的每个实际
  可用提议（`Available B.grow.model d x`）均符合，且依赖指定的初始摘要
  `P.pack false false false false`。
- 未声称对未实际提议/空读场景、延迟或乱序投递、或任意初值可行；其中 4 状态 `cyclic` 仅在每个
  事件信号单次投递时成立，7 状态 `replay` 额外覆盖已见事件的重复投递（`Repeats`）。
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint

universe u

variable {T V : Type u}

private theorem marked_root (B : Background T) (e : EndPoint) :
    marked B B.grow.world.root e = false := by
  cases h : marked B B.grow.world.root e
  · rfl
  · have hseen : B.grow.model.seen B.grow.world.root (.inr e) :=
      (marked_iff B B.grow.world.root e).mp h
    simp [B.grow.model.empty] at hseen

/-- The panel's prescribed initial memory fits the empty physical history. -/
theorem fits_root (B : Background T) (P : Panel V) (v : Node (Plus T) → Letter.{u}) :
    Fits B P v B.grow.world.root (P.pack false false false false) := by
  refine ⟨Reach.refl B.grow.world.root, fun _ => ?_⟩
  unfold summary
  rw [marked_root B first, marked_root B second, marked_root B report, marked_root B review]

variable (B : Background T) {v : Node (Plus T) → Letter.{u}}

/-- Any `Panel V` implements `operate B v` as a streaming `Reader` on `watched T` from the
initial summary `P.pack false false false false`. -/
theorem Background.reader (trim : Anchored B)
    (hv : Signals (immediate B.grow.model) update5 v) (P : Panel V) :
    Reader B.grow.model (operate B v) (watched T) (forward P v) (answer P v) (Fits B P v) where
  start := ⟨P.pack false false false false, fits_root B P v⟩
  next := fun x m hf d y hadd hgate =>
    ⟨Reach.tail hf.1 ⟨d, hadd, hgate⟩, fun hny => by
      have hnx : ¬B.grow.model.seen x (fixup T) :=
        fun hxr => hny ((hadd.seen (fixup T)).mpr (Or.inl hxr))
      rw [hf.2 hnx]
      exact B.advance hv hadd hny⟩
  answers := fun _ _ hf _ ctl av => B.read_back trim hv hf ctl av

/-- Any panel satisfying `Retries P` tolerates duplicate delivery of already-seen events. -/
theorem Background.repeats (hv : Signals (immediate B.grow.model) update5 v)
    {P : Panel V} (hp : Retries P) :
    Repeats B.grow.model (forward P v) (Fits B P v) := by
  intro x m hf d hd
  refine ⟨hf.1, fun hnx => ?_⟩
  rw [hf.2 hnx]
  exact B.repeat_seen hv hp hnx hd

/-- Running `monitored` with `forward P v` and `answer P v` from `P.pack false false false false`
reaches the exact same `Cut B.grow` states as `gated B.grow.model (operate B v)`. -/
theorem Background.streaming (trim : Anchored B)
    (hv : Signals (immediate B.grow.model) update5 v) (P : Panel V) (x : Cut B.grow) :
    (gated B.grow.model (operate B v)).Reach B.grow.world.root x ↔
      ∃ m, (monitored B.grow.model (watched T) (forward P v) (answer P v)
        (P.pack false false false false)).Reach
        (B.grow.world.root, P.pack false false false false) (x, m) :=
  (B.reader trim hv P).executes (fun _ _ h => Or.inl h) (fits_root B P v) x

/-- Any streaming `Reader` realizing a `Backup` controller on `B.grow.model` must reach at least
4 pairwise distinct internal memory states in `V`, and at least 7 when `report` and `review`
(`q, s`) may repeat (`RepeatsOn`). This counts controller memory states in `V`, distinct from
per-event message values and full system states. -/
theorem Background.bounds {I : Feed B.grow.model} {C : Node (Plus T) → Node (Plus T) → Prop}
    {gate : Cut B.grow → Node (Plus T) → Prop} (run : Backup B I C gate)
    {step : Node (Plus T) → V → V} {read : Node (Plus T) → V → Prop}
    {fits : Cut B.grow → V → Prop}
    (ctl : Reader B.grow.model gate (watched T) step read fits) :
    (∃ vs : List V, vs.length = 4 ∧ vs.Nodup) ∧
    (RepeatsOn B.grow.model (fun d => d = .inr report ∨ d = .inr review) step fits →
      ∃ vs : List V, vs.length = 7 ∧ vs.Nodup) := by
  rcases Joint.full_window run B.grow.exclusive B.reserve.distinct B.grow.openPair
      (fun e he => (B.reserve.outside e he).2.2) B.clear B.reserve.readyR
      (fun _ _ h => B.reserve.requires h) with
    ⟨_, _, _, _, _, _, _, _, _, win⟩
  rcases win.storage ctl (Or.inl (Or.inl rfl)) (Or.inr rfl) with ⟨X, _, h4, h7⟩
  refine ⟨⟨[X, step (.inr report) X, step (.inr second) (step (.inr report) X),
      step (.inr report) (step (.inr first) X)], rfl, h4⟩,
    fun rep => ⟨[X, step (.inr report) X, step (.inr review) (step (.inr report) X),
      step (.inr first) X, step (.inr second) (step (.inr report) X),
      step (.inr report) (step (.inr first) X),
      step (.inr review) (step (.inr second) (step (.inr report) X))], rfl, h7 rep⟩⟩

/-- Sharp upper bounds matching `Background.bounds`: the 4-state `cyclic` panel realizes
`operate B v` under once-delivered signals, and the 7-state `replay` panel realizes `operate B v`
with duplicate-message tolerance (`Repeats`). -/
theorem Background.sharp (trim : Anchored B)
    (hv : Signals (immediate B.grow.model) update5 v) :
    Reader B.grow.model (operate B v) (watched T) (forward cyclic.{u} v) (answer cyclic.{u} v)
      (Fits B cyclic.{u} v) ∧
    Reader B.grow.model (operate B v) (watched T) (forward replay.{u} v) (answer replay.{u} v)
      (Fits B replay.{u} v) ∧
    Repeats B.grow.model (forward replay.{u} v) (Fits B replay.{u} v) :=
  ⟨B.reader trim hv cyclic.{u}, B.reader trim hv replay.{u}, B.repeats hv replay_retries.{u}⟩

end Intrinsic.Repair.Expansion
