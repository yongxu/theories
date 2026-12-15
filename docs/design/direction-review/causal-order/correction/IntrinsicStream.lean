import FromChanges
import WireCount
import VisibleChange
import ThreeOutputs

/-!
# IntrinsicStream: Representation-Free Terminal Receipt Stream from Unlabeled Laws

Transfers first-receipt histories, local physical port multiplicity, and sink-routed
three-output-plus-flag readouts across arbitrary presentations of the same unlabeled transition
system `D`, and recovers `Resolved` on the canonical presentation `P.laws.presentation`:
- `Firsts.rename` and `firsts_rename_iff`: `Firsts` is invariant under the canonical renaming
  `P.rename Q` when the gate and message route commute with renaming.
- `multiple_rename`: local direct-port multiplicity (`Multiple`) is invariant under `P.rename Q`.
- `terminal` and `terminal_rename`: the sink readout emitting `(convey (v d), wireFlag H v d)`
  on causal sinks (`outputs H d d`) and `none` elsewhere is invariant across presentations under
  any `update5` signal assignments.
- `recovered`: global resolvability (`Resolved`) over `terminal P v` is equivalent to `Resolved`
  on the canonical unlabeled-law presentation `Q := P.laws.presentation` for an `update5` signal
  assignment `w`, with the gate explicitly transported along `Q.rename P`.

Scope boundaries (范围说明):
- 门控授权 `g`（在 `Q` 上显式搬运为 `fun x d => g x (Q.rename P d)`）与判定任务 `want` 均由
  原问题外部显式给定并搬运，不由因果序本身导出。
- `terminal` 依赖物理终点接线（`outputs H d d`，即因果汇点接入外发总线）与局部多端口位
  （`wireFlag H v d` / `Multiple H d`，即硬件可区分多个不同直接物理输入端口），二者须在物理上可测。
- `terminal` 与 `wireFlag` 的判定采用经典逻辑定义（`Classical.propDecidable`）。
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System Intrinsic.Repair.Expansion

universe u

section Renaming

variable {S E F M : Type u} {D : System S}

private theorem addsOne_rename (P : Presentation D E) (Q : Presentation D F)
    {d : E} {x y : S} (h : AddsOne P d x y) :
    AddsOne Q (P.rename Q d) x y := by
  unfold AddsOne at h ⊢
  rw [P.seen_rename_iff Q x d, P.seen_rename_iff Q y d] at h
  exact h

/-- First-receipt histories transport along the canonical renaming `P.rename Q` whenever the gate
and message route agree under renaming. -/
theorem Firsts.rename {P : Presentation D E} {Q : Presentation D F}
    {g : S → E → Prop} {j : S → F → Prop}
    {route : E → Option M} {port : F → Option M}
    {x : S} {ls : List M}
    (hx : Firsts P g route x ls)
    (hg : ∀ x e, g x e ↔ j x (P.rename Q e))
    (hv : ∀ e, route e = port (P.rename Q e)) :
    Firsts Q j port x ls := by
  induction hx with
  | start => exact Firsts.start
  | quiet _ hadd hgate hold ih =>
    refine Firsts.quiet ih (addsOne_rename P Q hadd) ((hg _ _).mp hgate) ?_
    intro m hm
    exact hold m ((hv _).trans hm)
  | fresh _ hadd hgate hrd hnot ih =>
    exact Firsts.fresh ih (addsOne_rename P Q hadd) ((hg _ _).mp hgate) ((hv _).symm.trans hrd) hnot

/-- First-receipt histories are equivalent across any two presentations of `D` whose gates and
message routes correspond under `P.rename Q`. -/
theorem firsts_rename_iff (P : Presentation D E) (Q : Presentation D F)
    {g : S → E → Prop} {j : S → F → Prop}
    {route : E → Option M} {port : F → Option M}
    (hg : ∀ x e, g x e ↔ j x (P.rename Q e))
    (hv : ∀ e, route e = port (P.rename Q e))
    (x : S) (ls : List M) :
    Firsts P g route x ls ↔ Firsts Q j port x ls := by
  constructor
  · intro hx
    exact hx.rename hg hv
  · intro hx
    refine hx.rename ?_ ?_
    · intro y f
      have h := hg y (Q.rename P f)
      rw [P.rename_right_inv Q f] at h
      exact h.symm
    · intro f
      have h := hv (Q.rename P f)
      rw [P.rename_right_inv Q f] at h
      exact h.symm

/-- Local physical port multiplicity (`Multiple`) is preserved and reflected by canonical renaming
between presentations of `D`. -/
theorem multiple_rename (P : Presentation D E) (Q : Presentation D F) (d : E) :
    Multiple P d ↔ Multiple Q (P.rename Q d) := by
  constructor
  · rintro ⟨a, b, ha, hb, hne⟩
    refine ⟨P.rename Q a, P.rename Q b,
      (cover_rename_iff P Q a d).mp ha,
      (cover_rename_iff P Q b d).mp hb, ?_⟩
    intro heq
    exact hne (P.rename_injective Q heq)
  · rintro ⟨a, b, ha, hb, hne⟩
    rcases P.rename_surjective Q a with ⟨a', rfl⟩
    rcases P.rename_surjective Q b with ⟨b', rfl⟩
    refine ⟨a', b',
      (cover_rename_iff P Q a' d).mpr ha,
      (cover_rename_iff P Q b' d).mpr hb, ?_⟩
    intro heq
    exact hne (congrArg (P.rename Q) heq)

open Classical in
/-- Sink-routed terminal readout: emits the three-value external output `convey (v d)` paired with
the local multi-port flag `wireFlag H v d` iff `d` is a causal sink (`outputs H d d`). -/
noncomputable def terminal (H : Presentation D E) (v : E → Letter.{u}) (d : E) :
    Option (Output.{u} × Bool) :=
  if outputs H d d then some (convey (v d), wireFlag H v d) else none

/-- The terminal readout `terminal` is invariant under canonical renaming between presentations of
`D` for any `update5` signal assignments. -/
theorem terminal_rename (P : Presentation D E) (Q : Presentation D F)
    {v : E → Letter.{u}} {w : F → Letter.{u}}
    (hv : Signals (immediate P) update5 v) (hw : Signals (immediate Q) update5 w) (d : E) :
    terminal P v d = terminal Q w (P.rename Q d) := by
  classical
  have hsig : v d = w (P.rename Q d) := signals_rename P Q hv hw d
  have hout : outputs P d d ↔ outputs Q (P.rename Q d) (P.rename Q d) := by
    constructor
    · intro h f hf
      rcases P.rename_surjective Q f with ⟨e, rfl⟩
      exact h e ((P.prec_rename_iff Q d e).mpr hf)
    · intro h e he
      exact h (P.rename Q e) ((P.prec_rename_iff Q d e).mp he)
  have hflag : wireFlag P v d = wireFlag Q w (P.rename Q d) := by
    unfold wireFlag
    have hprop : (v d = .low ∧ Multiple P d) ↔
        (w (P.rename Q d) = .low ∧ Multiple Q (P.rename Q d)) := by
      rw [hsig, multiple_rename P Q d]
    by_cases h : v d = .low ∧ Multiple P d
    · rw [decide_eq_true h, decide_eq_true (hprop.mp h)]
    · rw [decide_eq_false h, decide_eq_false (fun h' => h (hprop.mpr h'))]
  unfold terminal
  by_cases h : outputs P d d
  · rw [if_pos h, if_pos (hout.mp h), hsig, hflag]
  · rw [if_neg h, if_neg (fun h' => h (hout.mpr h'))]

end Renaming

/-- Starting from any presentation `P` and `update5` signal assignment `v`, the canonical
unlabeled-law presentation `Q := P.laws.presentation` admits an `update5` signal assignment `w`
such that `Resolved` over `terminal P v` agrees with `Resolved` over `terminal Q w` under the
explicitly transported gate `fun x d => g x (Q.rename P d)`. -/
theorem recovered {S E : Type u} {D : System S} (P : Presentation D E)
    (g : S → E → Prop) (want : S → Prop) {v : E → Letter.{u}}
    (hv : Signals (immediate P) update5 v) :
    let Q := P.laws.presentation
    ∃ w, Signals (immediate Q) update5 w ∧
      (Resolved P g (terminal P v) want ↔
        Resolved Q (fun x d => g x (Q.rename P d)) (terminal Q w) want) := by
  intro Q
  rcases signals_exist (immediate Q) update5.{u} with ⟨w, hw⟩
  have hg : ∀ x e, g x e ↔ g x (Q.rename P (P.rename Q e)) := by
    intro x e
    rw [P.rename_left_inv Q e]
  have hterm : ∀ e, terminal P v e = terminal Q w (P.rename Q e) :=
    terminal_rename P Q hv hw
  refine ⟨w, hw, ?_⟩
  constructor
  · intro hr x y ls hx hy
    exact hr x y ls
      ((firsts_rename_iff P Q hg hterm x ls).mpr hx)
      ((firsts_rename_iff P Q hg hterm y ls).mpr hy)
  · intro hr x y ls hx hy
    exact hr x y ls
      ((firsts_rename_iff P Q hg hterm x ls).mp hx)
      ((firsts_rename_iff P Q hg hterm y ls).mp hy)

end Intrinsic.Repair.Receipt
