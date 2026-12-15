import FutureColor
import ReplaySimulation

/-!
# Cofinal First-Receipt Policy from Finite Messages and Choices

Without assuming hidden physical history, finite controller memory `V`, or bounded repair steps,
finiteness of the message type `M` and choice type `B` alone suffices to construct a first-receipt
list policy `f : List M → B` together with a relational replay simulation `R : List M → V → Prop`
for any controller `(step, init, pick)`.

Notes for review:
- **Classical choice and finiteness scope**: the construction is noncomputable (using
  `Classical.choose` inside `normalize` and classical membership in `learn`). Finiteness is assumed
  only for `M` and `B`, not for `V` or the number of replay steps.
- **Color return without memory return**: `StableAt` only requires that after any finite replay of
  already-received messages `ls`, a further finite replay can recover the same future-color in
  `Palette M B (L - ls.length)`. It does *not* require the controller's internal state `v : V` to
  return to an earlier memory state.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

universe u

variable {M V : Type u} {B : Type}

private noncomputable def repr (step : M → V → V) (init : V) (pick : V → B)
    (fm : FinitePred (fun _ : M => True)) (fb : FinitePred (fun _ : B => True))
    (L : Nat) : List M → V
  | [] => init
  | m :: ls =>
    let col := paint step pick fm fb (pick init) (L - (m :: ls).length) (m :: ls)
    normalize step (m :: ls) col (finite_palette fm fb (pick init) (L - (m :: ls).length))
      (step m (repr step init pick fm fb L ls))

/-- From any controller `(step, init, pick)` over a finite message type `M` and finite choice type
`B`, there exist a first-receipt policy `f : List M → B` and a replay simulation `R` satisfying
`Simulates step init pick f R`. -/
theorem finite_simulation (step : M → V → V) (init : V) (pick : V → B)
    (fm : FinitePred (fun _ : M => True)) (fb : FinitePred (fun _ : B => True)) :
    ∃ (f : List M → B) (R : List M → V → Prop), Simulates step init pick f R := by
  have ⟨xs, hxs⟩ := fm
  let L : Nat := xs.length
  let b : B := pick init
  let color : (ls : List M) → V → Palette M B (L - ls.length) :=
    fun ls => paint step pick fm fb b (L - ls.length) ls
  let rep : List M → V := repr step init pick fm fb L
  refine ⟨fun ls => pick (rep ls),
    fun ls v => color ls v = color ls (rep ls) ∧ StableAt step ls (color ls) v,
    { start := ?_, agrees := ?_, more := ?_ }⟩
  · refine ⟨rfl, fun w hw => ?_⟩
    cases hw with
    | same => exact ⟨init, Echoes.same init, rfl⟩
    | add _ hm => cases hm
  · intro ls v hrel
    exact paint_answer step pick fm fb b hrel.1.symm
  · intro ls v hrel hnd m
    by_cases hm : m ∈ ls
    · rw [learn, if_pos hm]
      rcases hrel.2.again m hm with ⟨w, hech, hcol, hstab⟩
      exact ⟨w, hech, hcol.trans hrel.1, hstab⟩
    · rw [learn, if_neg hm]
      have hlen : (m :: ls).length ≤ L :=
        nodup_length_le (m :: ls) (List.nodup_cons.mpr ⟨hm, hnd⟩) xs (fun x _ => hxs x trivial)
      let n : Nat := L - (m :: ls).length
      have harith : L - ls.length = n + 1 := by
        have hlen' : ls.length + 1 ≤ L := by
          simp only [List.length_cons] at hlen
          exact hlen
        have hn : n = L - (ls.length + 1) := by
          simp only [n, List.length_cons]
        omega
      let w : V :=
        normalize step (m :: ls) (color (m :: ls)) (finite_palette fm fb b n) (step m v)
      have hnorm :=
        normalize_spec step (m :: ls) (color (m :: ls)) (finite_palette fm fb b n) (step m v)
      have heq : paint step pick fm fb b (L - ls.length) ls v =
          paint step pick fm fb b (L - ls.length) ls (rep ls) := hrel.1
      rw [harith] at heq
      have hnext := paint_next step pick fm fb b heq m
      exact ⟨w, hnorm.1, hnext, hnorm.2⟩

end Intrinsic.Repair.Receipt
