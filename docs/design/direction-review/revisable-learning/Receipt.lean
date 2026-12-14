import MovingContact
import SupplyOrder

set_option autoImplicit false

/-!
Step-2/step-3 bridge connecting `MovingContact` to `SupplyOrder` (`Redistribution.MovingContact`).
Public interface: `count_le_one_of_no_incoming`, `validSupply_requires_unique_sender`,
`minimalSupply_eq_singleton_of_unique_sender`, `not_mem_trace_of_unique_sender_shortfall`,
`prep_stock_eq_received`, `receipt_iff`, `receipt_every_supply_uses_centre`,
`receipt_minimalSupply_eq_centre`, `receipt_remove_grain_blocks`.
-/

namespace Redistribution.MovingContact
open Dao.Core.Unfolding Redistribution Redistribution.FivePlaces Redistribution.SupplyOrder

section UniqueSender
variable {V : Type} [DecidableEq V]

theorem received_zero_of_no_incoming {L : Law V} {p : V} (hno : ∀ r, (L.send r).count p = 0) (c : List V) :
    received L c p = 0 := by induction c with | nil => rfl | cons a as ih => simp [received, hno a, ih]
theorem received_eq_count_of_unique_sender {L : Law V} {p q : V} (hp : (L.send p).count q = 1)
    (hother : ∀ r, r ≠ p → (L.send r).count q = 0) (c : List V) : received L c q = c.count p := by
  induction c with | nil => rfl | cons a as ih =>
    by_cases hap : a = p
    · subst hap; simp [received, hp, ih, Nat.add_comm]
    · simp [received, hother a hap, ih, List.count_cons_of_ne hap]

/-- No incoming supply and `s₀ p ≤ threshold p` force `w.count p ≤ 1` (`exists_minimal_supply_of_trace`). -/
theorem count_le_one_of_no_incoming {L : Law V} {s₀ t : Field V} {w : List V} {p : V}
    (hno : ∀ r, (L.send r).count p = 0) (hle : s₀ p ≤ (L.threshold p : Int))
    (htr : Trace (process L) s₀ w t) : w.count p ≤ 1 := by
  by_cases h1 : w.count p ≤ 1
  · exact h1
  · obtain ⟨_, hval, _, _⟩ := exists_minimal_supply_of_trace htr
    have hsuf := hval.sufficient (p, 1) (by unfold Occurs; dsimp; omega)
    unfold Sufficient at hsuf; dsimp only at hsuf; rw [received_zero_of_no_incoming hno] at hsuf
    have := L.positive p; omega

/-- Under unique share-1 sender `p → q` and `¬ Ready L s₀ q`, every `ValidSupply` DAG with `(q, 0)` uses `(p, 0)`. -/
theorem validSupply_requires_unique_sender {L : Law V} {s₀ : Field V} {w : List V}
    {sup : Event V → List V} {p q : V} (hp : (L.send p).count q = 1)
    (hother : ∀ r, r ≠ p → (L.send r).count q = 0) (hnr : ¬ Ready L s₀ q)
    (hval : ValidSupply L s₀ w sup) (hq : Occurs w (q, 0)) :
    0 < (sup (q, 0)).count p ∧ DirectEdge sup (p, 0) (q, 0) ∧ Occurs w (p, 0) := by
  have hsuf := hval.sufficient (q, 0) hq; unfold Sufficient at hsuf; unfold Ready at hnr; dsimp only at hsuf
  rw [received_eq_count_of_unique_sender hp hother] at hsuf
  have hpos : 0 < (sup (q, 0)).count p := by omega
  exact ⟨hpos, Or.inr hpos, Nat.lt_of_lt_of_le hpos (hval.closed (q, 0) hq p)⟩

/-- Under unique share-1 sender `p → q` and deficit `1`, any minimal supply for `(q, 0)` is `[p]` (`minimalSupply_pos_share`). -/
theorem minimalSupply_eq_singleton_of_unique_sender {L : Law V} {s₀ : Field V} {p q : V} {c : List V}
    (hp : (L.send p).count q = 1) (hother : ∀ r, r ≠ p → (L.send r).count q = 0)
    (hdef : s₀ q + 1 = (L.threshold q : Int)) (hmin : MinimalSupply L s₀ (q, 0) c) : c = [p] := by
  have hpos : 0 < c.count p := by
    have hs := hmin.1; unfold Sufficient at hs; dsimp only at hs
    rw [received_eq_count_of_unique_sender hp hother] at hs; omega
  have hall : ∀ x ∈ c, x = p := fun x hx => by
    by_cases hxp : x = p
    · exact hxp
    · have hsh := (minimalSupply_pos_share hmin hx).1; dsimp only at hsh; rw [hother x hxp] at hsh; omega
  have hle : c.count p ≤ 1 := by
    have hnot := hmin.2 p (List.count_pos_iff.mp hpos); unfold Sufficient at hnot; dsimp only at hnot
    rw [received_eq_count_of_unique_sender hp hother, List.count_erase_self] at hnot; omega
  cases c with
  | nil => simp at hpos
  | cons x xs =>
    have hxp := hall x (by simp); subst hxp
    cases xs with | nil => rfl | cons y ys => have hyp := hall y (by simp); subst hyp; simp at hle
/-- Missing the single prepared grain blocks every legal trace from reaching `q` (`exists_minimal_supply_of_trace`). -/
theorem not_mem_trace_of_unique_sender_shortfall {L : Law V} {s₀ t : Field V} {v : List V} {p q : V}
    (hno : ∀ r, (L.send r).count p = 0) (hp : (L.send p).count q = 1)
    (hother : ∀ r, r ≠ p → (L.send r).count q = 0) (hsp : s₀ p ≤ (L.threshold p : Int))
    (hsq : s₀ q + 1 < (L.threshold q : Int)) (htr : Trace (process L) s₀ v t) : q ∉ v := by
  intro hqv; obtain ⟨sup, hval, _, _⟩ := exists_minimal_supply_of_trace htr
  have hocc : Occurs v (q, 0) := List.count_pos_iff.mpr hqv
  have hsuf := hval.sufficient (q, 0) hocc; unfold Sufficient at hsuf; dsimp only at hsuf
  rw [received_eq_count_of_unique_sender hp hother] at hsuf
  have hcl := hval.closed (q, 0) hocc p; have h1 := count_le_one_of_no_incoming hno hsp htr; omega
end UniqueSender

private theorem lawAt_two_no_centre (r : Place) : ((lawAt 2).send r).count .centre = 0 := by cases r <;> decide
private theorem lawAt_two_ab {q : Place} (hq : q = .a ∨ q = .b) :
    ((lawAt 2).send .centre).count q = 1 ∧ (∀ r, r ≠ .centre → ((lawAt 2).send r).count q = 0) ∧ q ≠ .centre := by
  rcases hq with rfl | rfl <;> exact ⟨by decide, fun r hr => by cases r <;> first | exact absurd rfl hr | decide, by decide⟩

/-- From `account` on the `t = 1` trace `u`: `s q = received (lawAt 1) u q` and `s .centre = 1`. -/
theorem prep_stock_eq_received {side x y q : Place} (hs : SidePrep side x y) (hq : q = .a ∨ q = .b)
    {u : List Place} {s : Field Place} (hp : TickStep fiveRoster fiveMotion 1 start (some side) u s) :
    s q = (received (lawAt 1) u q : Int) ∧ s .centre = 1 := by
  have hu : u = [side] := ((prep_tick_one_iff hs).mp hp).1
  have hne : q ≠ side := by rcases hs with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> rcases hq with rfl | rfl <;> decide
  have hsq := account (L := lawAt 1) hp.1 q; have hsc := account (L := lawAt 1) hp.1 .centre
  dsimp only [applyInput] at hsq hsc
  have hq0 : addOne start side q = 0 := by rw [addOne_ne _ hne]; rcases hq with rfl | rfl <;> rfl
  have huq : u.count q = 0 := by simp [hu, hne.symm]
  have huc : u.count .centre = 0 ∧ received (lawAt 1) u .centre = 1 ∧ addOne start side .centre = 0 := by
    rw [hu]; rcases hs with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> refine ⟨by decide, by decide, by decide⟩
  exact ⟨by rw [hq0, huq] at hsq; omega, by rw [huc.1, huc.2.1, huc.2.2] at hsc; omega⟩

/-- Main receipt equivalence across `t = 1 → t = 2` for arbitrary valid settling words `u, w`. -/
theorem receipt_iff {side x y q : Place} (hs : SidePrep side x y) (hq : q = .a ∨ q = .b)
    {u w : List Place} {s t : Field Place}
    (hp : TickStep fiveRoster fiveMotion 1 start (some side) u s)
    (hw : TickStep fiveRoster fiveMotion 2 s (some .centre) w t) :
    q ∈ w ↔ received (lawAt 1) u q = 1 := by
  obtain ⟨hsq, hsc⟩ := prep_stock_eq_received hs hq hp; obtain ⟨hsend, hother, hqne⟩ := lawAt_two_ab hq
  have hrest_q : s q < 2 := by have := rest_lt _ hp.2 q; rw [lawAt_threshold] at this; exact this
  constructor
  · intro hqw
    by_cases h1 : received (lawAt 1) u q = 1
    · exact h1
    · exact False.elim (not_mem_trace_of_unique_sender_shortfall lawAt_two_no_centre hsend hother
        (by dsimp only [applyInput]; rw [addOne_self, hsc, lawAt_threshold]; omega)
        (by dsimp only [applyInput]; rw [addOne_ne _ hqne, lawAt_threshold]; omega) hw.1 hqw)
  · intro hrec
    have htc := account (L := lawAt 2) hw.1 .centre; have htq := account (L := lawAt 2) hw.1 q
    have hrtc : t .centre < 2 := by have := rest_lt _ hw.2 .centre; rw [lawAt_threshold] at this; exact this
    have hrtq : t q < 2 := by have := rest_lt _ hw.2 q; rw [lawAt_threshold] at this; exact this
    dsimp only [applyInput] at htc htq
    rw [addOne_self, hsc, received_zero_of_no_incoming lawAt_two_no_centre, lawAt_threshold] at htc
    rw [addOne_ne _ hqne, hsq, hrec, received_eq_count_of_unique_sender hsend hother, lawAt_threshold] at htq
    exact List.count_pos_iff.mp (by omega)

/-- Every `ValidSupply` DAG compatible with `w` must supply `(q, 0)` from the unique `(.centre, 0)`. -/
theorem receipt_every_supply_uses_centre {s t : Field Place} {w : List Place}
    {sup : Event Place → List Place} {q : Place} (hq : q = .a ∨ q = .b)
    (hrest : Rest (lawAt 2) s) (hw : Trace (process (lawAt 2)) (addOne s .centre) w t)
    (hval : ValidSupply (lawAt 2) (addOne s .centre) w sup) (hqw : q ∈ w) :
    ∃ hc : Occurs w (.centre, 0), 0 < (sup (q, 0)).count .centre ∧ DirectEdge sup (.centre, 0) (q, 0) ∧
      w.count .centre = 1 ∧ (supplyNet hval).prec ⟨(.centre, 0), hc⟩ ⟨(q, 0), List.count_pos_iff.mpr hqw⟩ := by
  obtain ⟨hsend, hother, hqne⟩ := lawAt_two_ab hq
  obtain ⟨hpos, hedge, hc⟩ := validSupply_requires_unique_sender hsend hother
    (not_ready_addOne_ne (lawAt 2) hrest hqne) hval (List.count_pos_iff.mpr hqw)
  have hle1 := count_le_one_of_no_incoming lawAt_two_no_centre (by have := rest_lt _ hrest .centre; rw [addOne_self]; omega) hw
  exact ⟨hc, hpos, hedge, by unfold Occurs at hc; dsimp only at hc; omega, .single hedge⟩

/-- At `t = 2`, when `s q = 1`, any minimal supply for `(q, 0)` is uniquely `[.centre]`. -/
theorem receipt_minimalSupply_eq_centre {s : Field Place} {q : Place} {c : List Place}
    (hq : q = .a ∨ q = .b) (hsq : s q = 1) (hmin : MinimalSupply (lawAt 2) (addOne s .centre) (q, 0) c) :
    c = [.centre] := by
  obtain ⟨hsend, hother, hqne⟩ := lawAt_two_ab hq
  exact minimalSupply_eq_singleton_of_unique_sender hsend hother (by rw [addOne_ne _ hqne, hsq, lawAt_threshold]; rfl) hmin

/-- Deleting one grain at `q` while keeping `centre` unchanged blocks every legal `t = 2` trace from `q`. -/
theorem receipt_remove_grain_blocks {q : Place} (hq : q = .a ∨ q = .b) {s : Field Place} (hrest : Rest (lawAt 2) s) :
    add s q (-1) .centre = s .centre ∧
    (∀ v t', Trace (process (lawAt 2)) (addOne (add s q (-1)) .centre) v t' → q ∉ v) ∧
    (∀ w, q ∈ w → ¬ Feasible (process (lawAt 2)) (addOne (add s q (-1)) .centre) w) := by
  obtain ⟨hsend, hother, hqne⟩ := lawAt_two_ab hq
  have hsame : add s q (-1) .centre = s .centre := add_ne s hqne.symm (-1)
  have hnone : ∀ v t', Trace (process (lawAt 2)) (addOne (add s q (-1)) .centre) v t' → q ∉ v :=
    fun _ _ hv => not_mem_trace_of_unique_sender_shortfall lawAt_two_no_centre hsend hother
      (by have := rest_lt _ hrest .centre; rw [addOne_self, hsame]; omega)
      (by have := rest_lt _ hrest q; rw [addOne_ne _ hqne, add_self]; omega) hv
  exact ⟨hsame, hnone, fun w hqw ⟨t', hv⟩ => hnone w t' hv hqw⟩

end Redistribution.MovingContact
