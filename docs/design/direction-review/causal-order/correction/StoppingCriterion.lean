import StopAtMark
import CountToMark
import OfferedProfiles

/-!
# StoppingCriterion: Exact Feasibility Criteria for Multi-Step Settlement

Characterizes when a settlement acceptance relation `P : Nat → Nat → Prop` is serviceable under an
arbitrary post-break delivery wire `c : Wire`:
- `Small c P ↔ OneFits c P`: finite-state serviceability is equivalent to a single global marked
  completion index (`small_iff`), and likewise to first-receipt serviceability (`first_iff`).
- `Possible c P ↔ FiniteFits c P`: general (unbounded-state) serviceability is equivalent to having
  a marked completion index for every finite initial prefix `n ≤ N` (`possible_iff`). Note: the
  general existential direction (`FiniteFits c P → Possible c P`) selects `cap` via
  `Classical.choose` and does not imply computability.
- For the linear demand relation `n ≤ k`, serviceability holds iff marks are unbounded
  (`demand_iff`), no finite-state controller suffices (`no_small_demand`), and `freshWire`
  exhibits a strict separation between counting-based service and finite-state / first-receipt
  service (`strict_gap`).
- When `Mark c` is finite, general and finite-state serviceability collapse (`finite_marks`).
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Settlement

variable {c : Wire} {P : Nat → Nat → Prop}

/-- Some controller serves `P` under wire `c`. -/
def Possible (c : Wire) (P : Nat → Nat → Prop) : Prop :=
  ∃ (V : Type) (upd : Msg → V → V) (init : V) (sel : V → Bool), Works c P upd init sel

/-- Some finite-state controller serves `P` under wire `c`. -/
def Small (c : Wire) (P : Nat → Nat → Prop) : Prop :=
  ∃ (V : Type) (upd : Msg → V → V) (init : V) (sel : V → Bool),
    FinitePred (fun _ : V => True) ∧ Works c P upd init sel

/-- Finite-state serviceability holds iff there is a single global marked completion index. -/
theorem small_iff (c : Wire) (P : Nat → Nat → Prop) : Small c P ↔ OneFits c P := by
  constructor
  · rintro ⟨_, _, _, _, fin, ok⟩
    exact finite_memory_fits ok fin
  · intro h
    rcases one_bit h with ⟨f, v, ok⟩
    refine ⟨Bool, f, v, id, ?_, ok⟩
    refine ⟨[false, true], fun b _ => ?_⟩
    cases b with
    | false => exact List.mem_cons.mpr (Or.inl rfl)
    | true => exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))

/-- First-receipt serviceability holds iff there is a single global marked completion index. -/
theorem first_iff (c : Wire) (P : Nat → Nat → Prop) :
    (∃ f : List Msg → Bool, Works c P learn [] f) ↔ OneFits c P := by
  constructor
  · rintro ⟨_, ok⟩
    exact first_fits ok
  · intro h
    rcases (small_iff c P).mpr h with ⟨_, _, _, _, fin, ok⟩
    exact ok.finite_first fin

/-- General serviceability holds iff every finite prefix `n ≤ N` admits a marked completion index. -/
theorem possible_iff (c : Wire) (P : Nat → Nat → Prop) : Possible c P ↔ FiniteFits c P := by
  constructor
  · rintro ⟨_, _, _, _, ok⟩
    exact finite_fits ok
  · intro h
    by_cases h0 : ∀ n : Nat, P n 0
    · rcases one_bit (c := c) (P := P) ⟨0, True.intro, h0⟩ with ⟨f, v, ok⟩
      exact ⟨Bool, f, v, id, ok⟩
    · have hnot0 : ∃ n₀ : Nat, ¬P n₀ 0 :=
        Classical.byContradiction fun hne =>
          h0 fun n => Classical.byContradiction fun hnp => hne ⟨n, hnp⟩
      rcases hnot0 with ⟨n₀, hn₀⟩
      have hstep : ∀ N : Nat, ∃ i : Nat, (∃ m, NewAt c i m) ∧ ∀ n, n ≤ N → P n (i + 1) := by
        intro N
        rcases h (Nat.max N n₀) with ⟨j, hmark, hj⟩
        cases j with
        | zero =>
          exact False.elim (hn₀ (hj n₀ (Nat.le_max_right N n₀)))
        | succ i =>
          exact ⟨i, hmark, fun n hn => hj n (Nat.le_trans hn (Nat.le_max_left N n₀))⟩
      let cap : Nat → Nat := fun N => Classical.choose (hstep N)
      have hcap : Covers c P cap := fun N => Classical.choose_spec (hstep N)
      exact ⟨Meter, update c cap, .collect 0, ready, run_counter hcap⟩

/-- Linear demand `n ≤ k` is serviceable iff wire `c` has arbitrarily large marks. -/
theorem demand_iff (c : Wire) : Possible c (fun n k => n ≤ k) ↔ ∀ N, ∃ j, Mark c j ∧ N ≤ j := by
  rw [possible_iff]
  constructor
  · intro h N
    rcases h N with ⟨j, hmark, hj⟩
    exact ⟨j, hmark, hj N (Nat.le_refl N)⟩
  · intro h N
    rcases h N with ⟨j, hmark, hNj⟩
    exact ⟨j, hmark, fun n hn => Nat.le_trans hn hNj⟩

/-- No finite-state controller can serve linear demand `n ≤ k` under any wire. -/
theorem no_small_demand (c : Wire) : ¬Small c (fun n k => n ≤ k) := by
  intro h
  rcases (small_iff c (fun n k => n ≤ k)).mp h with ⟨j, _, hj⟩
  exact Nat.not_succ_le_self j (hj (j + 1))

/-- Wire emitting a distinct fresh receipt at every repair step. -/
def freshWire : Wire := fun i => some (.receipt i)

/-- Strict separation: `freshWire` serves `n ≤ k` via the counter `Meter`, while neither
finite-state controllers nor first-receipt policies can serve it. -/
theorem strict_gap :
    Works freshWire (fun n k => n ≤ k) (update freshWire id) (.collect 0) ready ∧
      ¬Small freshWire (fun n k => n ≤ k) ∧
      ¬∃ f : List Msg → Bool, Works freshWire (fun n k => n ≤ k) learn [] f := by
  have hcov : Covers freshWire (fun n k => n ≤ k) id := by
    intro N
    refine ⟨⟨.receipt N, rfl, ?_⟩, fun _ hn => Nat.le.step hn⟩
    rintro (hload | ⟨i, hi, hci⟩)
    · cases hload
    · have hci' : some (Msg.receipt i) = some (Msg.receipt N) := hci
      cases hci'
      exact Nat.not_succ_le_self _ hi
  refine ⟨run_counter hcov, no_small_demand freshWire, fun h => ?_⟩
  exact no_small_demand freshWire
    ((small_iff freshWire (fun n k => n ≤ k)).mpr
      ((first_iff freshWire (fun n k => n ≤ k)).mp h))

/-- When only finitely many marks exist on wire `c`, general and finite-state serviceability coincide. -/
theorem finite_marks (fin : FinitePred (Mark c)) : Possible c P ↔ Small c P := by
  constructor
  · intro hp
    have hfin : FiniteFits c P := (possible_iff c P).mp hp
    refine (small_iff c P).mpr (Classical.byContradiction fun hno => ?_)
    have hbound : ∃ N : Nat, ∀ j, Mark c j → ∃ n, n ≤ N ∧ ¬P n j := by
      refine Intrinsic.Repair.bounded_witness fin (fun j N => ∃ n, n ≤ N ∧ ¬P n j) ?_ ?_
      · rintro _ _ _ hik ⟨n, hni, hnp⟩
        exact ⟨n, Nat.le_trans hni hik, hnp⟩
      · intro j hmark
        have hex : ∃ n, ¬P n j :=
          Classical.byContradiction fun hne =>
            hno ⟨j, hmark, fun n => Classical.byContradiction fun hnp => hne ⟨n, hnp⟩⟩
        rcases hex with ⟨n, hnp⟩
        exact ⟨n, n, Nat.le_refl n, hnp⟩
    rcases hbound with ⟨N, hN⟩
    rcases hfin N with ⟨j, hmark, hj⟩
    rcases hN j hmark with ⟨n, hn, hnp⟩
    exact hnp (hj n hn)
  · rintro ⟨V, upd, init, sel, _, ok⟩
    exact ⟨V, upd, init, sel, ok⟩

end Intrinsic.Repair.Receipt.Settlement
