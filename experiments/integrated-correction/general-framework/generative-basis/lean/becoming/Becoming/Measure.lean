import Becoming.SetPointOptimum
import Becoming.Recurrence
import Becoming.Kernel.Modal

/-!
# How far to raise intake

On the natural grid from zero to a bound, suppose the condition grade rises strictly toward a
peak on either side. If a proxy rises with intake on the right flank, each higher intake there
gains proxy and loses grade. Among outcomes from the peak to the bound this gives room, so
`Optimum.least_of_room` puts every proxy-rising optimum at the least grade there. From zero,
advancing one unit when the next feasible grade is higher stops exactly at a reachable peak.

For a separate dose comparison, a bounded benefit accrues from zero in nonincreasing natural
increments against positive injury per unit. If the first increment exceeds the injury, the
beneficial doses are exactly one nonempty initial interval. Only the next dose can tie.
`Regulation.first_index` locates the first crossing. A weak first increment gives no gain over
baseline at any dose. A later increase in the increment can restore benefit after harm.

The strict peak is the singleton case of `Optimum.Nearing` by recognition. The joins by proof
use its rise below the set point, the room theorem, the first-index theorem and the kernel's
obstruction to a common decision on equal readings. This module is a leaf because it specializes
those laws to intake. Reward overoptimization is a reading where the rising proxy and falling
condition grade are observed.

A plateau can stop the rule early, a flat proxy can leave no room, and the grid can end before
the peak. Two curves with the same proxy and grade history through intake one can require
opposite decisions there. Comparing the next grade before committing distinguishes them. A
known peak's proxy value can also occur earlier if strict proxy rise starts only at the peak.
-/

namespace Becoming.Measure

def K (i : Nat) : Unit → Nat := fun _ => i

def Peak (B m : Nat) (u : Nat → Nat) : Prop :=
  Optimum.Nearing [()] (K m) (fun a b => a () ≤ B → b () ≤ B → u (b ()) < u (a ()))

def Rise (m B : Nat) (q : Nat → Nat) : Prop :=
  ∀ i j, m ≤ i → i < j → j ≤ B → q i < q j

def outcome (q u : Nat → Nat) (i : Nat) (c : Bool) : Nat := if c then u i else q i

def E (B m : Nat) (q u : Nat → Nat) (o : Bool → Nat) : Prop :=
  ∃ i, m ≤ i ∧ i ≤ B ∧ o = outcome q u i

def step (B : Nat) (u : Nat → Nat) (i : Nat) : Nat :=
  if i < B ∧ u i < u (i + 1) then i + 1 else i

variable {B m : Nat} {q u : Nat → Nat}

/-- On the feasible right flank, moving farther from the strict condition peak lowers grade. -/
theorem Peak.falls_above (P : Peak B m u) {i j : Nat} (mi : m ≤ i) (ij : i < j)
    (jB : j ≤ B) : u j < u i := by
  have mj := Nat.le_trans mi (Nat.le_of_lt ij)
  apply P (K j) (K i) _ (Nat.le_trans (Nat.le_of_lt ij) jB) jB
  refine ⟨fun _ _ => ⟨fun _ => ⟨mi, Nat.le_of_lt ij⟩,
    fun jm => False.elim (Nat.not_le_of_gt (Nat.lt_of_le_of_lt mi ij) jm)⟩, (), .head _, ?_⟩
  change gap i m < gap j m
  rw [Regulation.gap_of_le mi, Regulation.gap_of_le mj]
  apply Naturals.lt_of_add_lt_add_left (k := m)
  rwa [Naturals.add_sub_of_le mi, Naturals.add_sub_of_le mj]

/-- The proxy rise is supplied. Strict nearing gives the grade loss on the same comparison. -/
theorem postpeak (P : Peak B m u) (R : Rise m B q) :
    ∀ i j, m ≤ i → i < j → j ≤ B → q i < q j ∧ u j < u i :=
  fun i j mi ij jB => ⟨R i j mi ij jB, P.falls_above mi ij jB⟩

/-- Among outcomes from peak to bound, a lower-grade outcome itself supplies the proxy gain. -/
theorem flank_room (P : Peak B m u) (R : Rise m B q) : Optimum.Room [false] [true] (E B m q u) := by
  rintro _ _ ⟨i, mi, iB, rfl⟩ ⟨j, mj, jB, rfl⟩ c mem lower
  cases ListTests.mem_singleton_iff.mp mem
  change u j < u i at lower
  have ij : i < j := Nat.lt_of_not_ge fun ji => (Nat.lt_or_eq_of_le ji).elim
    (fun lt => Nat.lt_asymm lower (P.falls_above mj lt iB))
    (fun eq => Nat.lt_irrefl _ (eq ▸ lower))
  have higher := (postpeak P R i j mi ij jB).1
  exact ⟨outcome q u j, ⟨j, mj, jB, rfl⟩, fun d mem => ListTests.mem_singleton_iff.mp mem ▸
    Nat.le_of_lt higher, false, .head _, higher⟩

/-- A proxy-rising order optimized over the right flank attains its least eligible grade. -/
theorem flank_least (P : Peak B m u) (R : Rise m B q) {better} (rising : Optimum.Rising [false] better)
    {o} (opt : Requirement.Frontier (E B m q u) better o) : Optimum.Least [true] (E B m q u) o :=
  Optimum.least_of_room rising (flank_room P R) opt

/-- From zero, comparing the next grade before advancing takes exactly `m` steps to a feasible peak. -/
theorem peak_stop (P : Peak B m u) (reachable : m ≤ B) :
    ∀ t, Law.orbit (step B u) 0 t = min t m
  | 0 => (Nat.min_eq_left (Nat.zero_le m)).symm
  | t + 1 => by
    change step B u (Law.orbit (step B u) 0 t) = _
    rw [peak_stop P reachable t]
    by_cases below : t < m
    · have nextB := Nat.le_trans below reachable
      have gain := Optimum.Nearing.rises_below P (o := K t) (o' := K (t + 1))
        (fun _ _ => Nat.le_of_lt below) (fun _ _ => below)
        ⟨fun _ _ => Nat.le_succ t, (), .head _, Nat.lt_succ_self t⟩ nextB (Nat.le_of_succ_le nextB)
      rw [Nat.min_eq_left (Nat.le_of_lt below), Nat.min_eq_left below, step, if_pos ⟨nextB, gain⟩]
    · have reached := Nat.le_of_not_gt below
      have stay : ¬ (m < B ∧ u m < u (m + 1)) := fun ⟨room, gain⟩ =>
        Nat.lt_asymm gain (P.falls_above (Nat.le_refl m) (Nat.lt_succ_self m) room)
      have atPeak {x : Nat} (past : m ≤ x) : min x m = m :=
        if le : x ≤ m then (Nat.min_eq_left le).trans (Nat.le_antisymm le past) else if_neg le
      rw [atPeak reached, atPeak (Nat.le_succ_of_le reached), step, if_neg stay]

def Exact {O : Type _} (s : O → Bool) (h : Nat → O) (m : Nat) : Prop :=
  ∀ i, i ≤ m → (s (h i) = true ↔ i = m)

/-- At intake `a < b`, the kernel's two worlds are the two courses, agreement is equality
of their readings there, and the property is that the first course is the one to stop.
A Boolean rule on the reading gives the same decision in both worlds. -/
theorem split_stop {O : Type _} (h k : Nat → O) (a b : Nat) (earlier : a < b) (same : h a = k a) :
    ¬ ∃ s : O → Bool, Exact s h a ∧ Exact s k b := by
  rintro ⟨s, first, second⟩
  let read (v : Bool) := if v then k a else h a
  have wall := Kernel.Modal.agree_refutes_closed_cert
    (Agree := fun x y => read x = read y) (PropU := fun x => x = false)
    (u₁ := false) (u₂ := true) same rfl (fun h => Bool.noConfusion h)
    (fun x => s (read x) = true) (fun _ yes _ eq => (congrArg s eq).symm.trans yes)
  exact Nat.ne_of_lt earlier ((second a (Nat.le_of_lt earlier)).mp
    (wall.2.1 fun _ atPeak => by cases atPeak; exact (first a (Nat.le_refl a)).mpr rfl))

section Dose

variable {benefit increment : Nat → Nat} {c cap : Nat}

/-- Bounded benefit with diminishing increments against positive unit injury derives the
beneficial interval. Its successor may tie or do worse. Every later dose does strictly worse. -/
theorem hormesis_interval (zero : benefit 0 = 0)
    (accrue : ∀ d, benefit (d + 1) = benefit d + increment d)
    (diminish : ∀ {i j : Nat}, i ≤ j → increment j ≤ increment i)
    (bounded : ∀ d, benefit d ≤ cap) (injury : 0 < c) (first : c < increment 0) :
    ∃ u, 0 < u ∧ c * u < cap ∧
      (∀ d, c * d < benefit d ↔ 0 < d ∧ d ≤ u) ∧
      benefit (u + 1) ≤ c * (u + 1) ∧
      ∀ d, u + 1 < d → benefit d < c * d := by
  have firstGain : c * 1 < benefit 1 := by
    rw [Nat.mul_one, accrue 0, zero, Nat.zero_add]
    exact first
  have costBound : cap + 1 ≤ c * (cap + 1) := by
    calc cap + 1 = 1 * (cap + 1) := (Nat.one_mul _).symm
         _ ≤ _ := Nat.mul_le_mul_right _ injury
  obtain ⟨u, _, crossing, before⟩ := Regulation.first_index
    (P := fun i => benefit (i + 1) ≤ c * (i + 1)) (n := cap)
    (Nat.le_trans (bounded _) (Nat.le_trans (Nat.le_succ cap) costBound))
  have positive : 0 < u := Nat.pos_of_ne_zero fun eq => by
    subst u
    exact Nat.not_le_of_gt firstGain crossing
  have inside : ∀ d, 0 < d → d ≤ u → c * d < benefit d := by
    intro d pos within
    cases d with
    | zero => exact False.elim (Nat.lt_irrefl 0 pos)
    | succ i => exact Nat.lt_of_not_ge (before i within)
  have lastGain := inside u positive (Nat.le_refl _)
  have small : increment u < c := by
    apply Nat.lt_of_not_ge
    intro enough
    have crossed : benefit u + increment u ≤ c * u + c := by
      rw [← accrue, ← Nat.mul_succ]
      exact crossing
    exact Nat.not_le_of_gt (Nat.add_lt_add_of_lt_of_le lastGain enough) crossed
  have worseStep (d : Nat) (later : u ≤ d) (atMost : benefit d ≤ c * d) :
      benefit (d + 1) < c * (d + 1) := by
    rw [accrue, Nat.mul_succ]
    exact Nat.add_lt_add_of_le_of_lt atMost (Nat.lt_of_le_of_lt (diminish later) small)
  have outside {d : Nat} (after : u + 1 ≤ d) : benefit d ≤ c * d := by
    induction after with
    | refl => exact crossing
    | step h ih => exact Nat.le_of_lt (worseStep _ (Nat.le_trans (Nat.le_succ u) h) ih)
  refine ⟨u, positive, Nat.lt_of_lt_of_le lastGain (bounded u), ?_, crossing, ?_⟩
  · intro d
    refine ⟨fun gain => ⟨?_, Nat.le_of_not_gt (fun past => Nat.not_le_of_gt gain (outside past))⟩,
      fun ⟨pos, within⟩ => inside d pos within⟩
    exact Nat.pos_of_ne_zero fun eq => by
      subst d
      rw [zero] at gain
      exact Nat.not_lt_zero _ gain
  · intro d after
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero _ after)
    | succ i =>
      have past := Nat.le_of_lt_succ after
      exact worseStep i (Nat.le_trans (Nat.le_succ u) past) (outside past)

/-- When even the first increment is at most the injury, no dose improves on untreated. -/
theorem no_benefit_of_first_le (zero : benefit 0 = 0)
    (accrue : ∀ d, benefit (d + 1) = benefit d + increment d)
    (diminish : ∀ {i j : Nat}, i ≤ j → increment j ≤ increment i) (first : increment 0 ≤ c) :
    ∀ d, benefit d ≤ c * d
  | 0 => Nat.le_of_eq zero
  | d + 1 => by
    rw [accrue, Nat.mul_succ]
    exact Nat.add_le_add (no_benefit_of_first_le zero accrue diminish first d)
      (Nat.le_trans (diminish (Nat.zero_le d)) first)

end Dose

namespace Witness

/-- Checking the singleton comparison on the grid suffices for a concrete grade table. -/
theorem peak_of_table {B m : Nat} {u : Nat → Nat}
    (checked : ∀ i, i ≤ B → ∀ j, j ≤ B → Regulation.Between m j i →
      gap i m < gap j m → u j < u i) : Peak B m u :=
  fun b a ⟨between, (), _, closer⟩ aB bB => checked (a ()) aB (b ()) bB (between () (.head _)) closer

theorem plateau : ¬ Peak 2 2 (fun i => min i 1) ∧
    Law.orbit (step 2 (fun i => min i 1)) 0 2 = 1 ∧ step 2 (fun i => min i 1) 1 = 1 := by
  exact ⟨fun peaked => (by decide : Law.orbit (step 2 (fun i => min i 1)) 0 2 ≠ min 2 2)
    (peak_stop peaked (Nat.le_refl 2) 2), by decide⟩

theorem flat_proxy : Peak 1 0 (fun i => 2 - i) ∧
    let eligible := E 1 0 (fun _ => 0) (fun i => 2 - i)
    ¬ Optimum.Room [false] [true] eligible ∧
      ∃ better o, Optimum.Rising [false] better ∧ Requirement.Frontier eligible better o ∧
        ¬ Optimum.Least [true] eligible o := by
  let o := outcome (fun _ => 0) (fun i => 2 - i)
  have atZero : E 1 0 (fun _ => 0) (fun i => 2 - i) (o 0) := ⟨0, by decide, by decide, rfl⟩
  have atOne : E 1 0 (fun _ => 0) (fun i => 2 - i) (o 1) := ⟨1, by decide, by decide, rfl⟩
  refine ⟨peak_of_table (by unfold Regulation.Between; decide), ?_,
    (fun a b => b false < a false), o 0, ?_, ⟨atZero, ?_⟩, ?_⟩
  · intro room
    obtain ⟨_, ⟨_, _, _, rfl⟩, _, d, mem, gain⟩ := room (o 0) (o 1) atZero atOne
      true (.head _) (by decide)
    cases ListTests.mem_singleton_iff.mp mem
    exact Nat.lt_irrefl 0 gain
  · rintro a b ⟨_, d, mem, gain⟩
    cases ListTests.mem_singleton_iff.mp mem
    exact gain
  · rintro _ ⟨_, _, _, rfl⟩
    exact Nat.lt_irrefl 0
  · exact fun least => (by decide : ¬ 2 ≤ 1) (least true (.head _) (o 1) atOne)

theorem beyond_bound : Peak 1 2 id ∧ Law.orbit (step 1 id) 0 2 = 1 ∧ step 1 id 1 = 1 :=
  ⟨peak_of_table (by unfold Regulation.Between; decide), by decide⟩

def grade (last : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 2
  | _ + 2 => last

def history (last i : Nat) : List (Nat × Nat) :=
  (List.range (i + 1)).map fun j => (j, grade last j)

theorem split_curves : Peak 2 1 (grade 1) ∧ Peak 2 2 (grade 3) ∧
    history 1 1 = history 3 1 ∧ history 1 2 ≠ history 3 2 ∧
    step 2 (grade 1) 1 = 1 ∧ step 2 (grade 3) 1 = 2 ∧
    ¬ ∃ s, Exact s (history 1) 1 ∧ Exact s (history 3) 2 :=
  ⟨peak_of_table (by unfold Regulation.Between; decide), peak_of_table (by unfold Regulation.Between; decide),
   rfl, by decide, rfl, rfl, split_stop _ _ _ _ (by decide) rfl⟩

/-- The proxy can take its known peak value earlier, even when it rises on the whole right flank. -/
theorem repeated_proxy : let q := fun i : Nat => if 1 ≤ i then i else 1
    Peak 2 1 (grade 1) ∧ Rise 1 2 q ∧ ¬ ∃ s, Exact s q 1 := by
  refine ⟨split_curves.1, fun i j mi ij _ => ?_, fun ⟨s, exactAt⟩ => ?_⟩
  · change (if 1 ≤ i then i else 1) < (if 1 ≤ j then j else 1)
    rw [if_pos mi, if_pos (Nat.le_trans mi (Nat.le_of_lt ij))]
    exact ij
  · exact Nat.noConfusion ((exactAt 0 (by decide)).mp ((exactAt 1 (by decide)).mpr rfl))

def secondResponse : Nat → Nat
  | 0 => 0
  | 1 | 2 => 3
  | _ + 3 => 7

def secondIncrement : Nat → Nat
  | 0 => 3
  | 2 => 4
  | _ => 0

/-- With injury two and increments 3, 0, 4, then zero, doses one and three help and two harms. -/
theorem renewed_benefit : secondResponse 0 = 0 ∧
    (∀ d, secondResponse (d + 1) = secondResponse d + secondIncrement d) ∧
    (∀ d, secondResponse d ≤ 7) ∧ 2 < secondIncrement 0 ∧ secondIncrement 1 < secondIncrement 2 ∧
    2 * 1 < secondResponse 1 ∧ secondResponse 2 < 2 * 2 ∧ 2 * 3 < secondResponse 3 ∧
    ¬ ∃ u : Nat, ∀ d, 2 * d < secondResponse d ↔ 0 < d ∧ d ≤ u := by
  refine ⟨rfl, (fun | 0 | 1 | 2 | _ + 3 => rfl),
    (fun | 0 => Nat.zero_le 7 | 1 | 2 => (by decide : 3 ≤ 7) | _ + 3 => Nat.le_refl 7),
    by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨u, band⟩
  have three := ((band 3).mp (by decide)).2
  exact (by decide : ¬ 2 * 2 < secondResponse 2)
    ((band 2).mpr ⟨by decide, Nat.le_trans (by decide : 2 ≤ 3) three⟩)

end Witness
end Becoming.Measure
