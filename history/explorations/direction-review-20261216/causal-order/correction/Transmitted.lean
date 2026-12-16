import EvidenceLeft
import OrderedReceipt

/-!
# Transmitted: Anonymous Cumulative Output Sets Along a Delivery

Computes the exact cumulative output record `archive B out _` at each state of a `Delivery`
history along both the premature-commitment/recovery branch `y →(second) i →(review) w →(fixup T) j
→(job T) l` and the delayed-review branch `y →(review) z →(first) u'`, under a specified
projection `out : Node (Plus T) → W` identifying `out (.inr second) = out (.inr first)` and
`out (job T) = out (.inr first)`:
- `archive B out _` is an anonymous output set (`W → Prop`): it records only whether a value has
  been emitted by a physical sink, with no multiplicity counting and no arrival order.
- Starting from `y`, where only `report` has emitted (`Y`), the two branches accumulate `A` and `S`
  in opposite orders (`y → i → w` vs `y → z → u'`), `w → j` is silent (`fixup T` is not a sink),
  and `j → l` re-emits `A`.
- Because `archive` is an unordered set without multiplicity, `w`, `j`, `l`, and `u'` all share
  the same anonymous output set `F = Receipt.add (Receipt.add Y A) S` under this projection.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint

universe u

variable {T W : Type u} {B : Background T} {gate : Cut B.grow → Node (Plus T) → Prop}
  {x y h z i w u' j l : Cut B.grow}

/-- Exact anonymous cumulative output sets along both branches of a `Delivery` under a projection
`out` satisfying `out (.inr second) = out (.inr first)` and `out (job T) = out (.inr first)`.
Since `archive` is an unordered set without multiplicity counting, the silent repair `w → j`, the
repeated emission `j → l`, and the opposite-order branch `y → z → u'` all yield the same set `F`. -/
theorem Delivery.transcript (t : Delivery B gate x y h z i w u' j l) (trim : Anchored B)
    {out : Node (Plus T) → W}
    (same : out (.inr second) = out (.inr first)) (next : out (job T) = out (.inr first)) :
    let Y := fun m => out (.inr report) = m
    let A := out (.inr first)
    let S := out (.inr review)
    let F := Receipt.add (Receipt.add Y A) S
    archive B out y = Y ∧ archive B out i = Receipt.add Y A ∧
      archive B out z = Receipt.add Y S ∧ archive B out w = F ∧
      archive B out j = F ∧ archive B out l = F ∧ archive B out u' = F := by
  intro Y A S F
  have hy : archive B out y = Y := by
    funext m
    apply propext
    constructor
    · rintro ⟨c, hc, hyc, hcm⟩
      rcases (B.sinks trim c (fixup T)).mp hc with rfl | ⟨e, rfl⟩
      · have hi : B.grow.model.seen i (job T) :=
          (t.race.actFirst.seen (job T)).mpr (Or.inl hyc)
        have hw : B.grow.model.seen w (job T) :=
          (t.race.late.seen (job T)).mpr (Or.inl hi)
        exact False.elim (t.closed (Or.inl hw))
      · cases e with
        | first =>
          rcases t.turn.forward.middle.1 with ⟨_, hy1⟩
          exact False.elim (hy1.2.1 hyc)
        | second =>
          exact False.elim (t.race.actFirst.2.1 hyc)
        | report =>
          exact hcm
        | review =>
          exact False.elim (t.race.review.2.1 hyc)
    · intro hm
      exact ⟨.inr report,
        (B.sinks trim (.inr report) (fixup T)).mpr (Or.inr ⟨report, rfl⟩),
        t.turn.forward.first.2.2, hm⟩
  have hi : archive B out i = Receipt.add Y A := by
    funext m
    apply propext
    unfold Receipt.add
    rw [archive_emit (v := out) t.race.actFirst
      ((B.sinks trim (.inr second) (fixup T)).mpr (Or.inr ⟨second, rfl⟩)) m, hy, same]
  have hz : archive B out z = Receipt.add Y S := by
    funext m
    apply propext
    unfold Receipt.add
    rw [archive_emit (v := out) t.race.review
      ((B.sinks trim (.inr review) (fixup T)).mpr (Or.inr ⟨review, rfl⟩)) m, hy]
  have hw : archive B out w = F := by
    funext m
    apply propext
    dsimp only [F, Receipt.add]
    rw [archive_emit (v := out) t.race.late
      ((B.sinks trim (.inr review) (fixup T)).mpr (Or.inr ⟨review, rfl⟩)) m, hi]
    exact Iff.rfl
  have hj : archive B out j = F := by
    funext m
    apply propext
    rw [archive_silent (v := out) t.repair (fun hout => hout (job T) B.reserve.cost) m, hw]
  have hl : archive B out l = F := by
    funext m
    apply propext
    rw [archive_emit (v := out) t.perform
      ((B.sinks trim (job T) (fixup T)).mpr (Or.inl rfl)) m, hj, next]
    constructor
    · rintro (hf | ha)
      · exact hf
      · exact Or.inl (Or.inr ha)
    · exact Or.inl
  have hu' : archive B out u' = F := by
    funext m
    apply propext
    rw [archive_emit (v := out) t.race.different
      ((B.sinks trim (.inr first) (fixup T)).mpr (Or.inr ⟨first, rfl⟩)) m, hz]
    constructor
    · rintro ((hy' | hs) | ha)
      · exact Or.inl (Or.inl hy')
      · exact Or.inr hs
      · exact Or.inl (Or.inr ha)
    · rintro ((hy' | ha) | hs)
      · exact Or.inl (Or.inl hy')
      · exact Or.inr ha
      · exact Or.inl (Or.inr hs)
  exact ⟨hy, hi, hz, hw, hj, hl, hu'⟩

end Intrinsic.Repair.Expansion
