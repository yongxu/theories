import MeasuredOpening
import IdentifyOutput

/-!
# EvidenceLeft: Residual Output Trace After Post-Hoc Recovery

Compares the two reachable branches of a single `Delivery` history from `z`: the unrecovered
branch `u'` (`z →(first) u'`) and the post-hoc recovered branch `l`
(`z →(second) w →(fixup T) j →(job T) l`), under an anonymous uniform signal assignment `v`
over `immediate B.grow.model` and the sink output bus `outputs B.grow.model`:
- `archive B v a` is the cumulative noticed output record at `fixup T` in state `a`.
- `Delivery.residue` proves that although the final emitted signal coincides
  (`v (job T) = v (.inr first)`), `u'` has never noticed `v (.inr second)` and the cumulative
  record at `l` is strictly that of `u'` adjoined with `v (.inr second)`.
- `Delivery.retains` deduces that `archive B v u'` is a proper subset of `archive B v l`: tests
  depending only on positive presence of signals transfer from `u'` to `l`, whereas tests
  depending on the absence of a prior `second` commitment fail at `l`.
- Scope limit: this compares cumulative output records on the same signal machine and does not
  claim physical equivalence of `u'` and `l` or preservation of arbitrary downstream tests.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

variable {T M : Type u} {B : Background T} {gate : Cut B.grow → Node (Plus T) → Prop}
  {x y h z i w u' j l : Cut B.grow}

/-- Cumulative noticed output record at `fixup T` over the physical sink channel
`outputs B.grow.model` in state `a`. -/
def archive (B : Background T) (v : Node (Plus T) → M) (a : Cut B.grow) : M → Prop :=
  notice (outputs B.grow.model) (record B.grow.model v a) (fixup T)

private theorem archive_emit {d : Node (Plus T)} {a b : Cut B.grow} {v : Node (Plus T) → M}
    (hab : AddsOne B.grow.model d a b) (hout : outputs B.grow.model d (fixup T)) (m : M) :
    archive B v b m ↔ archive B v a m ∨ v d = m := by
  have hstep := notice_add (C := outputs B.grow.model) (v := v) (r := fixup T) hab m
  exact ⟨fun hb => (hstep.mp hb).elim Or.inl (fun hd => Or.inr hd.2),
         fun ha => hstep.mpr (ha.elim Or.inl (fun heq => Or.inr ⟨hout, heq⟩))⟩

private theorem archive_silent {d : Node (Plus T)} {a b : Cut B.grow} {v : Node (Plus T) → M}
    (hab : AddsOne B.grow.model d a b) (hnout : ¬outputs B.grow.model d (fixup T)) (m : M) :
    archive B v b m ↔ archive B v a m := by
  have hstep := notice_add (C := outputs B.grow.model) (v := v) (r := fixup T) hab m
  exact ⟨fun hb => (hstep.mp hb).elim id (fun hd => False.elim (hnout hd.1)),
         fun ha => hstep.mpr (Or.inl ha)⟩

/-- Along one `Delivery` history over an anchored background, the follow-up task `job T` emits
the same signal value as `first`, `u'` has not noticed `v (.inr second)`, and the cumulative
output archive at `l` equals that of `u'` adjoined with `v (.inr second)`. -/
theorem Delivery.residue (t : Delivery B gate x y h z i w u' j l) (trim : Anchored B)
    {v : Node (Plus T) → M} {up : (M → Prop) → M}
    (hv : Signals (immediate B.grow.model) up v) (ha : Adequate v) :
    v (job T) = v (.inr first) ∧ ¬archive B v u' (v (.inr second)) ∧
    ∀ m, archive B v l m ↔ archive B v u' m ∨ v (.inr second) = m := by
  have jobEq : v (job T) = v (.inr first) :=
    (at_one hv B.job_short).trans (at_one hv B.endpoint_heights.1).symm
  have hnu2 : ¬B.grow.model.seen u' (.inr second) := fun hu2 =>
    B.reserve.distinct
      (B.grow.exclusive u' (.inr first) (.inr second) (Or.inl rfl) (Or.inr rfl)
        t.race.different.2.2 hu2)
  have hnzf : ¬B.grow.model.seen z (fixup T) := fun hzf =>
    t.repair.2.1 ((t.race.possible.seen (fixup T)).mpr (Or.inl hzf))
  have hnuf : ¬B.grow.model.seen u' (fixup T) := by
    intro huf
    rcases (t.race.different.seen (fixup T)).mp huf with hzf | hEq
    · exact hnzf hzf
    · cases hEq
  have hna : ¬archive B v u' (v (.inr second)) := fun hmem =>
    hnu2 (((B.legible trim ha jobEq).acts u' (B.reserve.readyR u' hnuf)
      (.inr second) (Or.inr rfl)).mp hmem)
  have hu' : ∀ m, archive B v u' m ↔ archive B v z m ∨ v (.inr first) = m :=
    archive_emit t.race.different ((B.sinks trim (.inr first) (fixup T)).mpr (Or.inr ⟨first, rfl⟩))
  have hw : ∀ m, archive B v w m ↔ archive B v z m ∨ v (.inr second) = m :=
    archive_emit t.race.possible ((B.sinks trim (.inr second) (fixup T)).mpr (Or.inr ⟨second, rfl⟩))
  have hj : ∀ m, archive B v j m ↔ archive B v w m :=
    archive_silent t.repair (fun hout => hout (job T) B.reserve.cost)
  have hl : ∀ m, archive B v l m ↔ archive B v j m ∨ v (job T) = m :=
    archive_emit t.perform ((B.sinks trim (job T) (fixup T)).mpr (Or.inl rfl))
  refine ⟨jobEq, hna, fun m => ?_⟩
  rw [hl m, hj m, hw m, hu' m, jobEq]
  constructor
  · rintro ((hz | h2) | h1)
    · exact Or.inl (Or.inl hz)
    · exact Or.inr h2
    · exact Or.inl (Or.inr h1)
  · rintro ((hz | h1) | h2)
    · exact Or.inl (Or.inl hz)
    · exact Or.inr h1
    · exact Or.inl (Or.inr h2)

/-- The cumulative output archive at the recovered state `l` strictly extends that of the
unrecovered branch `u'`: every output noticed at `u'` is retained at `l`, but not conversely. -/
theorem Delivery.retains (t : Delivery B gate x y h z i w u' j l) (trim : Anchored B)
    {v : Node (Plus T) → M} {up : (M → Prop) → M}
    (hv : Signals (immediate B.grow.model) up v) (ha : Adequate v) :
    (∀ m, archive B v u' m → archive B v l m) ∧ ¬ (∀ m, archive B v l m → archive B v u' m) := by
  rcases t.residue trim hv ha with ⟨_, hna, hiff⟩
  refine ⟨fun m hm => (hiff m).mpr (Or.inl hm), fun hsub => ?_⟩
  exact hna (hsub (v (.inr second)) ((hiff (v (.inr second))).mpr (Or.inr rfl)))

end Intrinsic.Repair.Expansion
