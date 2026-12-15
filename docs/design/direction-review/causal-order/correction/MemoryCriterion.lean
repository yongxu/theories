import Receiving
import RobustControl

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S}

/-- An observation consisting of the current proposal's anonymous signal `o.1` together with the
set `o.2` of previously received messages. -/
abbrev Reading (M : Type u) := M × (M → Prop)

/-- Project a full reading through a uniform `push`-updated memory `mem`, keeping the current
proposal's signal intact while compressing only the prior receipt history `o.2`. -/
def keep (mem : Store M V) (o : Reading M) : M × V :=
  (o.1, mem.word o.2)

/-- Induced uncertain observation relation on `(proposal, memory-word)` pairs obtained by passing
readings from `R` through `mem`. -/
def through (R : S → E → Reading M → Prop) (mem : Store M V)
    (x : S) (e : E) (z : M × V) : Prop :=
  ∃ o, R x e o ∧ keep mem o = z

/-- A memory `mem` works for `(H, K, R)` (for an arbitrary mandate `K`, without single-action
restrictions) iff some rule depending only on `(o.1, mem.word o.2)` is robust under `R`.

Note: this is `Intrinsic.Repair.Receipt.Works`, distinct from `Expansion.Works`. Only the prior
receipt set is compressed via uniform `push`; the proposal signal is preserved, and no physical
clock, finiteness, or computability requirement is imposed. -/
def Works (H : Presentation D E) (K : Mandate S E) (R : S → E → Reading M → Prop)
    (mem : Store M V) : Prop :=
  ∃ b : M × V → Prop, Robust H K R (fun o => b (keep mem o))

/-- Requested history merges `J` are admissible for `(H, K, R)` iff some uniform `Store` respecting
`J` still works. -/
def CanMerge (H : Presentation D E) (K : Mandate S E) (R : S → E → Reading M → Prop)
    (J : (M → Prop) → (M → Prop) → Prop) : Prop :=
  ∃ (V : Type u) (mem : Store M V), Respects mem J ∧ Works H K R mem

variable {H : Presentation D E} {K : Mandate S E} {R : S → E → Reading M → Prop}
  {J : (M → Prop) → (M → Prop) → Prop}

/-- Working with memory `mem` under `R` is equivalent to robust control directly over the
projected uncertain reading relation `through R mem`. -/
theorem works_iff (mem : Store M V) :
    Works H K R mem ↔ ∃ b, Robust H K (through R mem) b := by
  constructor
  · rintro ⟨b, hrob⟩
    refine ⟨b, fun p hp => ?_⟩
    let q : S → E → Reading M := fun x e => Classical.choose (hp x e)
    have hq : Samples R q := fun x e => (Classical.choose_spec (hp x e)).1
    have hkeep : ∀ x e, keep mem (q x e) = p x e := fun x e => (Classical.choose_spec (hp x e)).2
    have heq : decideOn K (fun o => b (keep mem o)) q = decideOn K b p := by
      funext x e
      show (K.free e ∨ b (keep mem (q x e))) = (K.free e ∨ b (p x e))
      rw [hkeep x e]
    exact heq ▸ hrob q hq
  · rintro ⟨b, hrob⟩
    exact ⟨b, fun q hq => hrob (fun x e => keep mem (q x e)) (fun x e => ⟨q x e, hq x e, rfl⟩)⟩

/-- Requested merges `J` can be respected by some working `Store` iff they are respected by the
universal `quotientStore J` itself. -/
theorem can_merge_iff :
    CanMerge H K R J ↔ Works H K R (quotientStore J) := by
  constructor
  · rintro ⟨_, mem, hresp, b, hrob⟩
    let b' : M × ((M → Prop) → Prop) → Prop :=
      fun z => ∃ X, (quotientStore J).word X = z.2 ∧ b (z.1, mem.word X)
    have heq : (fun o => b (keep mem o)) = (fun o => b' (keep (quotientStore J) o)) := by
      funext o
      apply propext
      constructor
      · intro hb
        exact ⟨o.2, rfl, hb⟩
      · rintro ⟨X, hword, hb⟩
        have hm : Merges J X o.2 := (quotient_iff J X o.2).mp hword
        have hmw : mem.word X = mem.word o.2 := hresp.forced hm
        rw [hmw] at hb
        exact hb
    exact ⟨b', heq ▸ hrob⟩
  · intro hw
    exact ⟨(M → Prop) → Prop, quotientStore J, quotient_respects J, hw⟩

/-- Exact viability criterion for admissible receipt-history merges under a total reading relation
`R`, eliminating both the existential memory `Store` and the decision rule. -/
theorem can_merge_viable_iff (total : ∀ x e, ∃ o, R x e o) :
    CanMerge H K R J ↔ ∃ Z lt, RobustViable H K (through R (quotientStore J)) Z lt := by
  have htot : ∀ x e, ∃ z, through R (quotientStore J) x e z := by
    intro x e
    rcases total x e with ⟨o, hR⟩
    exact ⟨keep (quotientStore J) o, o, hR, rfl⟩
  exact Iff.trans can_merge_iff
    (Iff.trans (works_iff (quotientStore J)) (robust_iff H K (through R (quotientStore J)) htot))

end Intrinsic.Repair.Receipt
