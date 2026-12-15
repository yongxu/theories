import AChangeOfOrder

/-! In the other order both potential replacements miss both events. Allow arbitrary responses elsewhere and multiple correct offers. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Absence

def skips (i : M) (p : Call M) := i ≠ p.1 ∧ i ≠ p.2 ∧ i ≠ p.1*p.2
def drops (L : Script M) (p : Call M) := p.1*p.2 ∈ run source L

/-- With equal time and an equal previous reading, two distant hits of
the same direction cannot leave distinct local readings. The public
hit and the direction also determine total size from the origin. -/
def locally {Q : Type*} (i : M) (read : Script M → Q) :=
  ∀ L R : Script M, L.length = R.length → read L = read R →
  ∀ p q : Call M, skips i p → skips i q →
    enabled (run source L) p.1 p.2 → enabled (run source R) q.1 q.2 →
    (drops L p ↔ drops R q) →
    read (L ++ [p]) = read (R ++ [q])

set_option maxHeartbeats 800000 in
theorem unaffected {Q : Type*} {i : M} {read : Script M → Q}
    (old : i = f ∨ i = h) (locality : locally i read) :
    read (prior ++ parallel) = read (prior ++ cFirst) := by
  have one := locality prior prior rfl rfl (u,g) (key 3,b)
    (by rcases old with rfl|rfl <;> unfold skips <;> decide)
    (by rcases old with rfl|rfl <;> unfold skips <;> decide) (by decide) (by decide) (by unfold drops;decide)
  exact locality (prior ++ [(u,g)]) (prior ++ [(key 3,b)]) rfl one (a,key 3) (a,d)
    (by rcases old with rfl|rfl <;> unfold skips <;> decide)
    (by rcases old with rfl|rfl <;> unfold skips <;> decide) (by decide) (by decide) (by unfold drops;decide)

theorem bothUnaware {Q : Type*} (read : M → Script M → Q) (issue : M → Q → Bool)
    (atF : locally f (read f)) (atH : locally h (read h)) :
    ¬ (correctOffers (here parallel) (fun i => issue i (read i (prior ++ parallel))) ∧
       correctOffers (here cFirst) (fun i => issue i (read i (prior ++ cFirst)))) := by
  unfold here
  rw [otherOrders.2.2.1,otherOrders.2.2.2.2.1]
  rintro ⟨s,t⟩
  exact noTransfer (congrArg (issue f) (unaffected (.inl rfl) atF))
    (congrArg (issue h) (unaffected (.inr rfl) atH)) s t

/-- On the original 'hidden' route h did participate.
The h,v order would lose a. The reverse order creates c. -/
theorem rightHand :
    initiates (afterBoth.erase v) v h ∧
    step afterBoth h v = afterBoth.erase a ∧ a ∈ afterBoth ∧
    step afterBoth v h = afterK ∧ step afterK v h = afterBoth ∧
    heard hidden h ≠ heard stay h := by
  rw [← meansThis _ (by decide : enabled (afterBoth.erase v) a h) h]
  decide

end Absence

end JointDecision.Attempts.Futures.Handoff.Shared
