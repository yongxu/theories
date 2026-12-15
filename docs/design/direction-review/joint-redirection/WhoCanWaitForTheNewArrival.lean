import FromTheInvitationToTheNextDecision
import WhetherWaitingChangesTheStock
import WithTwoDifferentSenders

/-! Along all paths from the common two participants. No requirement about the appended action being available before the invitation is redeemed. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Standing

open Pending

open AfterChoice

theorem everyAttempt (i j : M) :
    finalAt (process (extra i j)) Place.stock (extra i j) ↔
    orderFree (now true) b g i j :=
  arbitraryLast stillAvailable (oneLeft i j)

theorem waitForU (P : Place M → Prop) :
    ensures (extra u d) P ↔ P (early u d) := by
  have off : ¬enabled (now true) u d := by decide
  have same := togetherLater (a := u) (b := d) stillAvailable off (by decide)
    (by decide) (by decide) (marks true)
  rw [oneLeft,missOrders stillAvailable off,same.1,and_self]
  rfl

theorem wakeup :
    let p := early u d
    u ∈ p.stock ∧ b ∉ p.stock ∧ p.records = ∅ ∧ u*d = b := by decide

theorem turnItAround :
    ¬finalAt (process (extra d u)) Place.stock (extra d u) ∧
    ¬finalAt (process (extra v g)) Place.stock (extra v g) := by
  rw [everyAttempt,everyAttempt]
  decide

theorem staysUnanswered :
    let t := extra g v
    finalAt (process t) Place.stock t ∧
    ensures t (fun w => w.records = {(g,v)}) := by
  dsimp only
  rw [everyAttempt,oneLeft,missOrders stillAvailable (show ¬enabled (now true) g v by decide)]
  decide

theorem overwrite :
    let w := awakened (now true) (marks true) b g v g
    finishes (extra v g) w ∧ g ∈ w.stock ∧ v ∈ w.stock ∧
      v*g = g*v ∧ u ∉ w.stock ∧ w.records = {(v,g)} := by
  have off : ¬enabled (now true) v g := by decide
  have yes := (oneLeft v g (finishes (extra v g))).mp (fun _ h => h)
  exact ⟨((missOrders stillAvailable off _).mp yes).2,by decide⟩

end Standing

end JointDecision.Attempts.Futures.Handoff.Shared
