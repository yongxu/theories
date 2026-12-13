import PaidStep

/-! A projection of the recorded traces onto letters and accounts.
The actual payments, program indices and earnings are inputs. No claim
about the correctness of the learner or its evaluation is encoded. -/
namespace Correction.Receipts
open Paid

structure Ticket where
  received : Nat
  outgoing : Nat
  left : List Int
  right : List Int

abbrev Account := State Nat Bool

def terms (left right : Nat) : Law Nat Bool Nat Ticket := fun x t =>
  if x.body = t.received then
    some ⟨t.outgoing,t.outgoing,fun j => if j then right else left,
      fun j => if j then t.right else t.left⟩
  else none

def pay (x : Account) (t : Ticket) (l r : Nat) : Option Account :=
  (run (terms l r) x t).map Prod.snd

/-- The right holder was registered and G kept the letter in both
instances. Only the ending accounts decide whether to reserve the fee.
The last two balances include the owner's still protected amount. -/
def carry (originL originR : Int) (word : Nat) (left right : Int)
    (work g h i : Ticket) : Option (Int × Int × Bool × Nat × Int × Int) := do
  let start : Account := ⟨word,fun j => if j then right else left⟩
  let job ← pay start work 65536 65536
  let out ← pay job g 0 0
  if out.cash false < originL ∨ out.cash true < originR then none
  else
    let save := decide (originR + 16384 ≤ out.cash true)
    let kept : Nat := if save then 16384 else 0
    let entry ← pay out ⟨out.body,out.body,[-16384],[-16384]⟩ 0 kept
    let first ← pay entry h 0 kept
    let last ← pay first i 0 kept
    return (out.cash false,out.cash true,save,last.body,last.cash false,last.cash true)

end Correction.Receipts
