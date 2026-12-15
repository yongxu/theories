import WhoKnowsItWhen
import Mathlib.GroupTheory.Perm.Basic

/-! Two possible births, both from an initially blank set of links.
Even the orientation, private book of x and list of candidates agree. -/
namespace Composite.Ties.Return.Six
open Equiv Finset Trial
abbrev G := Perm (Fin 6)

scoped instance : DecidableEq G := fun f g =>
  if h : ∀ i, f i = g i then isTrue (Equiv.ext h)
  else isFalse (fun e => h (by rw [e]; exact fun _ => rfl))

def X : G := swap 0 1
def A : G := swap 1 2
def B : G := A⁻¹ * X
def M : G := swap 0 2 * swap 2 3
def K : G := M * swap 1 4
def Q : G := M * swap 1 5
def V : G := X * (K*K)⁻¹

def model (second d : Bool) : Trial G :=
  let k := if second then Q else K
  ⟨A,B,X,V,child (place d X V),k,V*k,d,{K,Q}⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
theorem works (second d : Bool) : (model second d).Valid := by
  cases second <;> cases d <;> constructor <;> decide

theorem tie : Q ≠ K ∧ Q*Q = K*K := by decide

theorem no_private_rule (d : Bool) (choose : Script G → Invitation.Book G → G) :
    let result := fun t : Trial G => output t.d t.x t.z
      (choose (t.front [K,Q] ++ [t.last]) (t.diary [K,Q]))
    ¬ (result (model false d) = (model false d).u ∧
       result (model true d) = (model true d).u) :=
  (works false d).incompatible (works true d) (qs := [K,Q])
    (by decide) (by simp [model]) (by simp [model]) rfl rfl rfl tie.1 choose

theorem distinct_replies (d : Bool) :
    (model true d).reply ≠ (model false d).reply ∧
    (model true d).answer ≠ (model false d).answer ∧
    (model true d).u ≠ (model false d).u := by
  cases d <;> decide

theorem different_sites (d i : Bool) :
    let p := model false d
    let q := model true d
    p.diary [K,Q] = q.diary [K,Q] ∧
    wake (full i) p.board p.last = {p.reply} ∧
    wake (full i) q.board q.last = {q.reply} ∧
    p.reply ≠ q.reply := by
  dsimp only
  refine ⟨?_,(works false d).start_break _,(works true d).start_break _,
    Ne.symm (distinct_replies d).1⟩
  rw [(works false d).private_record (by decide) (by simp [model]),
      (works true d).private_record (by decide) (by simp [model])]
  rfl

end Composite.Ties.Return.Six
