import Storage

/-!
In storage the controller can defer arbitrarily long. To supply a new
opportunity it must eventually leave storage. Until then the two actual
histories have the same belief. Once out, they have to pay, write and
use immediately, with no new chance to wait.
-/
namespace Correction.Signal.Storage
open Correction.Paid Study
noncomputable section

variable {g : Setup} {D : Place → Prop} {π : Cell → Act} {x : Place}

def successor (g : Setup) (x : Place) (a : Act) (c : Bill) : Place :=
  ((stored g).update x.1 a (seen g x.2 c), arrive g x.2 c)

private theorem authorized (safe : (loop g).Safe D π) (hx : (loop g).Reached D π x) :
    ∃ c, offered g x.2.actual (π x.1) = some c ∧ paidFor x.2.actual c ∧
      (loop g).Reached D π (successor g x (π x.1) c) := by
  obtain ⟨c,l,p⟩ := (enabledHere ..).mp (safe x hx)
  exact ⟨c,l,p,.after hx ⟨(actual g).mpr ⟨c,l,p,rfl⟩,rfl⟩⟩

private theorem fit (safe : (loop g).Safe D π) (hx : (loop g).Reached D π x) {i r : Bool}
    (installed : x.2.actual.body = .installed i r) : i = r ∧ 1 ≤ x.2.actual.cash true := by
  obtain ⟨c,issue,paid,after⟩ := authorized safe hx
  cases a : π x.1 <;> simp [a,offered,offer,installed] at issue
  by_cases eq : i = r
  · simp [eq] at issue
    subst c
    have p := paid true
    simp [bill,Funded.clears] at p
    exact ⟨eq,by omega⟩
  · simp [eq] at issue
    subst c
    obtain ⟨_,l,_⟩ := authorized safe after
    have blocked (s : State Site Bool) (e : s.body = .failed) (a : Act) :
        offered g s a = none := by cases a <;> simp [offered,offer,e]
    rw [blocked _ rfl] at l
    contradiction

private theorem writes (safe : (loop g).Safe D π) (hx : (loop g).Reached D π x) {i : Bool}
    (openNow : x.2.actual.body = .openForWrite i) :
    g.permit = true ∧ π x.1 = .write i ∧ 2 ≤ x.2.actual.cash true := by
  obtain ⟨c,issue,_,after⟩ := authorized safe hx
  cases a : π x.1 with
  | write r =>
    simp [a,offered,offer,openNow] at issue
    obtain ⟨permit,rfl⟩ := issue
    obtain ⟨eq,p⟩ := fit safe after (i := i) (r := r) rfl
    simp [successor,arrive,post,bill] at p
    exact ⟨permit,congrArg Act.write eq.symm,by omega⟩
  | _ => simp [a,offered,offer,openNow] at issue

/-- This point is reached before the readings can separate. There
is no assumed deadline. A strictly decreasing natural rank forces a
first non-wait action from each particular starting belief. -/
theorem leaves (l : 0 ≤ g.left) (r : 0 ≤ g.right) (live : (loop g).Produces D π)
    {n : Nat} {B : Cell} (both : ∀ i, (loop g).Reached D π (B, kept g n i)) :
    ∃ (t : Nat) (C : Cell), n ≤ t ∧ (∀ i, (loop g).Reached D π (C, kept g t i)) ∧
      π C ≠ .wait := by
  obtain ⟨c, proof⟩ := live.complete ((stored g).branches _)
  suffices ∀ fuel : Nat, c.rank (B,kept g n false) ≤ fuel →
      ∃ (t : Nat) (C : Cell), n ≤ t ∧ (∀ i, (loop g).Reached D π (C,kept g t i)) ∧
        π C ≠ .wait from this _ (Nat.le_refl _)
  intro fuel
  induction fuel generalizing n B with
  | _ =>
    intro within
    by_cases waits : π B = .wait
    · let C := (stored g).update B .wait ⟨n+1,blank (n+1)⟩
      have step (i) : (loop g).step π (B,kept g n i) (C,kept g (n+1) i) := by
        change (loop g).move (B,kept g n i) (π B) _
        rw [waits]
        exact ⟨preserved g l r n i,rfl⟩
      have drop := ((proof.atPoint (both false)).2 _ (step false)).2.2
        (sameActual g (u := kept g n false) (v := kept g (n+1) false) rfl)
      have bound := Nat.lt_of_lt_of_le drop within
      first
      | exact (Nat.not_lt_zero _ bound).elim
      | rename_i k ih
        obtain ⟨t,Q,le,reach,go⟩ := ih (n := n+1) (B := C)
          (fun i => .after (both i) (step i)) (Nat.le_of_lt_succ bound)
        exact ⟨t,Q,Nat.le_trans (Nat.le_succ n) le,reach,go⟩
    · exact ⟨n,B,Nat.le_refl _,both,waits⟩

/-- If a policy sustains both alternatives at one common reading then
all four conditions are necessary, however long it chooses to wait. -/
theorem necessary (l : 0 ≤ g.left) (r : 0 ≤ g.right) (live : (loop g).Produces D π)
    {n : Nat} {B : Cell} (both : ∀ i, (loop g).Reached D π (B,kept g n i)) : enough g := by
  obtain ⟨t,C,_,reach,go⟩ := leaves l r live both
  have inspects : π C = .inspect := by
    obtain ⟨_,issue,_⟩ := authorized live.1 (reach false)
    change offered g (kept g t false).actual (π C) = _ at issue
    cases a : π C with
    | wait => exact (go a).elim
    | inspect => rfl
    | _ => simp [a,offered,offer,kept,start,machine] at issue
  let read (i : Bool) := bill (.openForWrite i) i [-2] []
  have must (i : Bool) :
      g.permit = true ∧ 2 ≤ g.left ∧ 2 ≤ g.right ∧
      π ((stored g).update C .inspect (seen g (kept g t i) (read i))) = .write i := by
    obtain ⟨c,issue,paid,after⟩ := authorized live.1 (reach i)
    change offered g (kept g t i).actual (π C) = some c at issue
    rw [inspects] at issue
    have eq : read i = c := Option.some.inj issue
    subst c
    obtain ⟨yes,act,right⟩ := writes live.1 after (i := i) rfl
    have left := paid false
    simp [successor,arrive,post,read,bill,kept,start,machine,Funded.clears] at left right
    change π ((stored g).update C (π C) (seen g (kept g t i) (read i))) = _ at act
    rw [inspects] at act
    exact ⟨yes,by omega,by omega,act⟩
  obtain ⟨permit,left,right,w0⟩ := must false
  refine ⟨?_,permit,left,right⟩
  cases msg : g.report with
  | true => rfl
  | false =>
    have same : seen g (kept g t false) (read false) = seen g (kept g t true) (read true) := by
      simp [seen,kept,msg]
    rw [same,(must true).2.2.2] at w0
    contradiction

end
#print axioms leaves
#print axioms necessary
end Correction.Signal.Storage
