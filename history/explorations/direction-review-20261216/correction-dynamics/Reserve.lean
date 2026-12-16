import ReportedStep

/-!
A protected amount is still owned. If the entire subsequent procedure
uses only spendable balances, it behaves exactly as if the amount had
already been spent, including all future adaptive purchases and reports.
-/
namespace Correction.Paid.Reserve
open Generative.InquirySufficiency Study
noncomputable section

variable {I X J O A R : Type} {H : ℕ → Type} [∀ n, Fintype (H n)]
  (h : J → Nat)

def free (x : State X J) : State X J :=
  ⟨x.body,fun j => x.cash j - h j⟩

def view (u : Point X J H) : Point X J H :=
  ⟨u.time,u.record,free h u.actual⟩

def protect (c : Change X J O) : Change X J O :=
  { c with protectedCash := fun j => h j + c.protectedCash j }

theorem paid (x : State X J) (c : Change X J O) :
    paidFor x (protect h c) ↔ paidFor (free h x) c := by
  simp only [paidFor,protect,free,Nat.cast_add,sub_add_eq_sub_sub]

theorem carry (x : State X J) (c : Change X J O) :
    free h (post x (protect h c)) = post (free h x) c := by
  unfold free post protect
  congr 1
  funext j
  dsimp only
  omega

variable [Fintype J] (s : Study I X J O A H)

/-- All account-dependent choices, including authority and stake, use
the same spendable balances throughout this part of the run. -/
def withReserve : Study I X J O A H :=
  { s with law := fun x a => (s.law (free h x) a).map (protect h) }

theorem sameStep (u : Point X J H) (a : A) (f k : Point X J H → Prop)
    (same : ∀ v, f v ↔ k (view h v)) :
    (withReserve h s).continues u a f ↔ s.continues (view h u) a k := by
  rw [continuesIff,continuesIff]
  constructor
  · rintro ⟨d,issued,ok,safe,more⟩
    obtain ⟨c,offer,rfl⟩ := Option.map_eq_some_iff.mp issued
    refine ⟨c,offer,(paid h ..).mp ok,safe,fun y hy => ?_⟩
    have e := (same _).mp (more y hy)
    simpa only [view,carry] using e
  · rintro ⟨c,offer,ok,safe,more⟩
    refine ⟨protect h c,Option.map_eq_some_iff.mpr ⟨c,offer,rfl⟩,(paid h ..).mpr ok,
      safe,fun y hy => (same _).mpr ?_⟩
    simpa only [view,carry] using more y hy

variable (goal : State X J → Prop)

theorem sameWord (u : Point X J H) (as : List A) :
    Completes (withReserve h s).move (withReserve h s).certain
      (fun v => goal (free h v.actual)) u as ↔
      Completes s.move s.certain (fun v => goal v.actual) (view h u) as := by
  induction as generalizing u with
  | nil => rfl
  | cons a as ih =>
    exact sameStep h s u a
      (fun v => Completes (withReserve h s).move (withReserve h s).certain
        (fun w => goal (free h w.actual)) v as)
      (fun v => Completes s.move s.certain (fun w => goal w.actual) v as) ih

theorem samePlan (word : R → List A) (u : Point X J H) {n : ℕ} (p : Policy A R H n) :
    (withReserve h s).executes word (goal ∘ free h) u p ↔
      s.executes word goal (view h u) p := by
  induction p generalizing u with
  | unavailable => rfl
  | stop r => exact sameWord h s goal u (word r)
  | probe a d ih =>
    exact sameStep h s u a
      (fun v => (withReserve h s).executes word (goal ∘ free h) v (d (notice u a v)))
      (fun v => s.executes word goal v (d (notice u a v))) (fun v => ih _ v)

end

#print axioms paid
#print axioms carry
#print axioms sameStep
#print axioms sameWord
#print axioms samePlan
end Correction.Paid.Reserve
