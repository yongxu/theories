import NoAnnouncement
import BeforeItWasOurs

/-! Run without the records of cuts, open calls or promises. This
replacement is only exact on the indicated contacts. The physical
decision consults the current participants and their incident births. -/
namespace Composite.Ties.Return
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H]

abbrev Net (H : Type*) := State H × Marks H
abbrev Pulse (H : Type*) := Net H × Marks H
def net (s : Scene H) : Net H := (s.here,s.parents)
def asScene (b : Net H) := bare b.1 b.2

def change (b : Net H) (e : Call H) : Net H :=
  if enabled b.1 e.1 e.2 then
    let y := child e
    if y ∈ one (asScene b) e then
      (b.1.erase y,b.2.filter (fun f => ¬touches y f ∧ child f ≠ y))
    else (insert y b.1,insert e b.2)
  else b

def react (b : Net H) (e : Call H) : Pulse H :=
  let t := change b e
  (t,deliveries (asScene b) (asScene t) (participated e))

def nearProcess : Process (Pulse H) (Call H) where
  step b e t := e ∈ b.2 ∧ enabled b.1.1 e.1 e.2 ∧ t = react b.1 e

variable {s t : Scene H} {e : Call H} {l : Script H}

theorem pared (s : Scene H) (k : H) :
    (view (asScene (net s)) {k}).here = (view s {k}).here ∧
    (view (asScene (net s)) {k}).parents = (view s {k}).parents := ⟨rfl,rfl⟩

theorem unchanged_reports (s t : Scene H) (active : H → Bool) :
    deliveries (asScene (net s)) (asScene (net t)) active = deliveries s t active := rfl

omit [DecidableEq H] in
theorem Made.plain (a : Made s) : Sound (asScene (net s)) :=
  ⟨a.1.1,by simp [asScene,bare]⟩

theorem Made.same_change (a : Made s) (h : Visible (asScene (net s)) e) :
    change (net s) e = net (act s e) := by
  by_cases b : enabled s.here e.1 e.2
  · have t : enabled (asScene (net s)).here e.1 e.2 := b
    have k : child e ∈ one (asScene (net s)) e ↔ child e ∈ s.here := (local_iff a.plain t).mp h
    simp only [change,show (net s).1 = s.here from rfl,b,k,if_true,act]
    split <;> rfl
  · rw [change,show (net s).1 = s.here from rfl,if_neg b,act,if_neg b]

theorem Made.direct (a : Made s) (h : Visible (asScene (net s)) e) :
    react (net s) e = (net (act s e),departing false s e) := by
  rw [react,a.same_change h,unchanged_reports,a.no_named_loss]

def prepareNet (s : Net H) : Script H → Net H → Prop
  | [], t => s = t
  | f::m, t => enabled s.1 f.1 f.2 ∧ (react s f).2 = ∅ ∧ prepareNet (react s f).1 m t

theorem External.local_path (b : External false s l t) (a : Made s) :
    prepareNet (net s) l (net t) ∧ Made t := by
  induction b with
  | nil => exact ⟨rfl,a⟩
  | @cons s t u f l b _ v k _ ih =>
    have p : act s f = t := congrArg Prod.fst k
    have d : wake (full false) s f = ∅ := congrArg Prod.snd k
    have z : departing false s f = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e n
      have o : e ∈ wake (full false) s f := by
        simp only [wake,full,if_true]
        exact mem_union_left _ (mem_union_left _ n)
      rw [d] at o; exact notMem_empty _ o
    have w := ih (p ▸ a.after f)
    rw [prepareNet,a.direct v,p,z]
    exact ⟨⟨b,rfl,w.1⟩,w.2⟩

end Composite.Ties.Return
