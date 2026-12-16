import Residue
import InCompany

/-! What survives the same one-time removal on either side of a birth?
Later scripts are arbitrary finite live histories. A removed operation
may be made again. No target, fixed mark, or preparation budget is used
to decide whether the set of eventual encounter pairs strictly grows. -/
namespace Composite.Possibility.Loss
open Finset JointDecision.Residue

variable {G : Type*} [Group G] [DecidableEq G] {s t : State G} {x y d a b : G}

def May (s : State G) (a b : G) := ∃ u, reaches s u ∧ enabled u a b

theorem may_iff : May s a b ↔ generated s a ∧ generated s b ∧ a*b ≠ b*a := by
  constructor
  · rintro ⟨u,f,l,r,h⟩
    exact ⟨f.keep (seed l),f.keep (seed r),h⟩
  · rintro ⟨l,r,h⟩
    have path : reaches s (s ∪ {a,b}) := by
      apply together
      intro i m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact l
      · exact r
    exact ⟨_,path,by simp,by simp,h⟩

theorem possible_before (f : reaches s t) (h : May t a b) : May s a b := by
  obtain ⟨u,p,e⟩ := h
  exact ⟨u,f.trans p,e⟩

theorem may_more (sub : s ⊆ t) (old : May s a b) : May t a b := by
  have lift {z : G} (f : generated s z) : generated t z :=
    fun P base op => f P (fun i m => base _ (sub m)) op
  obtain ⟨l,r,p⟩ := may_iff.mp old
  exact may_iff.mpr ⟨lift l,lift r,p⟩

/-- For *any* internal preparation, if the same single removal could
already occur internally leaving the other presences intact, there is
no such new eventual pair. The later removal need not be internal. -/
theorem internal_limit (prep : reaches s t) (loss : reaches s (s.erase d))
    (new : May (t.erase d) a b) : May (s.erase d) a b :=
  possible_before (loss.rev.trans prep) (may_more (erase_subset _ _) new)

theorem preserves (h : enabled s x y) (birth : x*y ∉ s)
    (old : May (s.erase d) a b) : May ((step s x y).erase d) a b := by
  apply may_more _ old
  rw [step,if_pos h,flip,if_neg birth]
  exact erase_subset_erase _ (subset_insert _ _)

/-- Reuse the other lane's script synthesis: produce the missing product
while restoring any temporary changes. -/
theorem catch_up (h : enabled s x y) (birth : x*y ∉ s)
    (old : generated (s.erase d) (x*y)) :
    reaches (s.erase d) ((step s x y).erase d) := by
  rw [step,if_pos h,flip,if_neg birth]
  by_cases f : d = x*y
  · rw [f,erase_insert_eq_erase]
    exact same _
  · rw [erase_insert_of_ne (Ne.symm f)]
    exact produce old _ (Subset.refl _)

private theorem necessary (h : enabled s x y) (birth : x*y ∉ s)
    (bad : ¬reaches (s.erase d) ((step s x y).erase d)) :
    (d = x ∨ d = y) ∧ ¬generated (s.erase d) (x*y) := by
  have g : ¬generated (s.erase d) (x*y) := fun p => bad (catch_up h birth p)
  refine ⟨?_,g⟩
  by_contra n
  exact g (combine (seed (mem_erase.mpr ⟨fun e => n (.inl e.symm),h.1⟩))
    (seed (mem_erase.mpr ⟨fun e => n (.inr e.symm),h.2.1⟩)) h.2.2)

/-- An advantage even after arbitrary preparation by the earlier
survivors is already witnessed by an immediately enabled pair. -/
theorem immediate_iff (h : enabled s x y) (birth : x*y ∉ s) (d : G) :
    (∃ a b, enabled ((step s x y).erase d) a b ∧ ¬May (s.erase d) a b) ↔
      (d = x ∨ d = y) ∧ ¬generated (s.erase d) (x*y) := by
  constructor
  · rintro ⟨a,b,l,r⟩
    exact necessary h birth (fun p => r (possible_before p ⟨_,same _,l⟩))
  · rintro ⟨rfl|rfl,g⟩
    · have e := (starts h birth).2.2
      refine ⟨_,_,⟨mem_erase.mpr ⟨(different h.2.2).1.symm,e.1⟩,
        mem_erase.mpr ⟨?_,e.2.1⟩,e.2.2⟩,fun k => g (may_iff.mp k).1⟩
      exact fun f => h.2.2 (by rw [f])
    · have e := (starts h birth).2.1
      refine ⟨_,_,⟨mem_erase.mpr ⟨?_,e.1⟩,
        mem_erase.mpr ⟨(different h.2.2).2.symm,e.2.1⟩,e.2.2⟩,
        fun k => g (may_iff.mp k).2.1⟩
      exact fun f => h.2.2 (by rw [f])

theorem gain_iff (h : enabled s x y) (birth : x*y ∉ s) (d : G) :
    (∃ a b, May ((step s x y).erase d) a b ∧ ¬May (s.erase d) a b) ↔
      (d = x ∨ d = y) ∧ ¬generated (s.erase d) (x*y) := by
  constructor
  · rintro ⟨a,b,l,r⟩
    exact necessary h birth (fun p => r (possible_before p l))
  · intro p
    obtain ⟨a,b,e,r⟩ := (immediate_iff h birth d).mpr p
    exact ⟨a,b,⟨_,same _,e⟩,r⟩

/-- Exact restoration. If a single call cannot do it, two calls
cannot either. A changed intermediate must also be tidied up. -/
theorem at_least_three (m : d ∈ s) (blocked : ¬CanLeave s d)
    (l : Script G) (ok : Live (s.erase d) l) (back : run (s.erase d) l = s) :
    3 ≤ l.length := by
  have missing (u v : G) (e : enabled (s.erase d) u v) : d ∉ step (s.erase d) u v := by
    have h : d ≠ u*v := by
      intro eq
      have before : enabled s u v :=
        ⟨(mem_erase.mp e.1).2,(mem_erase.mp e.2.1).2,e.2.2⟩
      exact blocked ((leave_by_product m).mpr ⟨u,v,before,eq.symm⟩)
    rw [step,if_pos e,other _ h]
    exact notMem_erase _ _
  cases l with
  | nil =>
    change s.erase d = s at back
    exact ((notMem_erase d s) (back.symm ▸ m : d ∈ s.erase d)).elim
  | cons p l =>
    obtain ⟨u,v⟩ := p
    have f := missing u v ok.1
    cases l with
    | nil =>
      simp only [run] at back
      rw [back] at f
      exact (f m).elim
    | cons q l =>
      obtain ⟨w,z⟩ := q
      cases l with
      | cons => simp
      | nil =>
        simp only [run] at back
        have last := ok.2.1
        have e := stay last
        rw [back] at e
        have eq : d ≠ w*z :=
          fun g => blocked ((leave_by_product m).mpr ⟨w,z,e,g.symm⟩)
        have n : d ∈ step (step (s.erase d) u v) w z := by rw [back]; exact m
        rw [step,if_pos last,other _ eq] at n
        exact (f n).elim

/-- Going from a missing item to its presence while removing a spare
one cannot be accomplished by the same call. -/
theorem two_changes (l : Script G) (ok : Live s l) (back : run s l = t)
    (miss : d ∉ s) (want : d ∈ t) (extra : a ∈ s) (gone : a ∉ t) : 2 ≤ l.length := by
  cases l with
  | nil =>
    change s = t at back
    exact (miss (back.symm ▸ want)).elim
  | cons p l =>
    obtain ⟨u,v⟩ := p
    cases l with
    | cons => simp
    | nil =>
      simp only [run,step,if_pos ok.1] at back
      rw [← back] at want gone
      by_cases h : d = u*v
      · have z : a ≠ u*v := fun e => miss (by rw [h,← e]; exact extra)
        exact (gone ((other s z).mpr extra)).elim
      · exact (miss ((other s h).mp want)).elim

end Composite.Possibility.Loss

namespace Composite.Possibility.Four
open JointDecision.Residue Loss Finset

private theorem inaccessible {d : G} {i : Fin 4} (u : Sole changed d (stillAt i))
    (f : ¬ stillAt i Z) : ¬ May (changed.erase d) X Z := by
  intro k
  apply f
  exact (may_iff.mp k).2.1 _ (fun _ m => u.rest _ (mem_erase.mp m).2 (mem_erase.mp m).1)
    (fun a b p q _ => u.closed a b p q)

/-- First preparation: the same new encounter with the bystander X
can really take place after either loss. No prior script would suffice
if the loss came first. -/
theorem first_gain :
    (enabled (ready.erase W) X Z ∧ ¬ May (changed.erase W) X Z) ∧
    (enabled (ready.erase C) X Z ∧ ¬ May (changed.erase C) X Z) :=
  ⟨⟨by decide,inaccessible newInside (by unfold stillAt; decide)⟩,
   ⟨by decide,inaccessible newOutside (by unfold stillAt; decide)⟩⟩

set_option maxRecDepth 4096 in
/-- Second preparation: even if U or T was removed first,
the survivors can produce K without using the missing party. -/
theorem detours :
    let l : Script G := [(T,J),(T*J,J)]
    let r : Script G := [(J,V),(J,J*V)]
    Live (later.erase U) l ∧ K ∈ run (later.erase U) l ∧
    Live (later.erase T) r ∧ K ∈ run (later.erase T) r := by
  dsimp only
  simp only [Live,run]
  decide

/-- No change even in the exact reachable configurations after
any one removal in the second case. Contrast with Four.renewed. -/
theorem second_equivalent (d : G) :
    reaches (later.erase d) ((step later U T).erase d) := by
  apply catch_up (by decide) (by decide)
  by_cases u : U = d
  · subst d; exact reaches.keep ⟨_,detours.1,rfl⟩ (seed detours.2.1)
  by_cases t : T = d
  · subst d; exact reaches.keep ⟨_,detours.2.2.1,rfl⟩ (seed detours.2.2.2)
  exact combine (seed (mem_erase.mpr ⟨u,by decide⟩))
    (seed (mem_erase.mpr ⟨t,by decide⟩)) (by decide)

def ThreeCalls (s : State G) (d : G) :=
  (∃ l, Live (s.erase d) l ∧ run (s.erase d) l = s ∧ l.length = 3) ∧
  ∀ l, Live (s.erase d) l → run (s.erase d) l = s → 3 ≤ l.length

set_option maxRecDepth 4096 in
theorem recovery_time :
    (ThreeCalls later U ∧ Repairs (step later U T) U) ∧
    (ThreeCalls later T ∧ Repairs (step later U T) T) := by
  obtain ⟨a,b,_,_,c,d,_⟩ := renewed
  refine ⟨⟨⟨⟨[(T,J),(T,X),(T,J)],?_⟩,at_least_three (by decide) b⟩,leave_iff.mp d⟩,
    ⟨⟨⟨[(V,U),(C,U),(V,U)],?_⟩,at_least_three (by decide) a⟩,leave_iff.mp c⟩⟩
  all_goals simp only [Live,run]; decide

def BackInTwo (d : G) :=
  let start := (step later U T).erase d
  (∃ l, Live start l ∧ run start l = later ∧ l.length = 2) ∧
  ∀ l, Live start l → run start l = later → 2 ≤ l.length

set_option maxRecDepth 4096 in
/-- Charge the preparation U,T and require the same original target.
The prepared branch now takes one call before and two after the loss.
Compare recovery_time for a different target, keeping K. -/
theorem same_target : BackInTwo U ∧ BackInTwo T := by
  have lower (d : G) (m : d ∈ later) (extra : K ∈ (step later U T).erase d)
      (l : Script G) (ok : Live ((step later U T).erase d) l)
      (back : run ((step later U T).erase d) l = later) : 2 ≤ l.length :=
    two_changes l ok back (notMem_erase d _) m extra (by decide)
  refine ⟨⟨⟨[(V,K),(U,T)],?_⟩,lower U (by decide) (by decide)⟩,
    ⟨⟨[(K,J),(U,T)],?_⟩,lower T (by decide) (by decide)⟩⟩
  all_goals simp only [Live,run]; decide

end Composite.Possibility.Four
