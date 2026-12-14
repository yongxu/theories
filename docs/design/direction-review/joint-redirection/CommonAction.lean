import Catalysis

/-!
An operation can be required to leave every other presence intact.
Hidden histories may already disagree on which operations exist. What
can be done with one finite script, live at every call on every history?
-/
set_option autoImplicit false
namespace JointDecision.CommonAction
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {H : Type v}
  {s t u : H → State G} {x y z : G}

def shared (s : H → State G) (x : G) := ∀ h, x ∈ s h
def agrees (s : H → State G) (x : G) := ∀ h k, x ∈ s h ↔ x ∈ s k

def derived (s : H → State G) (z : G) :=
  ∀ P : G → Prop, (∀ x, shared s x → P x) →
    (∀ x y, P x → P y → x*y ≠ y*x → agrees s (x*y) → P (x*y)) → P z

def reaches (s t : H → State G) :=
  ∃ L, ∀ h, Live (s h) L ∧ run (s h) L = t h

def add (x : G) (s : H → State G) := fun h => insert x (s h)
def drop (x : G) (s : H → State G) := fun h => (s h).erase x

theorem refl (s : H → State G) : reaches s s := ⟨[],fun _ => ⟨trivial,rfl⟩⟩

theorem reaches.trans (f : reaches s t) (g : reaches t u) : reaches s u := by
  obtain ⟨L,a⟩ := f
  obtain ⟨M,b⟩ := g
  refine ⟨L ++ M,fun h => ?_⟩
  rw [live_append,append,(a h).2]
  exact ⟨⟨(a h).1,(b h).1⟩,(b h).2⟩

theorem reaches.rev (f : reaches s t) : reaches t s := by
  obtain ⟨L,a⟩ := f
  refine ⟨L.reverse,fun h => ?_⟩
  rw [← (a h).2]
  exact ⟨live_reverse (a h).1,rewind ..⟩

def extendsBase (s t : H → State G) :=
  (∀ x, shared s x → shared t x) ∧ (∀ x, agrees s x → agrees t x)

omit [Group G] in
theorem more (base : extendsBase s t) (x : G) : extendsBase s (add x t) := by
  refine ⟨fun _ yes h => mem_insert_of_mem (base.1 _ yes h),fun z known h k => ?_⟩
  simp only [add,mem_insert,base.2 z known h k]

omit [Group G] [DecidableEq G] in
theorem allAgree (yes : shared s x) : agrees s x :=
  fun h k => iff_of_true (yes h) (yes k)

omit [Group G] [DecidableEq G] in
theorem absent (known : agrees s x) (no : ¬shared s x) (h : H) : x ∉ s h :=
  fun mem => no (fun k => (known h k).mp mem)

theorem produce (has : derived s z) {t : H → State G} (base : extendsBase s t) :
    reaches t (add z t) := by
  let P := fun x => ∀ v : H → State G, extendsBase s v → reaches v (add x v)
  refine has P ?_ ?_ t base
  · intro x mem v sub
    have eq : add x v = v := funext fun h => insert_eq_of_mem (sub.1 _ mem h)
    rw [eq]
    exact refl _
  · intro x y hx hy ne stable v sub
    have ready (w : H → State G) (inc : extendsBase s w) :
        reaches w (add y (add x w)) := (hx w inc).trans (hy _ (more inc _))
    by_cases haveIt : shared v (x*y)
    · have eq : add (x*y) v = v := funext fun h => insert_eq_of_mem (haveIt h)
      rw [eq]
      exact refl _
    have work : reaches (add y (add x v)) (add y (add x (add (x*y) v))) := by
      refine ⟨[(x,y)],fun h => ?_⟩
      have on : enabled (insert y (insert x (v h))) x y := ⟨by simp,by simp,ne⟩
      have fresh : x*y ∉ insert y (insert x (v h)) := by
        simp [absent (sub.2 _ stable) haveIt h,(different ne).1.symm,(different ne).2.symm]
      refine ⟨⟨on,trivial⟩,?_⟩
      simp only [add,run,step,if_pos on,Composite.flip,if_neg fresh]
      rw [insert_comm (x*y) y,insert_comm (x*y) x]
    exact (ready v sub).trans (work.trans (ready _ (more sub _)).rev)

/-- If the product was present only in some histories, flipping it
leaves it present only in some histories. Neither it nor any other
such product can be an input to a common live call. -/
theorem invariant (s : H → State G) (x y : G) (on : ∀ h, enabled (s h) x y) (z : G) :
    agrees (fun h => step (s h) x y) z ↔ agrees s z := by
  have eq (h) : step (s h) x y = Composite.flip (x*y) (s h) := if_pos (on h)
  by_cases e : z = x*y
  · subst z
    simp only [agrees,eq,target,not_iff_not]
  · simp only [agrees,eq,other _ e]

theorem forced [Nonempty H] (f : reaches s t) (yes : shared t z) : derived s z := by
  obtain ⟨L,path⟩ := f
  intro P start closed
  have trace (w : H → State G) (base : ∀ x, shared w x → P x)
      (known : ∀ x, agrees w x → agrees s x) (M : Script G)
      (live : ∀ h, Live (w h) M) (atEnd : ∀ h, z ∈ run (w h) M) : P z := by
    induction M generalizing w with
    | nil => exact base z atEnd
    | cons pair M ih =>
      obtain ⟨x,y⟩ := pair
      have on (h) : enabled (w h) x y := (live h).1
      refine ih (fun h => step (w h) x y) ?_
        (fun u ok => known _ ((invariant w x y on u).mp ok)) (fun h => (live h).2) atEnd
      intro u mem
      by_cases e : u = x*y
      · subst u
        exact closed _ _ (base _ fun h => (on h).1) (base _ fun h => (on h).2.1)
          (on (Classical.arbitrary H)).2.2 (known _ ((invariant w x y on _).mp (allAgree mem)))
      · apply base
        intro h
        have q : u ∈ step (w h) x y := mem h
        rw [step,if_pos (on h),other _ e] at q
        exact q
  exact trace s start (fun _ => id) L (fun h => (path h).1) (fun h => by
    rw [(path h).2]; exact yes h)

theorem remove [Nonempty H] (before : shared s z) :
    reaches s (drop z s) ↔ derived (drop z s) z := by
  refine ⟨fun f => forced f.rev before, fun can => ?_⟩
  have f := produce can (t := drop z s) ⟨fun _ => id,fun _ => id⟩
  rw [show add z (drop z s) = s from funext fun h => insert_erase (before h)] at f
  exact f.rev

end JointDecision.CommonAction
