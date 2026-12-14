import CommonAction

/-!
The generated repertoire is conserved even when individual operations
come and go. Conversely, it is a complete invariant for reachability
by live scripts, with unrestricted choice of order and length.
-/
set_option autoImplicit false
namespace JointDecision.Residue
open Composite Finset

universe u
variable {G : Type u} [Group G] [DecidableEq G]
  {s t r : State G} {x y z : G}

/-- This is a static closure, defined without scripts, intermediate
states or permission to suppress an enabled operation's product. -/
def generated (s : State G) (z : G) :=
  ∀ P : G → Prop, (∀ x ∈ s, P x) →
    (∀ x y, P x → P y → x*y ≠ y*x → P (x*y)) → P z

def reaches (s t : State G) := ∃ L, Live s L ∧ run s L = t

theorem same (s : State G) : reaches s s := ⟨[],trivial,rfl⟩

theorem reaches.trans (f : reaches s t) (g : reaches t r) : reaches s r := by
  obtain ⟨L,ok,rfl⟩ := f
  obtain ⟨M,yes,rfl⟩ := g
  exact ⟨L ++ M,(live_append ..).mpr ⟨ok,yes⟩,append ..⟩

theorem reaches.rev (f : reaches s t) : reaches t s := by
  obtain ⟨L,ok,rfl⟩ := f
  exact ⟨L.reverse,live_reverse ok,rewind ..⟩

omit [DecidableEq G] in
theorem seed (mem : x ∈ s) : generated s x := fun _ h _ => h x mem

omit [DecidableEq G] in
theorem combine (a : generated s x) (b : generated s y) (ne : x*y ≠ y*x) :
    generated s (x*y) := fun P mem op => op x y (a P mem op) (b P mem op) ne

theorem reaches.keep (f : reaches s t) (given : generated t z) : generated s z := by
  obtain ⟨L,live,rfl⟩ := f
  clear live
  intro P base closed
  apply given P _ closed
  clear given
  induction L generalizing s with
  | nil => exact base
  | cons e L ih =>
    obtain ⟨a,b⟩ := e
    rw [run]
    apply ih
    intro c mem
    by_cases on : enabled s a b
    · rw [step,if_pos on] at mem
      by_cases eq : c = a*b
      · subst c
        exact closed a b (base _ on.1) (base _ on.2.1) on.2.2
      · exact base _ ((other _ eq).mp mem)
    · rw [step,if_neg on] at mem
      exact base _ mem

/-- Insert exactly one requested operation while leaving every other
presence unchanged. No memory of the path to the current state is used. -/
theorem produce (has : generated s z) (t : State G) (base : s ⊆ t) :
    reaches t (insert z t) := by
  let family := fun _ : Unit => t
  have can : CommonAction.derived family z := by
    intro P start closed
    exact has P (fun x mem => start x (fun _ => base mem))
      (fun x y a b ne => closed x y a b ne (fun _ _ => Iff.rfl))
  obtain ⟨L,path⟩ := CommonAction.produce can (t := family) ⟨fun _ => id,fun _ => id⟩
  exact ⟨L,path ()⟩

theorem together (h : ∀ x ∈ t, generated s x) : reaches s (s ∪ t) := by
  induction t using Finset.induction_on with
  | empty => rw [union_empty]; exact same _
  | @insert x t _ ih =>
    have g := h x (mem_insert_self ..)
    rw [union_insert]
    exact (ih (fun i mem => h i (mem_insert_of_mem mem))).trans
      (produce g _ (fun _ mem => mem_union_left _ mem))

theorem classification :
    reaches s t ↔ ∀ x, generated s x ↔ generated t x := by
  constructor
  · intro f _
    exact ⟨f.rev.keep,f.keep⟩
  · intro eq
    have l : reaches s (s ∪ t) := together fun i m => (eq i).mpr (seed m)
    have r : reaches t (t ∪ s) := together fun i m => (eq i).mp (seed m)
    rw [union_comm] at r
    exact l.trans r.rev

theorem alone (old : x ∈ s) :
    reaches s (s.erase x) ↔ generated (s.erase x) x := by
  refine ⟨fun path => path.rev.keep (seed old),fun possible => ?_⟩
  have f := produce possible _ (Subset.refl _)
  rw [insert_erase old] at f
  exact f.rev

end JointDecision.Residue
