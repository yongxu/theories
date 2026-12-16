import AfterEachChange

/-! A controller acts before an old list of attempted contacts resumes.
What information is necessary for an exact material guarantee? -/
set_option autoImplicit false
namespace Concern.Pending
open Composite JointDecision.Attempts
universe u v w
variable {G : Type u} [Group G] [DecidableEq G] {W : Type v} {Q : Type w}

/-- Only material states are reversible. This does not reverse anyone's memory. -/
theorem before_iff (s t : State G) (l : Script G) :
    run s l = t ↔ s = run t l.reverse := by
  constructor
  · rintro rfl
    exact (rewind s l).symm
  · rintro rfl
    simpa only [List.reverse_reverse] using rewind t l.reverse

/-- A common budget and admission rule may constrain even adaptive plans.
The intermediate stock is forced by the target and the pending operations.
Agreement of those stocks is a check on the process, not on a supplied decoder.
The existence direction is classical and does not teach an actor a decoder. -/
theorem uniform_iff (read : W → Q) (now want : W → State G) (later : W → Script G)
    (n : ℕ) (admit : State G → Plan G → Prop)
    (seen : ∀ i j, read i = read j → now i = now j) :
    (∃ rule : Q → Plan G, ∀ i, admit (now i) (rule (read i)) ∧
        run (finish (now i) n (rule (read i))) (later i) = want i) ↔
    (∀ i, ∃ p, admit (now i) p ∧
        run (finish (now i) n p) (later i) = want i) ∧
    (∀ i j, read i = read j →
        run (want i) (later i).reverse = run (want j) (later j).reverse) := by
  constructor
  · rintro ⟨rule, ok⟩
    refine ⟨fun i => ⟨_, ok i⟩, fun i j eq => ?_⟩
    rw [← (before_iff _ _ _).mp (ok i).2, ← (before_iff _ _ _).mp (ok j).2,
      seen i j eq, eq]
  · classical
    rintro ⟨each, coherent⟩
    let rule : Q → Plan G := fun q =>
      if e : ∃ i, read i = q then Classical.choose (each e.choose) else .stop
    refine ⟨rule, fun i => ?_⟩
    have e : ∃ j, read j = read i := ⟨i,rfl⟩
    unfold rule
    rw [dif_pos e]
    have eq := e.choose_spec
    have ok := Classical.choose_spec (each e.choose)
    rw [← seen _ _ eq, before_iff, ← coherent _ _ eq]
    exact ⟨ok.1, (before_iff _ _ _).mp ok.2⟩

/-- Even a relaxed goal (just keep x, y and their product) cannot be
guaranteed before an unknown last contact, whatever the achieved stock. -/
theorem conflict {x y : G} (nc : x*y ≠ y*x) (s : State G) :
    ¬ (x ∈ s ∧ y ∈ s ∧ x*y ∈ s ∧ x*y ∈ step s x y) := by
  rintro ⟨hx,hy,hz,after⟩
  rw [step, if_pos (show enabled s x y from ⟨hx,hy,nc⟩), target] at after
  exact after hz

/-- An identical open-loop repair, of any length, is possible for a
specified end iff the pending attempt is disabled and the repair already
works on the unaltered state. -/
theorem common_suffix_iff (s t : State G) (x y : G) (l : Script G) :
    (run s l = t ∧ run (step s x y) l = t) ↔
      ¬ enabled s x y ∧ run s l = t := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun h => neverTogether ((forced h).mp rfl).1 l (b.trans a.symm), a⟩
  · rintro ⟨off,a⟩
    rw [step, if_neg off]
    exact ⟨a,a⟩

/-- When both operands must still be present, the common plan after
the possible contact needs at least two attempts, even given arbitrary
earlier preparation. Feedback here consists only of success or failure. -/
theorem two_after {s t : State G} {x y : G} {n : ℕ} {p : Plan G}
    (on : enabled s x y) (ok : sameEnd s (step s x y) t n p) : 2 ≤ n :=
  notOne ((forced on).mp rfl).1.symm ok

end Concern.Pending
