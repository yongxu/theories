import OnlyTheContactsIJoin
import WithTwoDifferentSenders

/-! A restriction derived from keeping the respondent active. The distinction between the two duplicate laws then cannot even enter the observer's history, regardless of how long the controller tries. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

variable {r a b : G} {μ : Field G}

/-- All currently available involutions that have spoken before
would, if they met r, affect something still protected. -/
def priorSpeakers (P s : State G) (μ : Field G) (r : G) :=
  ∀ z ∈ s, z*z = 1 → (μ z).sent → z*r ∈ P

theorem notTheProduct (on : enabled s a b) (keep : P ⊆ step s a b)
    (inside : P ⊆ s) : a*b ∉ P := by
  intro yes
  have m := keep yes
  rw [step,if_pos on,target] at m
  exact m (inside yes)

theorem stillBlocked (keep : safeguards old P s L) (right : r ∈ P)
    (blocked : (μ r).level = 3) : (written s μ L r).level = 3 := by
  induction L generalizing s μ with
  | nil => exact blocked
  | cons p L ih =>
    obtain ⟨a,b⟩ := p
    rw [safeguards,alwaysOld] at keep
    rw [written]
    apply ih keep.2
    by_cases on : enabled s a b
    · rw [tick,if_pos on]
      by_cases left : r = a
      · subst a; rw [sendSide]; exact blocked
      by_cases recv : r = b
      · subst b; rw [getSide _ on.2.2,shut _ blocked]; exact blocked
      have out : r ≠ a*b := fun e => notTheProduct on (atStart keep.2) keep.1 (e ▸ right)
      rw [untouched _ r left recv out]; exact blocked
    rw [tick,if_neg on]
    exact blocked

theorem onlyPossibleSender (prior : priorSpeakers P s μ r) (on : enabled s a b)
    (join : a = r ∨ b = r) (notLeft : r*r ≠ 1) (out : a*b ∉ P)
    (still : (tick s μ a b r).level ≠ 3) : a*a ≠ 1 := by
  intro inv
  rcases join with e|e
  · subst a;exact notLeft inv
  subst b
  have first : (μ a).sent = false :=
    Bool.eq_false_iff.mpr fun sent => out (prior a on.1 inv sent)
  apply still
  rw [tick,if_pos on,getSide _ on.2.2,first]
  rfl

theorem sustained (prior : priorSpeakers P s μ r) (on : enabled s a b)
    (left : a*a ≠ 1) : priorSpeakers P (step s a b) (tick s μ a b) r := by
  intro z mem inv sent
  rw [tick,if_pos on] at sent
  have notLeft : z ≠ a := fun e => left (e ▸ inv)
  have out : z ≠ a*b := by
    intro e
    rw [e,clearProduct _ on.2.2] at sent
    contradiction
  exact prior z ((notChanged _ out).mp mem) inv
    ((Standing.samePastBit μ notLeft out).symm.trans sent)

theorem noNewEvidence (prior : priorSpeakers P s μ r) (right : r ∈ P)
    (notLeft : r*r ≠ 1) (keep : safeguards old P s L)
    (always : involved r L) (active : live (written s μ L r) = true) :
    film involutiveLeft s L = film old s L := by
  induction L generalizing s μ with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a,b⟩ := p
    rw [safeguards,alwaysOld] at keep
    rw [written] at active
    have still : (tick s μ a b r).level ≠ 3 := by
      intro blocked
      have final := stillBlocked keep.2 right blocked
      simp [live,final] at active
    have join : a = r ∨ b = r := always _ (List.mem_cons_self ..)
    have rest : involved r L := fun _ h => always _ (List.mem_cons_of_mem _ h)
    have agree : applyRule involutiveLeft s (a,b) = step s a b ∧
        priorSpeakers P (step s a b) (tick s μ a b) r := by
      by_cases on : enabled s a b
      · have no := onlyPossibleSender prior on join notLeft
          (notTheProduct on (atStart keep.2) keep.1) still
        exact ⟨by simp [applyRule,involutiveLeft,no],sustained prior on no⟩
      simpa [applyRule,step,tick,on] using prior
    rw [film,film]
    simp only [agree.1,alwaysOld,ih agree.2 keep.2 rest active]

theorem sameTrials (eq : film R s (route old s n p) = film old s (route old s n p)) :
    route R s n p = route old s n p := by
  induction n generalizing s p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | stop => rfl
    | ask a b left right =>
      rw [route,film,film] at eq
      obtain ⟨same,after⟩ := List.cons.inj eq
      rw [route,route,same,ih (same ▸ after)]

theorem ifStillSpeaking (prior : priorSpeakers s s μ r) (here : r ∈ s)
    (notLeft : r*r ≠ 1) (keep : safe old s n p)
    (always : involved r (route old s n p))
    (active : live (written s μ (route old s n p) r) = true) :
    reads old s n p = reads involutiveLeft s n p := by
  have eq := noNewEvidence prior here notLeft keep always active
  rw [reads,reads,sameTrials eq,fromFilm _ _ _ eq]

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
