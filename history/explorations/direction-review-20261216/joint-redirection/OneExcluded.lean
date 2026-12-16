import StillOutside

/-!
Quantify over arbitrary schedules. Even allowing every place to start,
unbounded activity on a finite balanced field requires a particular
nonzero place to remain untouched while it could act at every time.
-/
set_option autoImplicit false
namespace Division.Return.OpenContact
open Finset
variable {I K : Type} [Fintype K] [DecidableEq I]
  {r : State I K} {m a : I} {s : ℕ → I × I}

def omitted (r : State I K) (s : ℕ → I × I) (a : I) :=
  pending r a ∧ ∀ n, ¬heardAt r s a n

def keepsMoving (r : State I K) (s : ℕ → I × I) :=
  ∀ n, ∃ t, n ≤ t ∧ moved r s t

theorem alwaysReady (h : Hub r.rows m) (left : omitted r s a) (n : ℕ) :
    let q := run r s n
    q.rows a = r.rows a ∧ q.data a = r.data a ∧
      ∃ b, Hub q.rows b ∧ effective q a b ∧ meet q a b ≠ q := by
  have p := (remaining (s := s) h a n).mpr ⟨left.1,fun t _ => left.2 t⟩
  obtain ⟨b,now⟩ := current h s n
  have on := (sendTo now a).mp p
  exact ⟨(unchanged h p).1,(unchanged h p).2,b,now,on,(fire now on).2.2.2⟩

theorem neverRest (go : keepsMoving r s) (n : ℕ) : ¬quiet (run r s n) := by
  intro stopped
  have same (t : ℕ) (lt : n ≤ t) : run r s t = run r s n := by
    induction t,lt using Nat.le_induction with
    | base => rfl
    | succ k _ ih => rw [run,ih,miss (stopped _ _)]
  obtain ⟨t,l,d⟩ := go n
  exact d ((same _ (Nat.le_succ_of_le l)).trans (same _ l).symm)

theorem ifCovered [Fintype I] (h : Hub r.rows m) (total : JointDecision.Field.balanced r.data)
    (all : ∀ a, pending r a → ∃ t, heardAt r s a t) :
    ∃ n, quiet (run r s n) := by
  classical
  have bound (a : I) : ∃ b : ℕ, pending r a → ∃ t, t < b ∧ heardAt r s a t := by
    by_cases p : pending r a
    · obtain ⟨t,d⟩ := all a p
      exact ⟨t+1,fun _ => ⟨t,by omega,d⟩⟩
    exact ⟨0,fun e => (p e).elim⟩
  choose b good using bound
  let n := univ.sup b
  obtain ⟨_,now⟩ := current h s n
  have bal : JointDecision.Field.balanced (run r s n).data := (fixedSum h s n).trans total
  refine ⟨n,(silence now bal).mpr fun a p => ?_⟩
  obtain ⟨before,avoids⟩ := (remaining h a n).mp p
  obtain ⟨t,lt,took⟩ := good a before
  exact avoids t (lt_of_lt_of_le lt (le_sup (f := b) (mem_univ a))) took

theorem unrepresented [Fintype I] (h : Hub r.rows m)
    (total : JointDecision.Field.balanced r.data) :
    (∀ n, ¬quiet (run r s n)) ↔ ∃ a, omitted r s a := by
  constructor
  · intro live
    by_contra no
    have all : ∀ a, pending r a → ∃ t, heardAt r s a t := fun a p =>
      Classical.byContradiction fun e => no ⟨a,p,fun t d => e ⟨t,d⟩⟩
    obtain ⟨n,off⟩ := ifCovered h total all
    exact live n off
  · rintro ⟨a,left⟩ n off
    obtain ⟨b,_,on,_⟩ := (alwaysReady h left n).2.2
    exact off a b on

theorem exclusion [Fintype I] (h : Hub r.rows m) (fromZero : JointDecision.Field.Distributed r.rows r.data)
    (go : keepsMoving r s) :
    ∃ a, omitted r s a ∧ ∀ n, ∃ b, Hub (run r s n).rows b ∧
      meet (run r s n) a b ≠ run r s n := by
  obtain ⟨a,left⟩ :=
    (unrepresented h (JointDecision.Field.origin.mp fromZero).2).mp (neverRest go)
  refine ⟨a,left,fun n => ?_⟩
  obtain ⟨b,now,_,diff⟩ := (alwaysReady h left n).2.2
  exact ⟨b,now,diff⟩

end Division.Return.OpenContact
