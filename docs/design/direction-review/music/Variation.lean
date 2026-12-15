import Dao.Core.Continuation
import Mathlib.Data.Fintype.Prod

/-!
Can a single finite sequence display every distinction that some
continuation could display? The candidate starts are finite. The states,
actions, questions and time to completion need not have finite bounds.
The observer retains all answers at all prefixes, including the empty one.
-/

set_option autoImplicit false
namespace Music.Variation
open Dao.Core.Continuation Dao.Core.Observation

variable {S I A Q : Type*} (step : S → A → S) (ask : Q → S → Prop)

/-- Two starts agree on all the questions at every stop in this word. -/
def Along (w : List A) (s t : S) : Prop :=
  ∀ p r, w = p ++ r → ContextEq ask (p.foldl step s) (p.foldl step t)

theorem sameAlong {s t : S} (h : Same step ask s t) (w : List A) :
    Along step ask w s t :=
  fun p _ _ q => h (p, q)

theorem alongPrefix {s t : S} {u v : List A} (h : Along step ask (u ++ v) s t) :
    Along step ask u s t := by
  intro p r eq
  exact h p (r ++ v) (by rw [eq,List.append_assoc])

/-- A distinction not yet visible that has become impossible to expose
can never be recovered on this branch. -/
theorem afterMerge {s t : S} {u : List A} (h : Along step ask u s t)
    (m : Same step ask (u.foldl step s) (u.foldl step t)) (v : List A) :
    Along step ask (u ++ v) s t := by
  intro p r eq
  rcases List.append_eq_append_iff.mp eq with ⟨a,pa,_⟩ | ⟨a,ua,_⟩
  · rw [pa,List.foldl_append,List.foldl_append]
    exact fun q => m (a,q)
  · exact h p a ua

variable (start : I → S)

/-- No prefix can erase a distinguishable pair before it has shown
a difference somewhere in that very prefix. -/
def NoLoss : Prop :=
  ∀ (u : List A) i j, Along step ask u (start i) (start j) →
    Same step ask (u.foldl step (start i)) (u.foldl step (start j)) →
      Same step ask (start i) (start j)

def Complete (w : List A) : Prop :=
  ∀ i j, Along step ask w (start i) (start j) ↔ Same step ask (start i) (start j)

private theorem extendPair (h : NoLoss step ask start) (u : List A) (i j : I) :
    ∃ v : List A, Along step ask (u ++ v) (start i) (start j) →
      Same step ask (start i) (start j) := by
  classical
  by_cases g : Same step ask (start i) (start j)
  · exact ⟨[],fun _ => g⟩
  by_contra bad
  have all (v : List A) : Along step ask (u ++ v) (start i) (start j) :=
    Classical.byContradiction (fun miss => bad ⟨v,fun yes => (miss yes).elim⟩)
  apply g
  apply h u i j (alongPrefix step ask (all []))
  rintro ⟨p,q⟩
  have eq := all p (u ++ p) [] (List.append_nil _).symm q
  rw [List.foldl_append,List.foldl_append] at eq
  exact eq

private theorem extendList (h : NoLoss step ask start) (pairs : List (I × I)) (u : List A) :
    ∃ v : List A, ∀ b ∈ pairs, Along step ask (u ++ v) (start b.1) (start b.2) →
      Same step ask (start b.1) (start b.2) := by
  induction pairs generalizing u with
  | nil => exact ⟨[], by simp⟩
  | cons a rest ih =>
    obtain ⟨v,hv⟩ := extendPair step ask start h u a.1 a.2
    obtain ⟨w,hw⟩ := ih (u ++ v)
    refine ⟨v ++ w, ?_⟩
    rw [← List.append_assoc]
    intro b hb seen
    rcases List.mem_cons.mp hb with rfl | mem
    · exact hv (alongPrefix step ask seen)
    · exact hw b mem seen

/-- The quantifier over every prefix is essential. A single successful
word alone need not make every prior choice safe to continue. -/
theorem extendEveryPrefixIff [Fintype I] :
    (∀ u : List A, ∃ v : List A, Complete step ask start (u ++ v)) ↔
      NoLoss step ask start := by
  constructor
  · intro finish u i j old merged
    obtain ⟨v,hv⟩ := finish u
    exact (hv i j).mp (afterMerge step ask old merged v)
  · intro safe u
    obtain ⟨v,hv⟩ := extendList step ask start safe (Finset.univ : Finset (I × I)).toList u
    refine ⟨v,fun i j => ⟨?_,fun g => sameAlong step ask g _⟩⟩
    exact hv (i,j) (Finset.mem_toList.mpr (Finset.mem_univ _))

/-- Restoring all starts by the same suffix suffices. Restoring the
current answers alone is a weaker condition. -/
theorem commonReturn (back : ∀ u : List A, ∃ v : List A,
    ∀ i, v.foldl step (u.foldl step (start i)) = start i) :
    NoLoss step ask start := by
  intro u i j _ merged
  obtain ⟨v,hv⟩ := back u
  rintro ⟨w,q⟩
  have yes := merged (v ++ w,q)
  simp only [after,List.foldl_append,hv] at yes
  exact yes

end Music.Variation
