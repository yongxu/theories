import AfterEachChange

/-! A unique local signal at a boundary drives a real attempt. Between two boundaries even a unique signal may endanger a currently present item. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

variable {t : State M} {μ : Field M} {n : Fin 8}

/-- A command can refer only to the issuing site, never to
another site selected by a central resolver. -/
def put (t : State M) (vote : M → Bool) (x : M) :=
  if x ∈ t ∧ vote x then some x else none

def serves (t : State M) (vote : M → Bool) (i : Bool) :=
  InTime.Missing.served (Roles.result t (goal i) (pairOf i).1 (pairOf i).2) (fun _ => False)
    (put t vote)

theorem selected (h : stays n t μ) (i : Bool) :
    serves t (fun x => live (μ x)) i := by
  refine .inr ⟨key n,key n,id,if_pos ⟨h.1.2.2,(solo h).1⟩,(receives h.1 i).2.2,
    fun y _ ne => ?_⟩
  exact if_neg fun q => Bool.false_ne_true (((solo h).2 y q.1 ne).symm.trans q.2)

theorem confirms (n : Fin 8) (o : Fin 6) {i j : Fin 6} (le : i ≤ j) (z : Bool) :
    let L := making ++ arrange n o i j
    serves (run source L) (fun x => live (bare source L x)) z :=
  selected (everyOrder n o le) z

/-- Both optional births have just happened, followed by f,g.
The only volunteer at this point would temporarily remove b. -/
def middle := making ++ (arrange 1 5 0 0).take 3

theorem tooSoon :
    let t := run source middle
    let μ := bare source middle
    u ∈ t ∧ b ∈ t ∧ active t μ g ∧ (∀ x ∈ t, live (μ x) → x = g) ∧
      step t g u = t.erase b ∧ t.erase b ≠ t := by
  unfold active
  decide

theorem mustWork {vote : M → Bool} {i : Bool} {x : M}
    (present : x ∈ t) (sent : vote x) (ok : serves t vote i) :
    Roles.result t (goal i) (pairOf i).1 (pairOf i).2 (some x) := by
  have call : put t vote x = some x := if_pos ⟨present,sent⟩
  rcases ok with ⟨_,none⟩ | ⟨a,b,_,hit,res,sole⟩
  · have bad := call.symm.trans (none x id)
    contradiction
  by_cases eq : x = a
  · subst a
    obtain rfl := Option.some.inj (hit.symm.trans call)
    exact res
  have bad := call.symm.trans (sole x id eq)
  contradiction

theorem avoidsHarm {vote : M → Bool} {i : Bool} {x r : M}
    (present : x ∈ t) (sent : vote x) (old : r ∈ t)
    (harm : step t x (goal i) = t.erase r) : ¬serves t vote i := by
  intro done
  have here := keptAt (mustWork present sent done).1 (by decide : 1 ≤ 2) old
  change r ∈ step t x (goal i) at here
  rw [harm] at here
  exact notMem_erase _ _ here

theorem premature : ¬serves (run source middle) (fun x => live (bare source middle x)) false := by
  obtain ⟨_,old,yes,_,harm,_⟩ := tooSoon
  exact avoidsHarm yes.1 yes.2 old harm

end JointDecision.Attempts.Futures.Handoff.Shared
