import OnlyMyEncounters

/-! Whether an offered contact works is judged by running it. Silence uses the same fallback as a missed encounter. An unsafe offer can ruin an otherwise attainable outcome. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Roles
open Several
variable {a b k : G} {H : State G} {log : G → Word} {fire : Word → Bool}

/-- Silence spends the probe slot without changing anything. -/
def attempt (z a b : G) (cmd : Option G) :=
  probeThenMake (cmd.getD z) z a b

def result (t : State G) (z a b : G) (cmd : Option G) :=
  endsAt t t (insert z t) 2 (attempt z a b cmd)

def responds (fire : Word → Bool) (t : State G) (log : G → Word) (z a b : G) :=
  InTime.Missing.served (result t z a b) (fun _ => False) (emit fire t log)

theorem cannotMiss (on : enabled t a b) (prod : a*b = z) (here : z ∈ t)
    (win : result t z a b (some x)) :
    enabled t x z ∧ x*z ∉ t := by
  change endsAt t t (insert z t) 2 (probeThenMake x z a b) at win
  have done : z ∈ finish t 2 (probeThenMake x z a b) := win.2.symm ▸ mem_insert_self ..
  have hit : enabled t x z := by
    by_contra miss
    rw [finish,probeThenMake,path,if_neg miss,run,show step t x z = t from if_neg miss] at done
    change z ∈ step t a b at done
    rw [step,if_pos on,prod,target] at done
    exact done here
  refine ⟨hit,fun h => ?_⟩
  have safe := keptAt win.1 (by decide : 1 ≤ 2) h
  change x*z ∈ step t x z at safe
  rw [step,if_pos hit,target] at safe
  exact safe h

theorem mustOffer (m : Alternatives s H) (hz : z ∈ H) (old : between s H t)
    (on : enabled s a b) (prod : a*b = z) (here : z ∈ t)
    (works : responds fire (insert k t) log z a b) :
    alone fire (insert k t) log k := by
  have live := enabledMore (old.1.trans (subset_insert k t)) on
  have need := fun x => cannotMiss (x := x) live prod (mem_insert_of_mem here)
  apply forced works
  · intro silence
    exact (need z silence).1.2.2 rfl
  intro x h ok
  obtain ⟨hit,safe⟩ := need x ok
  rcases mem_insert.mp h with e | orig
  · exact e
  rcases mem_union.mp (old.2 orig) with prior | extra
  · exact (safe (mem_insert_of_mem (old.1 (m.closes _ hz _ prior hit.2.2).1))).elim
  exact (hit.2.2 (m.parallel _ extra _ hz)).elim

theorem canOffer (m : Alternatives s H) (hz : z ∈ H) (old : between s H t)
    (on : enabled s a b) (prod : a*b = z)
    (fresh : k ∉ s) (act : k*z ≠ z*k)
    (one : alone fire (insert k t) log k) :
    responds fire (insert k t) log z a b :=
  routes one (useNewContact m hz old fresh act on prod)

theorem trueReport (m : Alternatives s H) (hz : z ∈ H) (old : between s H t)
    (on : enabled s a b) (prod : a*b = z) (fresh : k ∉ s) (act : k*z ≠ z*k) :
    let p := attempt z a b (some k)
    let r := insert k t
    (firstRead r p = true ↔ z ∈ t) ∧
    path r 2 p = [(k,z),if z ∈ t then (k,z) else (a,b)] ∧
    endsAt r r (insert z r) 2 p := by
  have yes : enabled (insert k t) k z ↔ z ∈ t := by
    exact ⟨fun h => (mem_insert.mp h.2.1).resolve_left fun e => act (by rw [e]),
      fun h => ⟨mem_insert_self ..,mem_insert_of_mem h,act⟩⟩
  refine ⟨?_,?_,useNewContact m hz old fresh act on prod⟩
  · simp [firstRead,attempt,probeThenMake,yes]
  by_cases h : z ∈ t <;> simp [attempt,probeThenMake,path,yes,h]

end Handoff.Roles

end JointDecision.Attempts.Futures
