import RecordsInUse

/-! Use the same incident evidence at every attempt, including the handoff itself. The update of the world, the laws for relaying marks and the choice of attempts are still supplied. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

namespace Net
variable {z : Net H} {b : Notes H}

def recognized (s : Scene H) (b : Notes H) (e : Call H) :=
  child e ∈ one s e ∨ readPair b e

instance (s : Scene H) (b : Notes H) (e : Call H) : Decidable (recognized s b e) := by
  unfold recognized;infer_instance

def withdrawHere (z : Net H) (e : Call H) : Net H :=
  let r := cut z.site e
  let added := ((joins z.site e).filter (fun f => ¬touches (child f.1) e)).image (now (child e))
  let b := z.lit ∪ (if e ∈ z.lit then added else ∅)
  ⟨r,kinLoss z.site b (child e),z.silent ∩ r.later⟩

def formHere (z : Net H) (e : Call H) : Net H :=
  let r := if e ∈ z.lit then
      {born z.site e with later :=
        z.site.later.filter (fun t => ¬touches t.1 e ∨ restAt z.lit e t.1)}
    else born z.site e
  let added := (z.sending.later.filter (fun t => touches t.1 e)).image (release (child e))
  let stop := if e ∈ z.lit then
      z.sending.later.filter (fun t => touches t.1 e ∧ restAt z.lit e t.1 ∧
        ¬ keepFor z.sending z.lit e t)
    else ∅
  ⟨r,z.lit.erase e ∪ (if e ∈ z.lit then added else ∅),(z.silent ∩ r.later) ∪ stop⟩

def byReport (z : Net H) (b : Notes H) (e : Call H) : Net H :=
  if enabled z.site.here e.1 e.2 then
    if recognized z.site b e then z.withdrawHere e else z.formHere e
  else ⟨z.site,z.lit,z.silent ∩ z.site.later⟩

def track (s : Scene H) (b : Notes H) (e : Call H) (t : Scene H) :=
  if enabled s.here e.1 e.2 then revise b s e t else b

def execute (z : Net H) (b : Notes H) : Script H → Net H × Notes H
  | [] => (z,b)
  | f::l =>
    let t := z.byReport b f
    execute t (track z.site b f t.site) l

def accurate (s : Scene H) (b : Notes H) (e : Call H) :=
  enabled s.here e.1 e.2 → (recognized s b e ↔ child e ∈ s.here)

theorem sameStep (h : accurate z.site b e) : z.byReport b e = z.advance e := by
  by_cases a : enabled z.site.here e.1 e.2
  · rw [byReport,if_pos a,if_congr (h a) rfl rfl]
    by_cases p : child e ∈ z.site.here
    · simp [p,a,withdrawHere,advance,sharing,act,send,respond,dispatch,withhold]
    have a' : enabled z.sending.here e.1 e.2 := a
    have p' : child e ∉ z.sending.here := p
    by_cases q : e ∈ z.lit <;>
      simp [q,a,p,a',p',formHere,advance,sharing,act,send,respond,dispatch,withhold]
  have a' : ¬enabled z.sending.here e.1 e.2 := a
  simp [a,a',byReport,advance,sharing,act,send,respond,dispatch,withhold]

theorem execAppend (z : Net H) (b : Notes H) (l q : Script H) :
    execute z b (l ++ q) = execute (execute z b l).1 (execute z b l).2 q := by
  induction l generalizing z b with
  | nil => rfl
  | cons f l ih => exact ih _ _

end Net

end Composite.Ties.Returns
