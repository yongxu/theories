import FirstReceipts

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {M V : Type u}

/-- Finite replay reachability from one controller state to another using only messages in `ls`. -/
inductive Echoes (step : M → V → V) (ls : List M) : V → V → Prop where
  | same (v : V) : Echoes step ls v v
  | add {v w : V} {m : M} : Echoes step ls v w → m ∈ ls → Echoes step ls v (step m w)

/-- Finite replay reachability is transitive. -/
theorem Echoes.trans {step : M → V → V} {ls : List M} {u v w : V}
    (huv : Echoes step ls u v) (hvw : Echoes step ls v w) : Echoes step ls u w := by
  induction hvw with
  | same => exact huv
  | add _ hm ih => exact Echoes.add ih hm

/-- Every state reachable from `v` by replaying messages in `ls` can replay back to `v`. -/
def Returns (step : M → V → V) (ls : List M) (v : V) : Prop :=
  ∀ w, Echoes step ls v w → Echoes step ls w v

/-- From every state and recorded message list, some returning state is reachable by finite replay. -/
def Recoverable (step : M → V → V) : Prop :=
  ∀ ls v, ∃ w, Echoes step ls v w ∧ Returns step ls w

/-- Any controller over a finite state space is recoverable under finite replay of recorded messages. -/
theorem finite_returns (step : M → V → V) (fin : FinitePred (fun _ : V => True)) :
    Recoverable step := by
  intro ls v
  have hfin : FinitePred (fun u => Echoes step ls v u) :=
    fin.subset (fun _ _ => trivial)
  let lt : V → V → Prop := fun a b => Echoes step ls a b ∧ ¬ Echoes step ls b a
  have hirr : ∀ a, ¬ lt a a := fun _ h => h.2 h.1
  have htrans : ∀ {a b c}, lt a b → lt b c → lt a c :=
    fun hab hbc => ⟨hab.1.trans hbc.1, fun hca => hab.2 (hbc.1.trans hca)⟩
  rcases hfin.exists_maximal lt ⟨v, Echoes.same v⟩ hirr htrans with ⟨w, hvw, hmax⟩
  refine ⟨w, hvw, fun u hwu => ?_⟩
  exact Classical.byContradiction fun hnuw => hmax u (hvw.trans hwu) ⟨hwu, hnuw⟩

private def pickFrom (step : M → V → V) (normal : List M → V → V) (init : V) : List M → V
  | [] => init
  | m :: ls => normal (m :: ls) (step m (pickFrom step normal init ls))

/-- Choice of a representative state per first-receipt list for adversarial replay simulation:
from `step m (pick ls)`, finite replay of messages in `learn m ls` can drive the state to
`pick (learn m ls)`. This is an adversarial simulation choice and does not claim that an actual
system cooperates or guarantees replays. -/
theorem Recoverable.representative {step : M → V → V} (h : Recoverable step) (init : V) :
    ∃ pick : List M → V, pick [] = init ∧ ∀ (ls : List M) (m : M),
      Echoes step (learn m ls) (step m (pick ls)) (pick (learn m ls)) := by
  let normal : List M → V → V := fun ls v => Classical.choose (h ls v)
  have hnormal : ∀ ls v, Echoes step ls v (normal ls v) ∧ Returns step ls (normal ls v) :=
    fun ls v => Classical.choose_spec (h ls v)
  let pick : List M → V := pickFrom step normal init
  have hret : ∀ ls, Returns step ls (pick ls) := by
    intro ls
    cases ls with
    | nil =>
      intro w hw
      cases hw with
      | same => exact Echoes.same _
      | add _ hm => cases hm
    | cons m ls =>
      exact (hnormal (m :: ls) (step m (pick ls))).2
  refine ⟨pick, rfl, fun ls m => ?_⟩
  by_cases hm : m ∈ ls
  · rw [learn, if_pos hm]
    exact hret ls (step m (pick ls)) (Echoes.add (Echoes.same (pick ls)) hm)
  · rw [learn, if_neg hm]
    exact (hnormal (m :: ls) (step m (pick ls))).1

end Intrinsic.Repair.Receipt
