import OverlappingReadings
import Becoming.GuardHorizon

/-!
# A common response after an action

AI-written. A first response offers actions at a declared set of current situations.
The two next readings relate histories of actions it actually permits and successors the
process can produce. Each reading may retain or forget the source and the first action.
The guard and the requirement for the next response are supplied.
-/

namespace Becoming.TwoRoundResponse

open Generative

variable {S A : Type} {I : Type u} {B : Type v}

/-- A current situation, an action the first response permits there, and a possible outcome.
`state` locates each current situation in the process. Several may have the same physical state. -/
structure History (P : Process S A) (state : I → S) (J : A → I → Prop) where
  source : I
  action : A
  next : S
  permitted : J action source
  step : P.step (state source) action next

/-- The guard holds now, the action has a successor, and every successor satisfies the guard. -/
def guarded (P : Process S A) (guard : S → Prop) (a : A) (s : S) : Prop :=
  guard s ∧ GuardHorizon.Admissible P guard 0 s a

/-- A fixed first response works through both present readings and admits one common next
response exactly under these four conditions. It covers the current situations, each offer
can be executed while keeping the guard, the offer survives a step of either present
reading, and each reachable history has one next act acceptable at every endpoint of
every finite path of either next reading. An edge of a reading compares histories at the
same stage. It takes no physical time. -/
theorem fixed_response_iff_paths (P : Process S A) (guard : S → Prop)
    (state : I → S) (J : A → I → Prop) (E F : «际» I)
    (L R : «际» (History P state J)) (G : B → History P state J → Prop) :
    ((«共应» E (fun a i => guarded P guard a (state i)) J ∧
      «共应» F (fun a i => guarded P guard a (state i)) J) ∧
      ∃ K, «共应» L G K ∧ «共应» R G K) ↔
      (∀ i, ∃ a, J a i) ∧
      (∀ a i, J a i → guarded P guard a (state i)) ∧
      (∀ a, «闭» (fun i j => E i j ∨ F i j) (J a)) ∧
      ∀ h, ∃ b, ∀ n k, «迭» (fun x y => L x y ∨ R x y) n h k → G b k := by
  have first := OverlappingReadings.shared_iff_union E F (fun a i => guarded P guard a (state i)) J
  have second := OverlappingReadings.shared_response_iff_paths L R G
  constructor
  · intro ⟨now, later⟩
    obtain ⟨safe, covers, closed⟩ := first.mp now
    exact ⟨covers, safe, closed, second.mp later⟩
  · intro ⟨covers, safe, closed, paths⟩
    exact ⟨first.mpr ⟨safe, covers, closed⟩, second.mpr paths⟩

/-- When the next response must also offer enabled, guard-preserving physical moves,
the paired responses keep the guard for two process steps from each current situation. -/
theorem guarded_two_rounds_viable (P : Process S A) (guard : S → Prop)
    (state : I → S) (J : A → I → Prop) (E F : «际» I) (L R : «际» (History P state J))
    (first : «共应» E (fun a i => guarded P guard a (state i)) J ∧
      «共应» F (fun a i => guarded P guard a (state i)) J)
    (second : ∃ K, «共应» L (fun b h => guarded P guard b h.next) K ∧
      «共应» R (fun b h => guarded P guard b h.next) K) (i : I) :
    GuardHorizon.Viable P guard 2 (state i) := by
  obtain ⟨a, offered⟩ := first.1.2.1 i
  have now := first.1.1 a i offered
  apply (GuardHorizon.viable_succ_iff P guard 1 (state i)).mpr
  refine ⟨now.1, a, now.2.1, ?_⟩
  intro t moves
  let h : History P state J := ⟨i, a, t, offered, moves⟩
  obtain ⟨K, left, _⟩ := second
  obtain ⟨b, available⟩ := left.2.1 h
  have later := left.1 b h available
  exact (GuardHorizon.viable_succ_iff P guard 0 t).mpr ⟨later.1, b, later.2⟩

end Becoming.TwoRoundResponse
