import AdaptiveTest
import Dao.Core.FiniteLog

/-!
# An exact account of what one adaptive transcript can certify

Queries can be chosen from an arbitrary type and may depend on the entire
previous history, including failures. Only the queries actually made on
this branch matter for its corresponding information set.
-/
set_option autoImplicit false
namespace Transcript

open AdaptiveTest Dao.Core.FiniteLog
universe u v
variable {X : Type u} {T : Type v} (reply : X → T → Bool) (ask : List Bool → T)

def questions (x : X) : Nat → List T
  | 0 => []
  | n+1 => ask (history reply ask x n) :: questions x n

theorem length (x : X) (n : Nat) : (questions reply ask x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [questions,List.length_cons,ih]

theorem same (x y : X) (n : Nat) :
    history reply ask x n = history reply ask y n ↔
      ∀ t ∈ questions reply ask x n, reply x t = reply y t := by
  induction n with
  | zero => exact ⟨(fun _ _ m => nomatch m),fun _ => rfl⟩
  | succ n ih =>
    rw [history,history,questions,List.cons.injEq]
    constructor
    · rintro ⟨a,b⟩ t m
      cases m with
      | head => exact a.trans (congrArg (fun h => reply y (ask h)) b.symm)
      | tail _ m => exact ih.mp b t m
    · intro eq
      have prev := ih.mpr fun t m => eq t (.tail _ m)
      exact ⟨(eq _ (.head _)).trans (congrArg (fun h => reply y (ask h)) prev),prev⟩

def log (n : Nat) (x : X) := history reply ask x n

theorem exact (safe : X → Prop) (n : Nat) :
    ExactPrefixCert (log reply ask) (fun _ => True) safe n ↔
      ∀ x y, (∀ t ∈ questions reply ask x n, reply x t = reply y t) → (safe x ↔ safe y) := by
  rw [exactCertIffFibers]
  exact ⟨fun h x y e => h x y trivial trivial ((same _ _ _ _ _).mpr e),
    fun h x y _ _ e => h x y ((same _ _ _ _ _).mp e)⟩

#print axioms length
#print axioms same
#print axioms exact

end Transcript
