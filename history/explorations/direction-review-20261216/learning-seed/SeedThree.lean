import SeedPolicy
import SeedLineage
import SeedLoss

/-!
Three possible starting phases of the same device. The general procedure
works. In contrast with two possibilities, one binary answer cannot suffice,
even if the experiment is arbitrarily long and the desired prediction is
only for the reached state.
-/
namespace Seed.Three
open Counter Coupling Family

def phase (p : List Unit) := fromWord (answers (clock 2)) p
def casesOf := [phase [],phase [()],phase [(),()]]

theorem eachCyclic {f : List Unit → Bool} (m : f ∈ casesOf) : Cyclic f 2 := by
  rcases memCons.mp m with rfl | t
  · exact (regular 2).after []
  rcases memCons.mp t with rfl | u
  · exact (regular 2).after [()]
  rcases memCons.mp u with rfl | v
  · exact (regular 2).after [(),()]
  · cases v

theorem valid : Valid 2 casesOf := fun _ m => (eachCyclic m).exact.1

theorem possible : (synth unary Loss.bits false 2 casesOf []).isSome = true := by
  apply (policyIff unary Loss.bits false valid []).mpr
  refine ⟨Book Unit Bool,fun b => b.predict unary 2,learn unary Loss.bits 2,?_⟩
  intro f m
  exact ⟨startRead unary (valid f m) (learned unary Loss.bits (valid f m)),
    (eachCyclic m).live (Nat.le_refl _) _⟩

private theorem cycles (n t : Nat) :
    clock 2 ((n + (n+n)) + t) = clock 2 t := by
  induction n with
  | zero => rw [Nat.zero_add]
  | succ n ih =>
    have e : n+1+(n+1+(n+1)) = 3 + (n+(n+n)) := by
      rw [Nat.succ_add, Nat.succ_add, Nat.add_succ, Nat.add_succ, Nat.add_succ]
      rw [Nat.add_comm 3]
    rw [e,Nat.add_assoc,Nat.add_comm 3]
    exact ih

private theorem restore (p w u : List Unit) :
    phase p (w ++ (wait (w.length+w.length) ++ u)) = phase p u := by
  unfold phase fromWord answers
  rw [len,len,len,waitLength,len,← Nat.add_assoc w.length,← Nat.add_assoc p.length,
    Nat.add_comm p.length, Nat.add_assoc]
  exact cycles _ _

private theorem collision (x y z : Bool) : x = y ∨ x = z ∨ y = z := by
  cases x <;> cases y <;> cases z <;> decide

theorem notOne (w : List Unit) :
    ¬ ∃ decode : Bool → List Unit → Bool, ∀ f, f ∈ casesOf →
      ∀ u, decode (f w) u = f (w ++ u) := by
  rintro ⟨d,h⟩
  have same (p q : List Unit) (a : phase p ∈ casesOf) (b : phase q ∈ casesOf)
      (e : phase p w = phase q w) (u : List Unit) : phase p u = phase q u := by
    rw [← restore p w u,← restore q w u,← h _ a,← h _ b,e]
  have a : phase [] ∈ casesOf := .head _
  have b : phase [()] ∈ casesOf := .tail _ (.head _)
  have c : phase [(),()] ∈ casesOf := .tail _ (.tail _ (.head _))
  rcases collision (phase [] w) (phase [()] w) (phase [(),()] w) with e | e | e
  · exact Bool.false_ne_true (same _ _ a b e [()])
  · exact Bool.false_ne_true (same _ _ a c e [])
  · exact Bool.false_ne_true (same _ _ b c e [])

end Seed.Three
