import SeedSafeTest
import SeedGenerations

/-!
Several possible worlds. Compressing an adaptive strategy to the first
informative experiment requires preserving the endpoint in all remaining
worlds at once. The joint answer vector is used only for a proof of search
depth. The physical learner never gets this vector.
-/
namespace Seed.Family
variable {A O R : Type} {x y s p : List A} {k : Nat} {f : List A → O}
    {H : List (List A → O)} {c : Session A O R} {out : R → List A → O}

def Valid (k : Nat) (H : List (List A → O)) := ∀ f, f ∈ H → Cap f (k+1)

def vector (H : List (List A → O)) (w : List A) := H.map (fun f => f w)

/-- Joint residual count minus one, as an upper bound. -/
def span (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (k+1)*span k n+k

theorem size (k n : Nat) : span k n+1 = (k+1)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [span,Nat.pow_succ,← ih,Nat.mul_comm _ (k+1),Nat.mul_succ]
    rfl

theorem each : Same (vector H) x y ↔ ∀ f, f ∈ H → Same f x y := by
  induction H with
  | nil =>
    refine ⟨fun _ _ m => (by cases m),fun _ _ => rfl⟩
  | cons g H ih =>
    constructor
    · intro h f m
      rcases memCons.mp m with rfl | t
      · exact fun u => (List.cons.inj (h u)).1
      · exact ih.mp (fun u => (List.cons.inj (h u)).2) f t
    · intro h u
      have head := h g (.head _) u
      have tail := ih.mpr (fun f m => h f (.tail _ m)) u
      change g (x ++ u) :: vector H (x ++ u) = g (y ++ u) :: vector H (y ++ u)
      rw [head,tail]

/-- A successful plan is still successful from an equivalent starting history. -/
theorem moveStart (e : Same f x y) (h : Solves out c f x) : Solves out c f y := by
  induction c generalizing x y with
  | finish r => exact ⟨fun u => (h.1 u).trans (e u),h.2.before e.symm.reach⟩
  | probe p next ih =>
    change Solves out (next (f (x ++ p))) f (x ++ p) at h
    rw [e p] at h
    exact ih _ (e.after p) h

variable [DecidableEq O]

private theorem joint (abc : Alphabet A) (h : Valid k H) :
    Cap (vector H) (span k H.length+1) := by
  induction H with
  | nil =>
    exact capBy _ (fun _ => ()) [()] (fun _ => .head _) (fun _ _ _ _ => rfl)
  | cons g H ih =>
    have a := h g (.head _)
    have b := ih (fun f m => h f (.tail _ m))
    let n := span k H.length
    let code (w : List A) := (representative abc k g w, representative abc n (vector H) w)
    let pool := pairs (basis abc k g) (basis abc n (vector H))
    have present (w) : code w ∈ pool :=
      memFlat.mpr ⟨_,(represents abc a w).1,memMap.mpr ⟨_,(represents abc b w).1,rfl⟩⟩
    have pair {u v : List A} (e : code u = code v) : Same (vector (g :: H)) u v := by
      have left := (represents abc a u).2
      have right := (represents abc b u).2
      have e₁ : representative abc k g u = representative abc k g v := congrArg Prod.fst e
      have e₂ : representative abc n (vector H) u = representative abc n (vector H) v :=
        congrArg Prod.snd e
      rw [e₁] at left
      unfold n at e₂
      rw [e₂] at right
      apply each.mpr
      intro f m
      rcases memCons.mp m with rfl | t
      · exact left.trans (represents abc a v).2.symm
      · exact each.mp (right.trans (represents abc b v).2.symm) f t
    have cap := capBy _ code pool present (fun _ _ => pair)
    unfold pool at cap
    rw [pairSize] at cap
    have times : span k (g :: H).length+1 = (k+1)*(n+1) := (Nat.mul_succ (k+1) n).symm
    rw [times]
    exact cap.larger (Nat.mul_le_mul (sizeBound abc a) (sizeBound abc b))

theorem commonShort (abc : Alphabet A) (h : Valid k H) (s p : List A) :
    ∃ u, u.length ≤ span k H.length ∧ ∀ f, f ∈ H → Same f (s ++ p) (s ++ u) := by
  obtain ⟨u,b,e⟩ := reaches abc ((joint abc h).after s) p
  exact ⟨u,b,each.mp ((fromSame _ s p u).mp e)⟩

def filterBy (H : List (List A → O)) (s : List A) (o : O) :=
  keep (fun f => f s = o) H

theorem inBranch {o : O} : f ∈ filterBy H s o ↔ f ∈ H ∧ f s = o := by
  refine ⟨?_,fun h => kept h.1 h.2⟩
  unfold filterBy
  induction H with
  | nil => intro m; cases m
  | cons g H ih =>
    rw [keep]
    by_cases e : g s = o
    · rw [if_pos e]
      intro m
      rcases memCons.mp m with rfl | t
      · exact ⟨.head _,e⟩
      · exact ⟨.tail _ (ih t).1,(ih t).2⟩
    · rw [if_neg e]
      exact fun m => ⟨.tail _ (ih m).1,(ih m).2⟩

def Split (H : List (List A → O)) (s : List A) :=
  ∃ f, f ∈ H ∧ ∃ g, g ∈ H ∧ f s ≠ g s

instance splitDec (H : List (List A → O)) (s : List A) : Decidable (Split H s) := by
  unfold Split
  infer_instance

theorem shrinks (h : Split H s) (o : O) : (filterBy H s o).length < H.length := by
  obtain ⟨a,m,b,n,ne⟩ := h
  by_cases e : a s = o
  · exact fewer n (fun p => ne (e.trans p.symm))
  · exact fewer m e

/-- Consensus on the entire future at this point, with an opportunity left. -/
def Ready (H : List (List A → O)) (s : List A) :=
  (∀ f, f ∈ H → Opportunity f s) ∧
    ∀ f, f ∈ H → ∀ g, g ∈ H → ∀ u, f (s ++ u) = g (s ++ u)

theorem first (h : ∀ f, f ∈ H → Solves out c f s) :
    ∃ w, Ready H (s ++ w) ∨ (Split H (s ++ w) ∧
      ∃ next : O → Session A O R, ∀ f, f ∈ H →
        Solves out (next (f (s ++ w))) f (s ++ w)) := by
  cases H with
  | nil => exact ⟨[],.inl ⟨fun _ m => (by cases m),fun _ m => by cases m⟩⟩
  | cons a H =>
    induction c generalizing s with
    | finish r =>
      refine ⟨[],?_⟩
      rw [appNil]
      exact .inl ⟨fun f m => (h f m).2,fun f m g t u =>
        ((h f m).1 u).symm.trans ((h g t).1 u)⟩
    | probe p next ih =>
      by_cases split : Split (a :: H) (s ++ p)
      · exact ⟨p,.inr ⟨split,next,h⟩⟩
      have same (f) (m : f ∈ a :: H) : f (s ++ p) = a (s ++ p) :=
        Decidable.of_not_not (fun ne => split ⟨f,m,a,.head _,ne⟩)
      have success (f) (m : f ∈ a :: H) : Solves out (next (a (s ++ p))) f (s ++ p) := by
        rw [← same f m]
        exact h _ m
      obtain ⟨w,q⟩ := ih _ success
      exact ⟨p ++ w,assoc s p w ▸ q⟩

end Seed.Family
