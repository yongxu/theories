import Dao.Core.Kernel.Arithmetic
import Dao.Alignment.Theory.ReviewDepth
import Dao.Core.Kernel.CommonReading

set_option genInjectivity false
set_option autoImplicit false

/-!
# How far can mutual uncertainty propagate?

**Main theorem.** `allLevelsIff`: A fact holds at every finite depth of mutual uncertainty if and only if it lies in the greatest fixed point of the group box operator.

The question is when a group shares common sight of a fact.
Here P.step s i t means that participant i cannot rule out t at s.
These are comparisons of possible situations, not actions or elapsed time.
The general results allow directed comparisons and arbitrary groups. The
two-record specialization uses equality of either person's observations.
-/

namespace Dao.Alignment.Theory.MutualReading

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.CommonReading
open Dao.Alignment.ReviewDepth

universe u v
variable {S X Y : Type u} {I : Type v} (P : Process S I) (p : S → Prop)

/-- Level zero checks the fact itself. The empty review in rounds precedes it. -/
def Level (k : Nat) : S → Prop := rounds (guardBoxOp (stepRel P) p) (k + 1)

/-- The states reached in at most k changes of perspective. -/
def Ball (s : S) (k : Nat) (t : S) : Prop :=
  ∃ w, w.length ≤ k ∧ Trace P s w t

theorem levelIff (k : Nat) (s : S) :
    Level P p k s ↔ ∀ t, Ball P s k t → p t := by
  induction k generalizing s with
  | zero =>
    constructor
    · rintro h t ⟨_, le, tr⟩
      cases tr with
      | nil => exact h.1
      | cons => exact (Nat.not_succ_le_zero _ le).elim
    · intro h
      exact ⟨h s ⟨[], Nat.le_refl 0, .nil s⟩, fun _ _ => True.intro⟩
  | succ k ih =>
    constructor
    · rintro h t ⟨_, le, tr⟩
      cases tr with
      | nil => exact h.1
      | cons edge rest =>
        exact (ih _).mp (h.2 _ ⟨_, edge⟩) t ⟨_, Nat.le_of_succ_le_succ le, rest⟩
    · intro h
      refine ⟨h s ⟨[], Nat.zero_le _, .nil s⟩, ?_⟩
      rintro x ⟨i, edge⟩
      apply (ih x).mpr
      rintro t ⟨w, le, tr⟩
      exact h t ⟨i :: w, Nat.succ_le_succ le, .cons edge tr⟩

/-- The universal guard lets *all* finite levels suffice even when there are
infinitely many alternatives. No general continuity of monotone operators. -/
theorem allLevelsIff (s : S) :
    (∀ k, Level P p k s) ↔ Gfp (guardBoxOp (stepRel P) p) s := by
  refine ⟨fun h => (gfpStepViability P p s).mpr ?_,
    fun h k => gfpRounds (guardBoxOpMono _ _) _ _ h⟩
  rintro t ⟨w, tr⟩
  exact (levelIff P p w.length s).mp (h _) t ⟨w, Nat.le_refl _, tr⟩

/-- Sharp local criterion for a depth to suffice independently of the fact.
Necessity uses the ball itself as the fact under review. -/
theorem depthIffRadius (s : S) (k : Nat) :
    (∀ q, Level P q k s → Gfp (guardBoxOp (stepRel P) q) s) ↔
    ∀ t, Reach P s t → Ball P s k t := by
  constructor
  · intro h
    exact (gfpStepViability P _ s).mp (h _ ((levelIff P _ k s).mpr fun _ b => b))
  · intro h q pass
    exact (gfpStepViability P q s).mpr fun t path => (levelIff P q k s).mp pass t (h t path)

/-- At one starting state, checking just one more level suffices to certify
a cutoff if it excludes no new *fact*. Agreement for a single fact does not. -/
theorem depthIffNext (s : S) (k : Nat) :
    (∀ q, Level P q k s → Gfp (guardBoxOp (stepRel P) q) s) ↔
    ∀ q, Level P q k s → Level P q (k + 1) s := by
  refine ⟨fun h q pass => (allLevelsIff P q s).mpr (h q pass) _, ?_⟩
  intro h
  apply (depthIffRadius P s k).mpr
  have next := (levelIff P (Ball P s k) (k + 1) s).mp
    (h _ ((levelIff P _ k s).mpr fun _ b => b))
  have closed : Invariant P (Ball P s k) := by
    rintro x i y edge ⟨w, le, tr⟩
    apply next y
    refine ⟨w ++ [i], ?_, traceAppendIff.mpr ⟨x, tr, .cons edge (.nil y)⟩⟩
    rw [Dao.Core.Kernel.Arithmetic.lengthAppend]
    exact Nat.succ_le_succ le
  exact fun _ path => closed.reach path ⟨[], Nat.zero_le _, .nil s⟩

/-- The fact may depend on private details elsewhere. Here it suffices that
some true, independently readable evidence implies it in every situation. -/
theorem allLevelsIffShared (l : S → X) (r : S → Y) (s : S) :
    (∀ k, Level (ambiguity l r) p k s) ↔
    ∃ q, SharedFact l r q ∧ q s ∧ ∀ t, q t → p t := by
  apply (allLevelsIff _ _ _).trans
  apply (gfpStepViability _ _ _).trans
  constructor
  · intro h
    refine ⟨Linked l r s, (sharedFactIff _ _ _).mpr ?_, Reach.refl _ _, h⟩
    intro x y xy
    have yx := (linkedIff l r y x).mpr fun q shared =>
      ((linkedIff l r x y).mp xy q shared).symm
    exact ⟨fun sx => Reach.trans sx xy, fun sy => Reach.trans sy yx⟩
  · rintro ⟨q, shared, here, implies⟩ t path
    exact implies t (((sharedFactIff l r q).mp shared s t path).mp here)

/-! ## Interlaced partitions

One observer sees {0,1}, {2,3}, …, the other sees {0}, {1,2}, {3,4}, ….
The records and all alternatives are fixed as depth varies.
-/

def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1

def interlaced : Process Nat Unit := ambiguity half (fun n => half (n + 1))

private theorem halfBounds : ∀ n, 2 * half n ≤ n ∧ n ≤ 2 * half n + 1
  | 0 => ⟨Nat.le_refl _, Nat.zero_le _⟩
  | 1 => ⟨Nat.zero_le _, Nat.le_refl _⟩
  | n + 2 => by
    have h := halfBounds n
    change 2 * (half n + 1) ≤ n + 2 ∧ n + 2 ≤ 2 * (half n + 1) + 1
    rw [Nat.mul_succ]
    exact ⟨Nat.add_le_add_right h.1 2, Nat.add_le_add_right h.2 2⟩

private theorem stepBound {s t : Nat} (edge : interlaced.step s () t) : t ≤ s + 1 := by
  have bound {x y : Nat} (eq : half x = half y) : y ≤ x + 1 := by
    have h := (halfBounds y).2
    rw [← eq] at h
    exact Nat.le_trans h (Nat.succ_le_succ (halfBounds x).1)
  exact edge.elim bound (fun h => Nat.le_of_succ_le_succ (bound h))

private theorem reverse {s t : Nat} (edge : interlaced.step s () t) :
    interlaced.step t () s :=
  edge.elim (fun h => .inl h.symm) (fun h => .inr h.symm)

private theorem nextStep : ∀ n, interlaced.step n () (n + 1)
  | 0 => .inl rfl
  | 1 => .inr rfl
  | n + 2 => (nextStep n).elim (fun h => .inl (congrArg Nat.succ h))
      (fun h => .inr (congrArg Nat.succ h))

/-- Exact range in both directions, including at the endpoint zero. -/
theorem ballIffInterval (s k t : Nat) :
    Ball interlaced s k t ↔ s ≤ t + k ∧ t ≤ s + k := by
  induction k generalizing s with
  | zero =>
    constructor
    · rintro ⟨_, le, tr⟩
      cases tr with
      | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons => exact (Nat.not_succ_le_zero _ le).elim
    · rintro ⟨lo, hi⟩
      have eq : s = t := Nat.le_antisymm lo hi
      exact ⟨[], Nat.le_refl _, traceNilIff.mpr eq⟩
  | succ k ih =>
    constructor
    · rintro ⟨_, le, tr⟩
      cases tr with
      | nil => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
      | cons edge rest =>
        obtain ⟨lo, hi⟩ := (ih _).mp ⟨_, Nat.le_of_succ_le_succ le, rest⟩
        have bound := Nat.add_le_add_right (stepBound edge) k
        rw [Nat.succ_add] at bound
        exact ⟨Nat.le_trans (stepBound (reverse edge)) (Nat.succ_le_succ lo),
          Nat.le_trans hi bound⟩
    · rintro ⟨lo, hi⟩
      have extend (x : Nat) (e : interlaced.step s () x)
          (bounds : x ≤ t + k ∧ t ≤ x + k) : Ball interlaced s (k + 1) t := by
        obtain ⟨w, le, tr⟩ := (ih x).mpr bounds
        exact ⟨() :: w, Nat.succ_le_succ le, .cons e tr⟩
      rcases Nat.lt_trichotomy s t with lt | eq | gt
      · apply extend (s + 1) (nextStep s)
        rw [Nat.succ_add]
        exact ⟨Nat.le_trans lt (Nat.le_add_right _ _), hi⟩
      · exact ⟨[], Nat.zero_le _, traceNilIff.mpr eq⟩
      · cases s with
        | zero => exact (Nat.not_succ_le_zero _ gt).elim
        | succ s =>
          exact extend s (reverse (nextStep s)) ⟨Nat.le_of_succ_le_succ lo,
            Nat.le_trans (Nat.le_of_succ_le_succ gt) (Nat.le_add_right _ _)⟩

/-- The old varying-fact witness, and its converse. -/
theorem upperLimit (s k n : Nat) :
    Level interlaced (fun t => t ≤ n) k s ↔ s + k ≤ n := by
  apply (levelIff _ _ _ _).trans
  refine ⟨fun h => h _ ((ballIffInterval _ _ _).mpr ?_),
    fun le t b => Nat.le_trans ((ballIffInterval _ _ _).mp b).2 le⟩
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), Nat.le_refl _⟩

/-- Even for the *same* fact, no finite depth works at all starting points.
At s = k + 1 level k still passes, while level k + 1 reaches zero. -/
theorem positiveIff (s k : Nat) :
    Level interlaced (fun t => 0 < t) k s ↔ k < s := by
  apply (levelIff _ _ _ _).trans
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro le
    have lo : s ≤ 0 + k := by rw [Nat.zero_add]; exact le
    exact Nat.lt_irrefl 0 (h 0 ((ballIffInterval _ _ _).mpr ⟨lo, Nat.zero_le _⟩))
  · intro lt t b
    have lo := ((ballIffInterval _ _ _).mp b).1
    cases t with
    | zero =>
      rw [Nat.zero_add] at lo
      exact (Nat.not_le_of_lt lt lo).elim
    | succ => exact Nat.succ_pos _

end Dao.Alignment.Theory.MutualReading
