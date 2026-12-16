import ExactStrides
import TripleGrowth

/-! Exact sampling intervals for a single Boolean reading along one history. -/
namespace OneBitStrides

open Dao.Core.LocalRegeneration

def Good (f : Nat → Bool) (d : Nat) : Prop :=
  ∀ i j, f i = f j → f (i+d) = f (j+d)

/-- A two-valued deterministic update with two different outputs reflects equality. -/
private theorem reflects {f : Nat → Bool} {d a b : Nat} (hd : Good f d)
    (different : f (a+d) ≠ f (b+d)) (i j : Nat) :
    f (i+d) = f (j+d) → f i = f j := by
  have ab : f a ≠ f b := fun h => different (hd a b h)
  intro eq
  apply Classical.byContradiction
  intro ne
  have pair : (f i = f a ∧ f j = f b) ∨ (f i = f b ∧ f j = f a) := by
    cases ha : f a <;> cases hb : f b <;> cases hi : f i <;> cases hj : f j <;> simp_all
  rcases pair with ⟨ia, jb⟩ | ⟨ib, ja⟩
  · exact different ((hd i a ia).symm.trans (eq.trans (hd j b jb)))
  · exact different ((hd j a ja).symm.trans (eq.symm.trans (hd i b ib)))

theorem upward {f : Nat → Bool} (tail : ∃ N, ∀ n ≥ N, Good f n)
    {d n : Nat} (pos : 0 < d) (hd : Good f d) (le : d ≤ n) : Good f n := by
  obtain ⟨N, late⟩ := tail
  by_cases constant : ∀ a b, f (a+d) = f (b+d)
  · intro i j _
    have h := constant (i+n-d) (j+n-d)
    rwa [show i+n-d+d = i+n by omega, show j+n-d+d = j+n by omega] at h
  · obtain ⟨a, h⟩ := Classical.not_forall.mp constant
    obtain ⟨b, diff⟩ := Classical.not_forall.mp h
    have back (k : Nat) (i j : Nat) : f (i+d*k) = f (j+d*k) → f i = f j := by
      induction k with
      | zero => exact fun h => h
      | succ k ih =>
        simp only [Nat.mul_succ, ← Nat.add_assoc]
        exact fun h => ih (reflects hd diff _ _ h)
    have bound : N ≤ d*N := by simpa using Nat.mul_le_mul_right N pos
    intro i j eq
    apply back N
    simp only [Nat.add_assoc]
    exact late (n+d*N) (by omega) i j eq

/-- The first positive exact interval determines the whole cofinite set. -/
theorem threshold {f : Nat → Bool} (tail : ∃ N, ∀ n ≥ N, Good f n) :
    ∃ T, ∀ n, Good f n ↔ n = 0 ∨ T ≤ n := by
  obtain ⟨N, late⟩ := tail
  have least (k : Nat) (hit : 0 < k ∧ Good f k) :
      ∃ T, 0 < T ∧ Good f T ∧ ∀ n, 0 < n → Good f n → T ≤ n := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases smaller : ∃ n, n < k ∧ 0 < n ∧ Good f n
      · obtain ⟨n, lt, h⟩ := smaller
        exact ih n lt h
      · exact ⟨k, hit.1, hit.2, fun n pos good =>
          Nat.le_of_not_gt (fun lt => smaller ⟨n, lt, pos, good⟩)⟩
  obtain ⟨T, pos, good, minT⟩ := least (N+1) ⟨by omega, late _ (by omega)⟩
  refine ⟨T, fun n => ⟨fun hn => ?_, ?_⟩⟩
  · cases n with
    | zero => exact .inl rfl
    | succ n => exact .inr (minT _ (by omega) hn)
  · rintro (rfl | le)
    · exact fun _ _ h => h
    · exact upward ⟨N, late⟩ pos good le

def readThree (seed : List Int) (t : Nat) : Bool := evolve (sites seed) t 3

def triple (T : Nat) : List Int := [1-(T:Int), 2-(T:Int), 3-(T:Int)]

theorem tripleReads (T t : Nat) : readThree (triple T) t = decide (T ≤ t) := by
  let l := 1-(T:Int)
  let r := 3-(T:Int)
  have mem (i : Int) : sites (triple T) i = true ↔
      i = 1-(T:Int) ∨ i = 2-(T:Int) ∨ i = 3-(T:Int) := by
    simp [sites, triple]
  have growth := TripleGrowth.growsExactly (sites (triple T)) l r (by dsimp [l,r]; omega)
    (fun i lo hi => (mem i).mpr (by dsimp [l,r] at *; omega))
    (fun i h => by rcases (mem i).mp h with h | h | h <;> dsimp [l,r] <;> omega) t 3
  change evolve (sites (triple T)) t 3 = _
  dsimp [l,r] at growth
  cases bit : evolve (sites (triple T)) t 3 <;> simp_all <;> omega

theorem tripleGood (T n : Nat) : Good (readThree (triple T)) n ↔ n = 0 ∨ T ≤ n := by
  constructor
  · intro h
    by_cases z : n = 0
    · exact .inl z
    · right
      apply Classical.byContradiction
      intro small
      have eq := h 0 (T-n) (by simp only [tripleReads]; simp [show ¬ T ≤ 0 by omega,
        show ¬ T ≤ T-n by omega])
      simp only [tripleReads] at eq
      simp [show ¬ T ≤ n by omega, show T ≤ T-n+n by omega] at eq
  · rintro (rfl | le)
    · exact fun _ _ eq => eq
    · intro i j _
      simp [tripleReads, show T ≤ i+n by omega, show T ≤ j+n by omega]

private theorem first : Same (step (sites [0,2,6])) (sites [1,4]) :=
  checked rfl (fun _ => rfl)

private theorem second : Same (step (sites [1,4])) (sites [2,3]) :=
  checked rfl (fun _ => rfl)

private theorem third : Same (step (sites [2,3])) (sites [1,4]) :=
  checked rfl (fun _ => rfl)

private theorem cycle (t : Nat) :
    (Same (evolve (sites [0,2,6]) (t+1)) (sites [1,4]) ∧
     Same (evolve (sites [0,2,6]) (t+2)) (sites [2,3])) ∨
    (Same (evolve (sites [0,2,6]) (t+1)) (sites [2,3]) ∧
     Same (evolve (sites [0,2,6]) (t+2)) (sites [1,4])) := by
  induction t with
  | zero => exact .inl ⟨first, first.step.trans second⟩
  | succ t ih =>
    rcases ih with ⟨_, b⟩ | ⟨_, b⟩
    · exact .inr ⟨b, b.step.trans third⟩
    · exact .inl ⟨b, b.step.trans second⟩

theorem zeroOnly (n : Nat) : Good (readThree [0,2,6]) n ↔ n = 0 := by
  constructor
  · intro h
    cases n with
    | zero => rfl
    | succ t =>
      have eq := h 0 1 rfl
      change evolve (sites [0,2,6]) (0+(t+1)) 3 = evolve (sites [0,2,6]) (1+(t+1)) 3 at eq
      rw [Nat.zero_add, show 1+(t+1) = t+2 by omega] at eq
      rcases cycle t with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a 3, b 3] at eq <;> contradiction
  · rintro rfl
    exact fun _ _ eq => eq

#print axioms upward
#print axioms threshold
#print axioms tripleReads
#print axioms tripleGood
#print axioms zeroOnly

end OneBitStrides
