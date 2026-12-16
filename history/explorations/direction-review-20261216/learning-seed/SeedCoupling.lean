import SeedLimit
import SeedOpportunity

/-!
Changing the organization can force new distinctions. Each device has a
single input (one tick), a binary light, and a specified start. In the
coupled pair one device advances at every tick, the other only when the
first is bright. Both must be bright to give a visible signal.

The two copies, wiring rule, time base, and ability to build devices are
resources supplied here. The resulting number of residuals is derived.
-/
namespace Seed.Coupling

open Counter

abbrev Source := Nat → Bool

def unary : Alphabet Unit := ⟨[()], fun | () => .head _⟩
def answers (f : Source) (w : List Unit) := f w.length
def clock (k : Nat) (t : Nat) := lamp (walk k k t)
def Realizes (f : Source) (k : Nat) := ∀ t, f t = clock k t

/-- Count signals strictly before this tick. -/
def signals (f : Source) : Nat → Nat
  | 0 => 0
  | n+1 => if f n then (signals f n)+1 else signals f n

def coupled (f : Source) (n : Nat) := f n && f (signals f n)
def parallelCopy (f : Source) (n : Nat) := f n && f n

theorem parallelSame (f : Source) (n : Nat) : parallelCopy f n = f n := by
  unfold parallelCopy
  cases f n <;> rfl

/-- Coordinates used in the proof, not supplied to the two devices. -/
def place (k x y : Nat) := (k+1)*y + x
def top (k : Nat) := place k k k

theorem square (k : Nat) : top k + 1 = (k+1)*(k+1) := by
  unfold top place
  rw [Nat.mul_succ (k+1) k]
  rfl

theorem growth {k : Nat} (pos : 0 < k) : k < top k := by
  unfold top place
  have h := Nat.add_lt_add_right (Nat.mul_pos (Nat.zero_lt_succ k) pos) k
  rw [Nat.zero_add] at h
  exact h

private theorem move (k x y : Nat) :
    place k (tick k x) (if lamp x then tick k y else y) =
      tick (top k) (place k x y) := by
  cases x with
  | succ x => rfl
  | zero =>
    cases y with
    | zero => rfl
    | succ y =>
      change (k+1)*y+k = tick (top k) ((k+1)*(y+1))
      rw [Nat.mul_succ]
      rfl

private theorem emits (k x y : Nat) :
    (lamp x && lamp y) = lamp (place k x y) := by
  cases x with
  | succ x => rfl
  | zero =>
    cases y with
    | zero => rfl
    | succ y =>
      change false = lamp ((k+1)*(y+1))
      rw [Nat.mul_succ]
      rfl

theorem stepTime (r d n : Nat) : walk r d (n+1) = tick r (walk r d n) :=
  walkAdd r d n 1

variable {f : Source} {k : Nat}

private theorem position {d : Nat} (h : ∀ n, f n = lamp (walk k d n)) (n : Nat) :
    place k (walk k d n) (walk k d (signals f n)) =
      walk (top k) (place k d d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stepTime, signals, h n, stepTime (top k), ← ih, ← move]
    cases lamp (walk k d n) with
    | false => rfl
    | true =>
      change place _ _ (walk k d (_+1)) = place _ _ (tick k _)
      rw [stepTime]

/-- The transfer holds at an arbitrary (and possibly unknown) phase. -/
theorem coupledAt {d : Nat} (h : ∀ n, f n = lamp (walk k d n)) (n : Nat) :
    coupled f n = lamp (walk (top k) (place k d d) n) := by
  unfold coupled
  rw [h n,h (signals f n),emits,position h]

theorem joined (h : Realizes f k) : Realizes (coupled f) (top k) :=
  coupledAt (k := k) (d := k) h

theorem upper (h : Realizes f k) : Cap (answers f) (k+1) := by
  intro l d
  apply limited (Nat.le_refl k)
  exact d.imp (fun {x y} ne e => ne (fun u =>
    (h (x ++ u).length).trans ((e u).trans (h (y ++ u).length).symm)))

/-- Any smaller bound would make two successive phases inseparable
forever. But they split at the first flash. -/
theorem lower (h : Realizes f k) : ¬ Cap (answers f) k := by
  intro small
  cases k with
  | zero => exact Nat.not_succ_le_self 0 (small.within []).positive
  | succ m =>
    have agree : Agree unary (answers f) m [] [()] := by
      intro u mem
      have b := (tested unary m u).mp mem
      change f u.length = f (u.length+1)
      rw [h _,h _]
      exact (dark _ (Nat.lt_succ_of_lt b)).trans (dark _ (Nat.succ_lt_succ b)).symm
    have e := (exactTests small).mp agree (wait m)
    change f (wait m).length = f ((wait m).length+1) at e
    rw [waitLength,h _,h _] at e
    unfold clock at e
    rw [dark _ (Nat.lt_succ_self m), flash] at e
    cases e

theorem newDistinctions (h : Realizes f k) (pos : 0 < k) :
    Cap (answers (parallelCopy f)) (k+1) ∧
    ¬ Cap (answers (coupled f)) (k+1) ∧
    Cap (answers (coupled f)) ((k+1)*(k+1)) ∧
    ¬ Cap (answers (coupled f)) (top k) := by
  rw [← square]
  have sharp := lower (joined h)
  exact ⟨upper (fun n => (parallelSame f n).trans (h n)),
    fun old => sharp (old.larger (growth pos)),upper (joined h),sharp⟩

end Seed.Coupling
